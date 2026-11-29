/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FiniteBlock
import TauCeti.Dynamics.Ergodic.MeasureEntropy.WeakConvergence
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.SmallPartition

/-!
# Invariant measures bound topological pressure from above

Weighted separated sets give finite atomic probability laws. Their orbit averages have
invariant weak limit points. At each limit, a small partition with null-frontier atoms
and the finite-block entropy estimate control the normalized pressure sums.

## References

* M. Misiurewicz, *A short proof of the variational principle for a Z₊ᴺ action on a compact
  space*, Astérisque 40 (1976), §3, Part II.
-/

public section

open Dynamics ExpGrowth Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Uniformity

namespace TauCeti

section Gibbs

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSingletonClass X] in
private theorem labelEntropy_sum_smul_dirac_of_injective {J : Type*} [Fintype J]
    (p : J → ℝ≥0) {y : J → X} {a : X → ι} (ha : Measurable a)
    (hy : Injective (a ∘ y)) :
    labelEntropy (∑ j, p j • Measure.dirac (y j)) a =
      ∑ j, Real.negMulLog (p j : ℝ) := by
  classical
  let f := a ∘ y
  let σ := ∑ j, p j • Measure.dirac (y j)
  have hmeas (i : ι) : MeasurableSet (a ⁻¹' {i}) := ha (measurableSet_singleton i)
  have hmass (i : ι) :
      σ (a ⁻¹' {i}) = ∑ j, if f j = i then (p j : ℝ≥0∞) else 0 := by
    dsimp only [σ]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ (hmeas i)]
    by_cases hj : a (y j) = i <;> simp [f, indicator, hj]
  have hhit (j : J) : σ.real (a ⁻¹' {f j}) = p j := by
    rw [measureReal_def, hmass]
    have he : (∑ k, if f k = f j then (p k : ℝ≥0∞) else 0) = p j := by
      rw [Finset.sum_eq_single j]
      · simp
      · exact fun k _ hk ↦ ite_eq_right (fun h ↦ hk (hy h))
      · simp
    rw [he, ENNReal.coe_toReal]
  have hmiss (i : ι) (hi : i ∉ Finset.univ.image f) :
      Real.negMulLog (σ.real (a ⁻¹' {i})) = 0 := by
    have h0 (j : J) : f j ≠ i := fun hj ↦ hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp only [measureReal_def, hmass, h0, ite_false, Finset.sum_const_zero,
      ENNReal.toReal_zero, Real.negMulLog_zero]
  rw [labelEntropy_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun i _ hi ↦ hmiss i hi), Finset.sum_image (fun x _ y _ hxy ↦ hy hxy)]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg Real.negMulLog (hhit j)

private noncomputable def gibbsFinsetWeight (s : Finset X) (W : X → ℝ) (x : s) : ℝ≥0 :=
  ⟨Real.exp (W x) / ∑ y ∈ s, Real.exp (W y), by positivity⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem sum_gibbsFinsetWeight {s : Finset X} (hs : s.Nonempty) (W : X → ℝ) :
    ∑ x, gibbsFinsetWeight s W x = 1 := by
  have hZ : 0 < ∑ x ∈ s, Real.exp (W x) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, NNReal.coe_one]
  change (∑ x : s, Real.exp (W x) / ∑ y ∈ s, Real.exp (W y)) = 1
  rw [← Finset.sum_div, Finset.sum_coe_sort s (fun x ↦ Real.exp (W x)), div_self hZ.ne']

private noncomputable def gibbsFinsetProbability
    (s : Finset X) (hs : s.Nonempty) (W : X → ℝ) : ProbabilityMeasure X :=
  ⟨∑ x : s, gibbsFinsetWeight s W x • Measure.dirac (x : X),
    isProbabilityMeasure_sum_smul_dirac (sum_gibbsFinsetWeight hs W) Subtype.val⟩

private theorem labelEntropy_add_integral_gibbsFinsetProbability
    {s : Finset X} (hs : s.Nonempty) {a : X → ι} (ha : Measurable a)
    (hinj : Set.InjOn a s) (W : X → ℝ) :
    labelEntropy (gibbsFinsetProbability s hs W : Measure X) a +
      (∫ x, W x ∂(gibbsFinsetProbability s hs W : Measure X)) =
        Real.log (∑ x ∈ s, Real.exp (W x)) := by
  let Z := ∑ x ∈ s, Real.exp (W x)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  let p := gibbsFinsetWeight s W
  have hp : ∑ x, p x = 1 := sum_gibbsFinsetWeight hs W
  let σ : Measure X := ∑ x : s, p x • Measure.dirac (x : X)
  change labelEntropy σ a + (∫ x, W x ∂σ) = Real.log Z
  have hE : ∫ x, W x ∂σ = ∑ x : s, (p x : ℝ) * W x := by
    dsimp only [σ]
    rw [← Measure.sum_fintype]
    simpa only [tsum_fintype, smul_eq_mul, ENNReal.coe_toReal, ← ENNReal.smul_def] using
      (integral_sum_dirac (x := fun z : s ↦ (z : X)) (c := fun z : s ↦ (p z : ℝ≥0∞))
        (f := W) (fun _ ↦ ENNReal.coe_ne_top))
  have hj : Injective (a ∘ (Subtype.val : s → X)) := fun x y hxy ↦
    Subtype.ext (hinj x.property y.property hxy)
  rw [hE, labelEntropy_sum_smul_dirac_of_injective p ha hj, ← Finset.sum_add_distrib]
  have hid (x : s) : Real.negMulLog (p x : ℝ) + (p x : ℝ) * W x =
      (p x : ℝ) * Real.log Z := by
    change -(Real.exp (W x) / Z) * Real.log (Real.exp (W x) / Z) +
      (Real.exp (W x) / Z) * W x = (Real.exp (W x) / Z) * Real.log Z
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  simp_rw [hid]
  rw [← Finset.sum_mul, ← NNReal.coe_sum, hp, NNReal.coe_one, one_mul]

end Gibbs

private theorem le_measureEntropy_add_of_forall_block {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {m : ℕ} {a : X → Fin m}
    (ha : Measurable a) {r I : ℝ}
    (hrate : ∀ q : ℕ, 0 < q → r ≤ labelEntropy μ (iteratedPartitionLabel T a q) / q + I) :
    (r : EReal) ≤ (measureEntropy μ T : EReal) + I := by
  by_cases hrI : r ≤ I
  · have hnonneg : (0 : EReal) ≤ (measureEntropy μ T : EReal) :=
      EReal.coe_ennreal_nonneg _
    have h := add_le_add hnonneg (le_refl (I : EReal))
    rw [zero_add] at h
    exact (EReal.coe_le_coe_iff.2 hrI).trans h
  have hrI' : 0 ≤ r - I := sub_nonneg.2 (le_of_not_ge hrI)
  have hbound : ENNReal.ofReal (r - I) ≤ partitionEntropyRate μ T a := by
    apply le_partitionEntropyRate_iff.2
    intro q hq
    rw [countablePartitionEntropy_eq_ofReal_labelEntropy,
      ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hq)]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.2 (hrate q hq))
  have hle : ((r - I : ℝ) : EReal) ≤ (measureEntropy μ T : EReal) := by
    rw [← max_eq_left hrI', ← EReal.coe_ennreal_ofReal]
    exact_mod_cast hbound.trans (partitionEntropyRate_le_measureEntropy_of_finite T ha)
  calc
    (r : EReal) = ((r - I : ℝ) : EReal) + (I : EReal) := by
      rw [← EReal.coe_add, sub_add_cancel]
    _ ≤ _ := add_le_add hle le_rfl

section Pressure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} {φ : X → ℝ} {U : SetRel X X}

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem frequently_net_weight_of_lt_pressure {r : ℝ}
    (hr : (r : EReal) < netPressureEntourage T φ U) :
    ∃ᶠ m : ℕ in atTop, ∃ s : Finset X, IsDynNetIn T univ U (m + 1) s ∧
      Real.exp (r * (m + 1 : ℕ)) < ∑ x ∈ s, Real.exp (birkhoffSum T φ (m + 1) x) := by
  rw [netPressureEntourage_def, expGrowthSup] at hr
  have hf : ∃ᶠ n : ℕ in atTop, (r : EReal) < ENNReal.log (pressureNetSum T φ U n) / n :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hr
  rw [frequently_atTop] at hf ⊢
  intro m
  obtain ⟨n, hn, hnr⟩ := hf (m + 1)
  have hnpos : (0 : EReal) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog := (EReal.lt_div_iff hnpos (EReal.natCast_ne_top n)).1 hnr
  rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.log_exp ((r * n : ℝ) : EReal),
    ENNReal.log_lt_log_iff, EReal.exp_coe, pressureNetSum_def] at hlog
  obtain ⟨s, h⟩ := lt_iSup_iff.1 hlog
  obtain ⟨hs, hs'⟩ := lt_iSup_iff.1 h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_nonneg _)] at hs'
  refine ⟨n - 1, by omega, s, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem injOn_iteratedPartitionLabel_of_small
    {ε : ℝ} (hU : {xy : X × X | dist xy.1 xy.2 < ε} ⊆ U) (hε : 0 < ε)
    {i n : ℕ} (a : X → Fin i) (ha : ∀ j, Metric.diam (a ⁻¹' {j}) < ε)
    {s : Finset X} (hs : IsDynNetIn T univ U n s) :
    Set.InjOn (iteratedPartitionLabel T a n) s := by
  intro x hx y hy hxy
  by_contra hne
  have hyy : (y, y) ∈ dynEntourage T U n := by
    rw [mem_dynEntourage]
    exact fun j _ ↦ hU (by simpa only [mem_ofPred_eq, dist_self] using hε)
  have hxy' : (x, y) ∈ dynEntourage T U n := by
    rw [mem_dynEntourage]
    intro j hj
    have he := congrFun hxy ⟨j, hj⟩
    rw [iteratedPartitionLabel_apply, iteratedPartitionLabel_apply] at he
    have hdist : dist (T^[j] x) (T^[j] y) ≤ Metric.diam (a ⁻¹' {a (T^[j] x)}) :=
      Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
        (by simp) (by simpa only [mem_preimage, mem_singleton_iff] using he.symm)
    exact hU (hdist.trans_lt (ha _))
  exact Set.disjoint_left.1 (hs.2 hx hy hne)
    (show y ∈ (dynEntourage T U n).inv.ball x from hxy')
    (show y ∈ (dynEntourage T U n).inv.ball y from hyy)

private theorem integral_birkhoffSum_eq_mul_integral_orbitAverage (hT : Continuous T)
    (hφ : Continuous φ) (σ : ProbabilityMeasure X) {n : ℕ} (hn : 0 < n) :
    (∫ x, birkhoffSum T φ n x ∂(σ : Measure X)) =
      n * ∫ x, φ x ∂(measureOrbitAverage T (σ : Measure X) n) := by
  let f : C(X, ℝ) := ⟨φ, hφ⟩
  have h := integral_measureOrbitAverage hT.measurable σ f n
  change (∫ x, φ x ∂(measureOrbitAverage T (σ : Measure X) n)) =
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, φ (T^[j] x) ∂(σ : Measure X) at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  exact integral_finsetSum _ fun j _ ↦ (hφ.comp (hT.iterate j)).integrable_of_compactSpace

private theorem normalized_log_weight_le_block (hT : Continuous T) (hφ : Continuous φ)
    {m n q : ℕ} (hn : 0 < n) (hq : 0 < q) {a : X → Fin m} (ha : Measurable a)
    {s : Finset X} (hs : s.Nonempty) (hinj : Set.InjOn (iteratedPartitionLabel T a n) s)
    {r : ℝ} (hw : r * n ≤ Real.log (∑ x ∈ s, Real.exp (birkhoffSum T φ n x))) :
    let σ := gibbsFinsetProbability s hs (birkhoffSum T φ n)
    let ν := measureOrbitAverage T (σ : Measure X) n
    r ≤ labelEntropy ν (iteratedPartitionLabel T a q) / q + (∫ x, φ x ∂ν) +
      (q : ℝ) * Real.log m / n := by
  dsimp only
  let σ := gibbsFinsetProbability s hs (birkhoffSum T φ n)
  let ν := measureOrbitAverage T (σ : Measure X) n
  have hG := labelEntropy_add_integral_gibbsFinsetProbability hs
    (measurable_iteratedPartitionLabel hT.measurable ha n) hinj (birkhoffSum T φ n)
  have hI := integral_birkhoffSum_eq_mul_integral_orbitAverage hT hφ σ hn
  have hB := mul_labelEntropy_iteratedPartitionLabel_le_measureOrbitAverage (μ := (σ : Measure X))
    hT.measurable ha hn q
  rw [Fintype.card_fin] at hB
  change (_ : ℝ) ≤ n * labelEntropy ν (iteratedPartitionLabel T a q) + _ at hB
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : r * n ≤ labelEntropy (σ : Measure X) (iteratedPartitionLabel T a n) +
      n * ∫ x, φ x ∂ν := hw.trans_eq (hG.symm.trans (congrArg (_ + ·) hI))
  change r ≤ labelEntropy ν (iteratedPartitionLabel T a q) / q +
    (∫ x, φ x ∂ν) + (q : ℝ) * Real.log m / n
  have h : 0 < (n : ℝ) * q := mul_pos hn' hq'
  apply (mul_le_mul_iff_of_pos_right h).1
  field_simp [hn'.ne', hq'.ne']
  have hWq := mul_le_mul_of_nonneg_right hW hq'.le
  nlinarith

private theorem pressure_of_weighted_nets_le_of_weak_limit {r : ℝ}
    (hT : Continuous T) (hφ : Continuous φ)
    {F : Filter ℕ} (hF : F ≤ atTop)
    {s : ℕ → Finset X} (hne : ∀ n, (s n).Nonempty)
    (hnet : ∀ᶠ n in F, IsDynNetIn T univ U (n + 1) (s n))
    (hw : ∀ᶠ n in F, r * (n + 1 : ℕ) ≤
      Real.log (∑ x ∈ s n, Real.exp (birkhoffSum T φ (n + 1) x)))
    {ε : ℝ} (hε : 0 < ε) (hU : {xy : X × X | dist xy.1 xy.2 < ε} ⊆ U)
    {ν : ProbabilityMeasure X}
    (hν : MapClusterPt ν F fun n ↦
      let σ := gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1))
      ⟨measureOrbitAverage T (σ : Measure X) (n + 1),
        isProbabilityMeasure_measureOrbitAverage hT.measurable σ (Nat.succ_ne_zero n)⟩) :
    ν ∈ invariantProbabilities T ∧
      (r : EReal) ≤ (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) := by
  let σ n := gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1))
  let νs (n : ℕ) : ProbabilityMeasure X :=
    ⟨measureOrbitAverage T (σ n : Measure X) (n + 1),
      isProbabilityMeasure_measureOrbitAverage hT.measurable (σ n) (Nat.succ_ne_zero n)⟩
  have hinv : ν ∈ invariantProbabilities T :=
    mem_invariantProbabilities_of_mapClusterPt_measureOrbitAverage hT hF hν
  refine ⟨hinv, ?_⟩
  obtain ⟨m, a, ha, hdiam, hnull⟩ :=
    (ν : Measure X).exists_partition_diam_lt_null_frontier hε
  let L := comap νs (𝓝 ν) ⊓ F
  have hL : L.NeBot := by
    change (comap νs (𝓝 ν) ⊓ F).NeBot
    rw [← Filter.map_neBot_iff (f := νs), Filter.push_pull']
    exact hν
  have hLF : L ≤ F := inf_le_right
  have hLtop : L ≤ atTop := hLF.trans hF
  have hlim' : Tendsto νs L (𝓝 ν) := tendsto_iff_comap.2 inf_le_left
  have hI := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim')
    (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩)
  have hrate (q : ℕ) (hq : 0 < q) :
      r ≤ labelEntropy (ν : Measure X) (iteratedPartitionLabel T a q) / q +
        ∫ x, φ x ∂(ν : Measure X) := by
    have hH := tendsto_labelEntropy_of_null_frontier hlim' (iteratedPartitionLabel T a q)
      (null_frontier_preimage_iteratedPartitionLabel hT (mem_invariantProbabilities.1 hinv) hnull)
    let c := (q : ℝ) * Real.log m
    have hc := ((tendsto_const_div_atTop_nhds_zero_nat c).comp
      (tendsto_add_atTop_nat 1)).mono_left hLtop
    have hg := ((hH.div_const (q : ℝ)).add hI).add hc
    rw [add_zero] at hg
    refine ge_of_tendsto hg ?_
    filter_upwards [hLF hnet, hLF hw] with k hknet hkw
    exact normalized_log_weight_le_block hT hφ (Nat.succ_pos _) hq ha (hne k)
      (injOn_iteratedPartitionLabel_of_small hU hε a hdiam hknet) hkw
  exact le_measureEntropy_add_of_forall_block ha hrate

private theorem exists_invariantProbability_of_lt_netPressureEntourage
    (hT : Continuous T) (hφ : Continuous φ) (hU : U ∈ 𝓤 X) {r : ℝ}
    (hr : (r : EReal) < netPressureEntourage T φ U) :
    ∃ ν ∈ invariantProbabilities T,
      (r : EReal) ≤ (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) := by
  classical
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  let good (n : ℕ) := ∃ s : Finset X, IsDynNetIn T univ U (n + 1) s ∧
    Real.exp (r * (n + 1 : ℕ)) < ∑ x ∈ s, Real.exp (birkhoffSum T φ (n + 1) x)
  have hgood : ∃ᶠ n in atTop, good n := frequently_net_weight_of_lt_pressure hr
  have hne (n : ℕ) (s : Finset X)
      (h : Real.exp (r * (n + 1 : ℕ)) < ∑ x ∈ s, Real.exp (birkhoffSum T φ (n + 1) x)) :
      s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty] at h
    exact (Real.exp_pos _).not_gt h
  obtain ⟨k, s₀, _, h₀⟩ := hgood.exists
  have hex (n : ℕ) : ∃ s : Finset X, s.Nonempty ∧ (good n →
      IsDynNetIn T univ U (n + 1) s ∧ r * (n + 1 : ℕ) ≤
        Real.log (∑ x ∈ s, Real.exp (birkhoffSum T φ (n + 1) x))) := by
    by_cases h : good n
    · obtain ⟨s, hs, hsum⟩ := h
      have hpos := Finset.sum_pos (f := fun x ↦ Real.exp (birkhoffSum T φ (n + 1) x))
        (fun _ _ ↦ Real.exp_pos _) (hne n s hsum)
      exact ⟨s, hne n s hsum, fun _ ↦ ⟨hs, (Real.le_log_iff_exp_le hpos).2 hsum.le⟩⟩
    · exact ⟨s₀, hne k s₀ h₀, fun hn ↦ False.elim (h hn)⟩
  choose s hs h using hex
  let F := atTop ⊓ 𝓟 {n | good n}
  have hF : F.NeBot := frequently_iff_neBot.1 hgood
  have hgoodF : ∀ᶠ n in F, good n :=
    (show F ≤ 𝓟 {n | good n} from inf_le_right) (mem_principal_self _)
  let σ n := gibbsFinsetProbability (s n) (hs n) (birkhoffSum T φ (n + 1))
  let νs (n : ℕ) : ProbabilityMeasure X :=
    ⟨measureOrbitAverage T (σ n : Measure X) (n + 1),
      isProbabilityMeasure_measureOrbitAverage hT.measurable (σ n) (Nat.succ_ne_zero n)⟩
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt
    (f := F) (u := νs) (by rw [principal_univ]; exact le_top)
  exact ⟨ν, pressure_of_weighted_nets_le_of_weak_limit hT hφ inf_le_left hs
    (hgoodF.mono fun n hn ↦ (h n hn).1) (hgoodF.mono fun n hn ↦ (h n hn).2) hε
    (fun _ hxy ↦ hεU hxy) hν⟩

/-- The upper bound in the pressure variational principle on a compact metric space. -/
theorem topologicalPressure_le_iSup_measureEntropy_add_integral
    (hT : Continuous T) (hφ : Continuous φ) :
    topologicalPressure T φ ≤ ⨆ ν ∈ invariantProbabilities T,
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) := by
  refine topologicalPressure_le_iff.2 fun U hU ↦ ?_
  by_contra! h
  obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real h
  obtain ⟨ν, hν, hr⟩ := exists_invariantProbability_of_lt_netPressureEntourage hT hφ hU hr₂
  exact hr₁.not_ge (hr.trans (le_iSup₂
    (f := fun ν (_ : ν ∈ invariantProbabilities T) ↦
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X))) ν hν))

end Pressure

end TauCeti
