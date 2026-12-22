/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
public import Mathlib.MeasureTheory.Group.Action
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Dynamics.Ergodic.Action.Koopman
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.InformationTheory.PartitionEntropy.Mismatch

/-!
# Abramov's formula for the entropy of a flow

Let `ℝ` act jointly measurably on `X`, preserving a probability `μ`. The Kolmogorov–Sinai entropy
of the time-`t` map is `|t|` times that of the time-one map, for every real `t`
(`TauCeti.measureEntropy_flow`). Entropies lie in `[0, ∞]`, and the formula includes `t = 0` and
flows of infinite entropy.

The proof compares two time meshes. If a finite label `a` satisfies `H(a ∘ φ_r | a) ≤ δ` for all
`r ∈ [0, u)`, then each observation `a ∘ φ_{jt}` is determined up to conditional entropy `δ` by the
observation `a ∘ φ_{ku}` at the last mesh point `ku ≤ jt`, so
`h(φ_t, a) ≤ (t / u) * h(φ_u, a) + δ` (`TauCeti.partitionEntropyRate_vadd_le`). Strong continuity
of the Koopman representation gives `H(a ∘ φ_r | a) → 0` as `r → 0`
(`TauCeti.tendsto_conditionalPartitionEntropy_vadd`), so `δ` can be made arbitrarily small along the
meshes `u = s / m`, for which `m * h(φ_u) = h(φ_s)`.

Joint measurability enters only through strong continuity, and no regularity of the measurable
space `X` is needed.

## Main results

* `TauCeti.conditionalPartitionEntropy_iteratedPartitionLabel_le_of_forall`: comparison of the
  itineraries of two labels under two maps.
* `TauCeti.tendsto_conditionalPartitionEntropy_vadd`: a finite label moves continuously under the
  flow, for conditional entropy.
* `TauCeti.countablePartitionEntropy_iteratedPartitionLabel_vadd_le`,
  `TauCeti.partitionEntropyRate_vadd_le`: comparison of itinerary entropies and of entropy rates at
  two time meshes.
* `TauCeti.measureEntropy_flow`: `h_μ(φ_t) = |t| * h_μ(φ_1)` for a measurable flow.
* `Flow.measureEntropy_flow`: the same for an invariant probability of a continuous flow.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal symmDiff

namespace TauCeti

section Mesh

variable {X ι κ : Type*} {mX : MeasurableSpace X} {μ : Measure X}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **Comparison of itineraries under two maps.** If each of the first `n` observations of `a`
along `T` has conditional entropy at most `δ` given one of the first `N` observations of `b` along
`S`, then the length-`n` itinerary of `a` under `T` has conditional entropy at most `n * δ` given
the length-`N` itinerary of `b` under `S`. -/
theorem conditionalPartitionEntropy_iteratedPartitionLabel_le_of_forall
    [IsZeroOrProbabilityMeasure μ] {S T : X → X} (hS : Measurable S) (hT : Measurable T)
    {a : X → ι} {b : X → κ} (ha : Measurable a) (hb : Measurable b) {n N : ℕ} {δ : ℝ≥0∞}
    (h : ∀ j < n, ∃ k < N, conditionalPartitionEntropy μ (a ∘ T^[j]) (b ∘ S^[k]) ≤ δ) :
    conditionalPartitionEntropy μ (iteratedPartitionLabel T a n) (iteratedPartitionLabel S b N) ≤
      n * δ := by
  have hb' := measurable_iteratedPartitionLabel hS hb N
  induction n with
  | zero =>
    refine le_of_le_of_eq (conditionalPartitionEntropy_le _ hb') ?_
    rw [iteratedPartitionLabel_zero, countablePartitionEntropy_const, Nat.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨k, hk, hδ⟩ := h n n.lt_succ_self
    have hlast : conditionalPartitionEntropy μ (iteratedPartitionLabel T a 1 ∘ T^[n])
        (iteratedPartitionLabel S b N) ≤ δ := by
      rw [iteratedPartitionLabel_one, Function.comp_assoc]
      refine (conditionalPartitionEntropy_comp_le _ _ hb').trans <|
        (conditionalPartitionEntropy_le_comp _ hb' fun w ↦ w ⟨k, hk⟩).trans ?_
      rwa [show (fun w ↦ w ⟨k, hk⟩) ∘ iteratedPartitionLabel S b N = b ∘ S^[k] from
        funext fun x ↦ by simp]
    rw [iteratedPartitionLabel_add T a n 1, Nat.cast_succ, add_mul, one_mul]
    exact (conditionalPartitionEntropy_comp_le _ _ hb').trans <|
      (conditionalPartitionEntropy_pair_left_le_add (measurable_iteratedPartitionLabel hT ha n)
        ((measurable_iteratedPartitionLabel hT ha 1).comp (hT.iterate n)) hb').trans <|
        add_le_add (ih fun j hj ↦ h j (hj.trans n.lt_succ_self)) hlast

end Mesh

section MeasurableFlow

variable {X ι : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsZeroOrProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
  [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι}

/-- A finite label of a measurable flow agrees with its time-`r` translate outside a set of measure
tending to `0` as `r → 0`. -/
theorem tendsto_measure_vadd_ne (ha : Measurable a) :
    Tendsto (fun r : ℝ ↦ μ {x | a (r +ᵥ x) ≠ a x}) (𝓝 0) (𝓝 0) := by
  have := Fintype.ofFinite ι
  have hsum : Tendsto (fun r : ℝ ↦
      ∑ i, μ (((r +ᵥ ·) ⁻¹' (a ⁻¹' {i})) ∆ (a ⁻¹' {i}))) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_measure_preimage_vadd_symmDiff (μ := μ) (ha (measurableSet_singleton i))
        (measure_ne_top _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun r ↦ (measure_mono fun x hx ↦ ?_).trans (measure_iUnion_fintype_le _ _)
  exact mem_iUnion.2 ⟨a x, Or.inr ⟨rfl, hx⟩⟩

/-- **Continuity of labels under a flow.** For a finite label `a` of a probability-preserving
measurable flow, `H(a | a ∘ φ_r) → 0` as `r → 0`. -/
theorem tendsto_conditionalPartitionEntropy_vadd_right (ha : Measurable a) :
    Tendsto (fun r : ℝ ↦ conditionalPartitionEntropy μ a (a ∘ (r +ᵥ ·))) (𝓝 0) (𝓝 0) := by
  classical
  refine tendsto_iff_seq_tendsto.2 fun r hr ↦ ?_
  have hb (n : ℕ) : Measurable (a ∘ (r n +ᵥ ·)) := ha.comp (measurable_const_vadd (r n))
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · refine tendsto_const_nhds.congr fun n ↦ (nonpos_iff_eq_zero.1 ?_).symm
    exact (conditionalPartitionEntropy_le _ (hb n)).trans_eq
      (countablePartitionEntropy_zero_measure a)
  have hreal : Tendsto (fun n ↦ μ.real {x | a x ≠ (a ∘ (r n +ᵥ ·)) x}) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def, ne_comm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendsto_measure_vadd_ne ha).comp hr)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_countablePartitionEntropy_mismatchLabel ha hb hreal) (fun _ ↦ zero_le)
    fun n ↦ conditionalPartitionEntropy_le_countablePartitionEntropy_mismatchLabel ha (hb n)

omit [MeasurableVAdd₂ ℝ X] [IsZeroOrProbabilityMeasure μ] [Finite ι] in
/-- The conditional entropy of one translate of a label given another depends only on the time
difference. -/
theorem conditionalPartitionEntropy_vadd_vadd [MeasurableConstVAdd ℝ X] {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {b : X → κ} (ha : Measurable a)
    (hb : Measurable b) (s t : ℝ) :
    conditionalPartitionEntropy μ (a ∘ (s +ᵥ ·)) (b ∘ (t +ᵥ ·)) =
      conditionalPartitionEntropy μ (a ∘ ((s - t) +ᵥ ·)) b := by
  rw [← conditionalPartitionEntropy_comp_of_measurePreserving (measurePreserving_vadd t μ)
    (ha.comp (measurable_const_vadd (s - t))) hb]
  congr 1
  funext x
  simp [vadd_vadd]

/-- **Continuity of labels under a flow.** For a finite label `a` of a probability-preserving
measurable flow, `H(a ∘ φ_r | a) → 0` as `r → 0`. -/
theorem tendsto_conditionalPartitionEntropy_vadd (ha : Measurable a) :
    Tendsto (fun r : ℝ ↦ conditionalPartitionEntropy μ (a ∘ (r +ᵥ ·)) a) (𝓝 0) (𝓝 0) := by
  have h := (tendsto_conditionalPartitionEntropy_vadd_right (μ := μ) ha).comp
    (show Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 0) by simpa using tendsto_neg (0 : ℝ))
  refine h.congr fun r ↦ ?_
  have := conditionalPartitionEntropy_vadd_vadd (μ := μ) ha ha 0 (-r)
  simpa [Function.comp_def] using this

omit [MeasurableVAdd₂ ℝ X] [Finite ι] in
/-- **Comparison of two time meshes, for itineraries.** Let `a` be a countable label of a
probability-preserving flow with `H(a ∘ φ_r | a) ≤ δ` for all `r ∈ [0, u)`. The first `n`
observations of `a` at the mesh `t ≥ 0` have entropy at most that of the first `⌊t / u * n⌋ + 1`
observations at the mesh `u`, plus `n * δ`. -/
theorem countablePartitionEntropy_iteratedPartitionLabel_vadd_le [MeasurableConstVAdd ℝ X]
    [Countable ι] (ha : Measurable a) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) {δ : ℝ≥0∞}
    (hδ : ∀ r ∈ Ico 0 u, conditionalPartitionEntropy μ (a ∘ (r +ᵥ ·)) a ≤ δ) (n : ℕ) :
    countablePartitionEntropy μ (iteratedPartitionLabel (t +ᵥ ·) a n) ≤
      countablePartitionEntropy μ (iteratedPartitionLabel (u +ᵥ ·) a (⌊t / u * n⌋₊ + 1)) +
        n * δ := by
  have hφ (s : ℝ) : Measurable (s +ᵥ · : X → X) := measurable_const_vadd s
  have hiter (s : ℝ) (n : ℕ) : (s +ᵥ · : X → X)^[n] = ((n * s) +ᵥ ·) := by
    funext x
    rw [vadd_iterate_apply, nsmul_eq_mul]
  have hat := measurable_iteratedPartitionLabel (hφ t) ha n
  refine (countablePartitionEntropy_comp_le (μ := μ) (fun x ↦
    (iteratedPartitionLabel (t +ᵥ ·) a n x,
      iteratedPartitionLabel (u +ᵥ ·) a (⌊t / u * n⌋₊ + 1) x)) Prod.fst).trans ?_
  rw [countablePartitionEntropy_pair_eq_add hat]
  gcongr
  -- The last point `k * u` of the mesh `u` before the time `j * t` is `k = ⌊t / u * j⌋`.
  refine conditionalPartitionEntropy_iteratedPartitionLabel_le_of_forall (hφ u) (hφ t) ha ha
    fun j hj ↦ ⟨⌊t / u * j⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr)), ?_⟩
  rw [hiter, hiter, conditionalPartitionEntropy_vadd_vadd ha ha]
  have hfl := Nat.floor_le (a := t / u * j) (by positivity)
  have hlt := Nat.lt_floor_add_one (t / u * j)
  have hju : t / u * j * u = j * t := by field_simp
  refine hδ _ ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hfl hu.le]
  · nlinarith [mul_lt_mul_of_pos_right hlt hu]

/-- The number `⌊c * n⌋ + 1` of mesh points is asymptotic to `c * n`. -/
private theorem tendsto_natFloor_mul_succ_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ((⌊c * n⌋₊ + 1 : ℕ) : ℝ≥0∞) / n) atTop (𝓝 (ENNReal.ofReal c)) := by
  have h : Tendsto (fun n : ℕ ↦ ((⌊c * n⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 c) := by
    have h2 := ((tendsto_nat_floor_mul_div_atTop hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_div]
  refine (ENNReal.tendsto_ofReal h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

omit [MeasurableVAdd₂ ℝ X] [Finite ι] in
/-- **Comparison of two time meshes.** Let `a` be a countable label of a probability-preserving
flow with `H(a ∘ φ_r | a) ≤ δ` for all `r ∈ [0, u)`. Then for `t > 0` the entropy rates of `a` at
the meshes `t` and `u` satisfy `h(φ_t, a) ≤ (t / u) * h(φ_u, a) + δ`. -/
theorem partitionEntropyRate_vadd_le [MeasurableConstVAdd ℝ X] [Countable ι] (ha : Measurable a)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {δ : ℝ≥0∞}
    (hδ : ∀ r ∈ Ico 0 u, conditionalPartitionEntropy μ (a ∘ (r +ᵥ ·)) a ≤ δ) :
    partitionEntropyRate μ (t +ᵥ · : X → X) a ≤
      ENNReal.ofReal (t / u) * partitionEntropyRate μ (u +ᵥ · : X → X) a + δ := by
  have htu : 0 < t / u := div_pos ht hu
  let N : ℕ → ℕ := fun n ↦ ⌊t / u * n⌋₊ + 1
  let H : ℕ → ℝ≥0∞ := fun k ↦ countablePartitionEntropy μ (iteratedPartitionLabel (u +ᵥ ·) a k)
  have hNtop : Tendsto N atTop atTop :=
    (tendsto_add_atTop_nat 1).comp <| tendsto_nat_floor_atTop.comp <|
      tendsto_natCast_atTop_atTop.const_mul_atTop htu
  have hlim : Tendsto (fun n : ℕ ↦ (N n : ℝ≥0∞) / n * (H (N n) / N n) + δ) atTop
      (𝓝 (ENNReal.ofReal (t / u) * partitionEntropyRate μ (u +ᵥ · : X → X) a + δ)) :=
    (ENNReal.Tendsto.mul (tendsto_natFloor_mul_succ_div htu.le)
      (Or.inl (ENNReal.ofReal_pos.2 htu).ne')
      ((tendsto_partitionEntropyRate (measurePreserving_vadd u μ) ha).comp hNtop)
      (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto (tendsto_partitionEntropyRate (measurePreserving_vadd t μ) ha)
    hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hN0 : (N n : ℝ≥0∞) ≠ 0 := by simp [N]
  refine (ENNReal.div_le_div_right
    (countablePartitionEntropy_iteratedPartitionLabel_vadd_le ha ht.le hu hδ n) _).trans_eq ?_
  rw [ENNReal.add_div, mul_comm (n : ℝ≥0∞) δ,
    ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top n)]
  congr 1
  simp only [div_eq_mul_inv]
  rw [show (N n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * (H (N n) * (N n : ℝ≥0∞)⁻¹) =
      H (N n) * (n : ℝ≥0∞)⁻¹ * ((N n : ℝ≥0∞) * (N n : ℝ≥0∞)⁻¹) by ring,
    ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), mul_one]

variable (μ) in
/-- One inequality of Abramov's formula: `h(φ_t) ≤ (t / s) * h(φ_s)` for `s, t > 0`. -/
private theorem measureEntropy_vadd_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    measureEntropy μ (t +ᵥ · : X → X) ≤
      ENNReal.ofReal (t / s) * measureEntropy μ (s +ᵥ · : X → X) := by
  rw [measureEntropy_eq_iSup_fin (measurePreserving_vadd t μ)]
  refine iSup₂_le fun k a ↦ iSup_le fun ha ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1 <|
    (tendsto_conditionalPartitionEntropy_vadd (μ := μ) ha).eventually_le_const
      (ENNReal.coe_pos.2 hε)
  -- Choose the mesh `u = s / (m + 1)` smaller than `η`.
  obtain ⟨m, hm⟩ := exists_nat_gt (s / η)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hu : 0 < s / (m + 1) := div_pos hs hm1
  have huη : s / (m + 1) < η := by
    rw [div_lt_iff₀ hm1]
    rw [div_lt_iff₀ hη] at hm
    nlinarith
  refine (partitionEntropyRate_vadd_le ha ht hu (δ := ε) fun r hr ↦ hηε ?_).trans ?_
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans huη
  refine add_le_add ?_ le_rfl
  have hiter : (s / (m + 1) +ᵥ · : X → X)^[m + 1] = (s +ᵥ ·) := by
    funext x
    rw [vadd_iterate_apply, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ hm1.ne']
  rw [← hiter, measureEntropy_iterate (measurePreserving_vadd _ μ), ← mul_assoc]
  have hcoef : ENNReal.ofReal (t / (s / (m + 1))) =
      ENNReal.ofReal (t / s) * ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ]
    congr 1
    field_simp
  rw [hcoef]
  gcongr
  exact partitionEntropyRate_le_measureEntropy_of_finite _ ha

variable (μ) in
/-- **Abramov's formula for the entropy of a flow.** For a jointly measurable action of `ℝ`
preserving a probability `μ` (or the zero measure), the entropy of the time-`t` map is `|t|` times
the entropy of the time-one map, for every real `t`. Both sides take values in `[0, ∞]`; for `t = 0`
they are `0`, also when the time-one map has infinite entropy. -/
theorem measureEntropy_flow (t : ℝ) :
    measureEntropy μ (t +ᵥ · : X → X) =
      ENNReal.ofReal |t| * measureEntropy μ ((1 : ℝ) +ᵥ · : X → X) := by
  have hpos {t : ℝ} (ht : 0 < t) : measureEntropy μ (t +ᵥ · : X → X) =
      ENNReal.ofReal t * measureEntropy μ ((1 : ℝ) +ᵥ · : X → X) := by
    refine le_antisymm (by simpa using measureEntropy_vadd_le μ one_pos ht) ?_
    calc ENNReal.ofReal t * measureEntropy μ ((1 : ℝ) +ᵥ · : X → X)
        ≤ ENNReal.ofReal t *
            (ENNReal.ofReal (1 / t) * measureEntropy μ (t +ᵥ · : X → X)) := by
          gcongr
          exact measureEntropy_vadd_le μ ht one_pos
      _ = measureEntropy μ (t +ᵥ · : X → X) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_one_div_cancel ht.ne',
            ENNReal.ofReal_one, one_mul]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, ← hpos (neg_pos.2 ht)]
    have hsymm : ((MeasurableEquiv.vadd (-t) : X ≃ᵐ X).symm : X → X) = (t +ᵥ ·) := by
      funext x
      simp [MeasurableEquiv.symm_vadd]
    rw [← hsymm]
    exact measureEntropy_symm (MeasurableEquiv.vadd (-t) : X ≃ᵐ X) (measurePreserving_vadd (-t) μ)
  · have hid : ((0 : ℝ) +ᵥ · : X → X) = id := funext fun x ↦ zero_vadd ℝ x
    rw [hid, measureEntropy_id, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · rw [abs_of_pos ht, hpos ht]

variable (μ) in
/-- The time-`t` map of a measurable flow, `t ≠ 0`, has entropy zero exactly when the time-one map
does. -/
theorem measureEntropy_flow_eq_zero_iff {t : ℝ} (ht : t ≠ 0) :
    measureEntropy μ (t +ᵥ · : X → X) = 0 ↔ measureEntropy μ ((1 : ℝ) +ᵥ · : X → X) = 0 := by
  rw [measureEntropy_flow μ t, mul_eq_zero, or_iff_right (by simpa using ht)]

variable (μ) in
/-- The time-`t` map of a measurable flow, `t ≠ 0`, has infinite entropy exactly when the time-one
map does. -/
theorem measureEntropy_flow_eq_top_iff {t : ℝ} (ht : t ≠ 0) :
    measureEntropy μ (t +ᵥ · : X → X) = ∞ ↔ measureEntropy μ ((1 : ℝ) +ᵥ · : X → X) = ∞ := by
  rw [measureEntropy_flow μ t, ENNReal.mul_eq_top]
  simp [ht]

end MeasurableFlow

end TauCeti

namespace Flow

open TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Abramov's formula for a continuous flow.** For an invariant probability `ν` of a continuous
real flow, `h_ν(ϕ t) = |t| * h_ν(ϕ 1)` for every real `t`. -/
theorem measureEntropy_flow (ϕ : Flow ℝ X) {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities ϕ) (t : ℝ) :
    measureEntropy (ν : Measure X) (ϕ t) =
      ENNReal.ofReal |t| * measureEntropy (ν : Measure X) (ϕ 1) := by
  let := ϕ.toAddAction
  have : MeasurableVAdd₂ ℝ X := ⟨ϕ.cont'.measurable⟩
  have : VAddInvariantMeasure ℝ X (ν : Measure X) := ⟨fun s _ hA ↦
    (mem_flowInvariantProbabilities.1 hν s).measure_preimage hA.nullMeasurableSet⟩
  exact TauCeti.measureEntropy_flow (ν : Measure X) t

end Flow
