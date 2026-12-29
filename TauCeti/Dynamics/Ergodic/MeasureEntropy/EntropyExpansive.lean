/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Expansive.EntropyExpansive
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
import TauCeti.Dynamics.Ergodic.MeasureEntropy.CoverCount.Compact
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.Dynamics.Ergodic.MeasureEntropy.UpperSemicontinuous
import TauCeti.Dynamics.TopologicalEntropy.OrbitTracking
import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Measure entropy of entropy-expansive maps

Let `T` be a continuous map of a compact space, `μ` an invariant probability, and `a` a countable
measurable label whose atoms have diameter at most `ε`. Then
`h_μ(T) ≤ h_μ(T, a) + ⨆ x, h(T, W^s_ε(x))`
(`TauCeti.measureEntropy_le_partitionEntropyRate_add_iSup`), where `W^s_ε(x)` is the set of points
whose forward orbit stays within `ε` of that of `x`. This is the analogue for measure entropy of
`TauCeti.coverEntropy_le_coverEntropyEntourage_add_iSup`.

If `T` is entropy-expansive at scale `ε`, the last term vanishes. So every finite label with atoms
of diameter at most `ε` computes the entropy of every invariant probability
(`TauCeti.IsEntropyExpansive.measureEntropy_eq_partitionEntropyRate_of_finite`), and the entropy map
is upper semicontinuous (`TauCeti.IsEntropyExpansive.upperSemicontinuousOn_measureEntropy`).

## Proof

Let `B` exceed the entropies of the sets `W^s_ε(x)`. The points with a given itinerary of length `n`
for `a` follow one orbit within `ε` for the time `n`, so they are covered by at most `C * exp (n B)`
Bowen balls of a small radius. As in Goodwyn's inequality, a finite label `b`, restricted to closed
sets that carry most of the mass, has at most `2 ^ n` itineraries in each of these balls. Hence
`h_μ(T, b) ≤ h_μ(T, a) + B + log 2 + 1`. Applied to the iterates `T^[k]` and divided by `k`, this
gives `h_μ(T, b) ≤ h_μ(T, a) + B`.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology Uniformity

namespace TauCeti

section Rate

variable {X ι κ : Type*} [MeasurableSpace X] {μ : Measure X} [IsZeroOrProbabilityMeasure μ]
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] {T : X → X} {a : X → ι} {b : X → κ}

/-- If the conditional entropy of the length-`n` itinerary of `a` given that of `b` grows at most
like `C + n * c`, then `h(T, a) ≤ h(T, b) + c`. -/
theorem partitionEntropyRate_le_add_of_forall_conditionalPartitionEntropy_le
    (hT : MeasurePreserving T μ μ) (ha : Measurable a) (hb : Measurable b) {C c : ℝ}
    (h : ∀ n, conditionalPartitionEntropy μ (iteratedPartitionLabel T a n)
      (iteratedPartitionLabel T b n) ≤ ENNReal.ofReal (C + n * c)) :
    partitionEntropyRate μ T a ≤ partitionEntropyRate μ T b + ENNReal.ofReal c := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / n + c)) atTop (𝓝 (ENNReal.ofReal c)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).add_const c
  refine le_of_tendsto_of_tendsto (tendsto_partitionEntropyRate hT ha)
    ((tendsto_partitionEntropyRate hT hb).add hlim) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpair : countablePartitionEntropy μ (iteratedPartitionLabel T a n) ≤
      countablePartitionEntropy μ (iteratedPartitionLabel T b n) + ENNReal.ofReal (C + n * c) :=
    (countablePartitionEntropy_comp_le (μ := μ) (fun x ↦
      (iteratedPartitionLabel T a n x, iteratedPartitionLabel T b n x)) Prod.fst).trans <|
      (countablePartitionEntropy_pair_eq_add
        (measurable_iteratedPartitionLabel hT.measurable ha n) _).trans_le (by gcongr; exact h n)
  refine (ENNReal.div_le_div_right hpair _).trans_eq ?_
  rw [ENNReal.add_div, show C / n + c = (C + n * c) / n by field_simp,
    ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast]

end Rate

/-- The logarithm of `⌊R⌋₊ * 2 ^ n`, a bound for a number of itineraries. -/
private theorem log_floor_mul_two_pow_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    Real.log ((⌊R⌋₊ * 2 ^ n : ℕ) : ℝ) ≤ Real.log R + n * Real.log 2 := by
  have hfl : 0 < ⌊R⌋₊ := Nat.floor_pos.2 hR
  rw [← Real.log_pow, ← Real.log_mul (by linarith) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  gcongr
  exact Nat.floor_le (by linarith)

section Compact

variable {X κ : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {T : X → X}
  {a : X → κ} {ε : ℝ}

omit [Countable κ] in
/-- The counting step: a label `ζ` whose `Sum.inl` values are separated by an entourage has, under
the iterate `T^[k]`, conditional entropy at most `C + n * (k * B + log 2)` given the itinerary of
`a`, if the atoms of `a` have diameter at most `ε` and `B` exceeds the entropies of the sets
tracking an orbit. -/
private theorem exists_forall_conditionalPartitionEntropy_le [IsProbabilityMeasure μ]
    (hT : Continuous T) (ha : Measurable a) (hsmall : ∀ x y, a x = a y → dist x y ≤ ε)
    (hε : 0 ≤ ε) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, coverEntropy T (localStableSet T x ε) < B)
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] {ζ : X → ι ⊕ Unit}
    (hζ : Measurable ζ) {U : SetRel X X} (hU : U ∈ 𝓤 X) (hsep : IsInlSeparated ζ U) {k : ℕ}
    (hk : 0 < k) :
    ∃ C : ℝ, ∀ n : ℕ, conditionalPartitionEntropy μ (iteratedPartitionLabel T^[k] ζ n)
      (iteratedPartitionLabel T^[k] (iteratedPartitionLabel T a k) n) ≤
        ENNReal.ofReal (C + n * (k * B + Real.log 2)) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨C, hC₀, hC⟩ := exists_forall_coverMincard_le_mul_exp_pow hT hε hB hr
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC₀
  refine ⟨Real.log C, fun n ↦ ?_⟩
  have hTk := hT.measurable.iterate k
  set R : ℝ := C * Real.exp (n * k * B)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_exp (by positivity))
  have hexp : (C : ℝ≥0∞) * EReal.exp B ^ (n * k) = ENNReal.ofReal R := by
    rw [EReal.exp_coe, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul]
  refine (conditionalPartitionEntropy_le_ofReal_log_card (N := ⌊R⌋₊ * 2 ^ n) prob_le_one
    (measurable_iteratedPartitionLabel hTk hζ n) (measurable_iteratedPartitionLabel hTk
      (measurable_iteratedPartitionLabel hT.measurable ha k) n) fun j ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · -- the points with the itinerary `j` follow the orbit of any one of them, `x`
    by_cases hj : ∃ x, iteratedPartitionLabel T^[k] (iteratedPartitionLabel T a k) n x = j
    swap
    · exact ⟨∅, by simp, fun z hz ↦ (hj ⟨z, hz⟩).elim⟩
    obtain ⟨x, hx⟩ := hj
    have hle := (hC (n * k) x).trans_eq hexp
    obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff _ _ _ _).1 (lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENat.toENNReal_top, top_le_iff] at hle
      exact ENNReal.ofReal_ne_top hle)
    rw [← hcard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
    have hcov : IsDynCoverOf T^[k]
        (iteratedPartitionLabel T^[k] (iteratedPartitionLabel T a k) n ⁻¹' {j}) U n s := by
      intro z hz
      have hxz (i : ℕ) (hi : i < n * k) : dist (T^[i] x) (T^[i] z) ≤ ε := by
        refine hsmall _ _ ?_
        have h := hx.trans (mem_singleton_iff.1 hz).symm
        rw [iteratedPartitionLabel_iterate_iteratedPartitionLabel] at h
        simpa [Nat.mod_add_div] using congrFun (congrFun h (finProdFinEquiv.symm ⟨i, hi⟩).1)
          (finProdFinEquiv.symm ⟨i, hi⟩).2
      obtain ⟨y, hy, hzy⟩ := hs hxz
      refine ⟨y, hy, mem_dynEntourage.2 fun i hi ↦ ?_⟩
      rw [← iterate_mul]
      exact hrU (mem_dynEntourage.1 hzy _ (by rw [mul_comm]; gcongr))
    obtain ⟨S, hS, hmem⟩ := hsep.exists_finset_iteratedPartitionLabel hcov
    exact ⟨S, hS.trans (by gcongr; exact Nat.le_floor hle), hmem⟩
  · refine (log_floor_mul_two_pow_le hR n).trans_eq ?_
    rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
    ring

/-- The rate of a finite label is at most that of a label with small atoms plus a bound for the
entropies of the sets tracking an orbit. -/
private theorem partitionEntropyRate_le_add_ofReal [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hTc : Continuous T) (ha : Measurable a)
    (hsmall : ∀ x y, a x = a y → dist x y ≤ ε) (hε : 0 ≤ ε) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x, coverEntropy T (localStableSet T x ε) < B) {m : ℕ} {b : X → Fin m}
    (hb : Measurable b) :
    partitionEntropyRate μ T b ≤ partitionEntropyRate μ T a + ENNReal.ofReal B := by
  have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  -- the bound for the iterate `T^[k]`, divided by `k`
  have hk (k : ℕ) (hk : 0 < k) : partitionEntropyRate μ T b ≤
      partitionEntropyRate μ T a + ENNReal.ofReal (B + (Real.log 2 + 1) / k) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hak := measurable_iteratedPartitionLabel hT.measurable ha k
    have hbk := measurable_iteratedPartitionLabel hT.measurable hb k
    set L := ENNReal.ofReal (Real.log (Fintype.card (Fin k → Fin m)))
    obtain ⟨S, U, hS, hμS, hU, -, hsep⟩ :=
      exists_isOpen_entourage_isInlSeparated_restrictLabel (μ := μ) hbk (δ := (L + 1)⁻¹)
        (ENNReal.inv_ne_zero.2 (by finiteness))
    have hζ := measurable_restrictLabel hbk hS
    obtain ⟨C, hC⟩ := exists_forall_conditionalPartitionEntropy_le (μ := μ) hTc ha hsmall hε hB₀ hB
      hζ hU hsep hk
    have hcost : conditionalPartitionEntropy μ (iteratedPartitionLabel T b k)
        (restrictLabel (iteratedPartitionLabel T b k) S) ≤ 1 := by
      refine (conditionalPartitionEntropy_restrictLabel_le hbk hS).trans ?_
      calc μ Sᶜ * L ≤ (L + 1)⁻¹ * (L + 1) := by gcongr; exact le_self_add
        _ ≤ 1 := ENNReal.inv_mul_le_one _
    have hle : k * partitionEntropyRate μ T b ≤
        k * (partitionEntropyRate μ T a + ENNReal.ofReal (B + (Real.log 2 + 1) / k)) := by
      calc k * partitionEntropyRate μ T b
          = partitionEntropyRate μ T^[k] (iteratedPartitionLabel T b k) :=
            (partitionEntropyRate_iterate_iteratedPartitionLabel hT hb k).symm
        _ ≤ partitionEntropyRate μ T^[k] (iteratedPartitionLabel T a k) +
              ENNReal.ofReal (k * B + Real.log 2) + 1 :=
            (partitionEntropyRate_le_add_conditionalPartitionEntropy (hT.iterate k) hbk hζ).trans
              (add_le_add (partitionEntropyRate_le_add_of_forall_conditionalPartitionEntropy_le
                (hT.iterate k) hζ hak hC) hcost)
        _ = _ := by
            rw [partitionEntropyRate_iterate_iteratedPartitionLabel hT ha, add_assoc, mul_add,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) one_pos.le,
              ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hk'.le]
            congr 2
            field_simp
            ring
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hk.ne') (by finiteness)).1 hle
  have hlim : Tendsto (fun k : ℕ ↦ partitionEntropyRate μ T a +
      ENNReal.ofReal (B + (Real.log 2 + 1) / k)) atTop
      (𝓝 (partitionEntropyRate μ T a + ENNReal.ofReal B)) := by
    refine tendsto_const_nhds.add (ENNReal.tendsto_ofReal ?_)
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 + 1)).const_add B
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hk)

/-- **Measure entropy at a fixed scale** (Bowen). Let `T` be a continuous map of a compact space,
`μ` an invariant probability and `a` a countable measurable label whose atoms have diameter at most
`ε`. The entropy of `T` is at most the entropy rate of `a` plus the supremum over `x` of the
topological entropies of the sets `localStableSet T x ε` of points whose forward orbit stays within
`ε` of that of `x`. -/
theorem measureEntropy_le_partitionEntropyRate_add_iSup [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hTc : Continuous T) (ha : Measurable a)
    (hsmall : ∀ x y, a x = a y → dist x y ≤ ε) :
    (measureEntropy μ T : EReal) ≤ partitionEntropyRate μ T a +
      ⨆ x, coverEntropy T (localStableSet T x ε) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hε : 0 ≤ ε := (dist_self x₀).symm.trans_le (hsmall x₀ x₀ rfl)
  have hsup : 0 ≤ ⨆ x, coverEntropy T (localStableSet T x ε) :=
    (coverEntropy_nonneg T ⟨x₀, mem_localStableSet_self hε⟩).trans
      (le_iSup (fun x ↦ coverEntropy T (localStableSet T x ε)) x₀)
  refine EReal.le_add_of_forall_gt (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (ne_bot_of_le_ne_bot EReal.zero_ne_bot hsup)) fun r hr b hb ↦ ?_
  refine le_trans ?_ (add_le_add_left hr.le b)
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top => simp
  | coe B =>
    have hB₀ : 0 ≤ B := by exact_mod_cast hsup.trans hb.le
    have hle : measureEntropy μ T ≤ partitionEntropyRate μ T a + ENNReal.ofReal B := by
      rw [measureEntropy_eq_iSup_fin hT]
      exact iSup₂_le fun _ _ ↦ iSup_le fun hb' ↦ partitionEntropyRate_le_add_ofReal hT hTc ha
        hsmall hε hB₀ (fun x ↦ (le_iSup (fun x ↦ coverEntropy T (localStableSet T x ε)) x).trans_lt
          hb) hb'
    calc (measureEntropy μ T : EReal)
        ≤ ((partitionEntropyRate μ T a + ENNReal.ofReal B : ℝ≥0∞) : EReal) := by exact_mod_cast hle
      _ = partitionEntropyRate μ T a + B := by
          rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hB₀]

/-- **Small labels compute the entropy of an entropy-expansive map** (Bowen). Let `T` be a
continuous map of a compact space which is entropy-expansive at scale `ε`. Then every countable
measurable label of finite entropy whose atoms have diameter at most `ε` computes the entropy of
every invariant probability. -/
theorem IsEntropyExpansive.measureEntropy_eq_partitionEntropyRate
    [IsZeroOrProbabilityMeasure μ] (h : IsEntropyExpansive T ε) (hT : MeasurePreserving T μ μ)
    (hTc : Continuous T) (ha : Measurable a) (hfin : countablePartitionEntropy μ a ≠ ∞)
    (hsmall : ∀ x y, a x = a y → dist x y ≤ ε) :
    measureEntropy μ T = partitionEntropyRate μ T a := by
  refine le_antisymm ?_ (partitionEntropyRate_le_measureEntropy_of_countable T ha hfin)
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [measureEntropy_zero_measure]
  have hle := (measureEntropy_le_partitionEntropyRate_add_iSup hT hTc ha hsmall).trans
    (add_le_add_right (iSup_le fun x ↦ (isEntropyExpansive_def.1 h x).le) _)
  rw [add_zero] at hle
  exact_mod_cast hle

omit [Countable κ] in
/-- `TauCeti.IsEntropyExpansive.measureEntropy_eq_partitionEntropyRate` for a finite label, whose
entropy is always finite. -/
theorem IsEntropyExpansive.measureEntropy_eq_partitionEntropyRate_of_finite [Finite κ]
    [IsZeroOrProbabilityMeasure μ] (h : IsEntropyExpansive T ε) (hT : MeasurePreserving T μ μ)
    (hTc : Continuous T) (ha : Measurable a) (hsmall : ∀ x y, a x = a y → dist x y ≤ ε) :
    measureEntropy μ T = partitionEntropyRate μ T a :=
  h.measureEntropy_eq_partitionEntropyRate hT hTc ha (countablePartitionEntropy_ne_top μ a) hsmall

end Compact

/-- **The entropy map of an entropy-expansive map is upper semicontinuous.** If a continuous map `T`
of a compact metric space is entropy-expansive at a positive scale, the entropy `ν ↦ h_ν(T)` is
upper semicontinuous on the invariant probabilities, with the weak topology. -/
theorem IsEntropyExpansive.upperSemicontinuousOn_measureEntropy {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} {ε : ℝ}
    (h : IsEntropyExpansive T ε) (hε : 0 < ε) (hT : Continuous T) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T) :=
  upperSemicontinuousOn_measureEntropy_of_forall_small hT hε fun _ _ ha hsmall _ hη ↦
    h.measureEntropy_eq_partitionEntropyRate_of_finite (mem_invariantProbabilities.1 hη) hT ha
      hsmall

end TauCeti
