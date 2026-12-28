/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Integral.OuterIntegral.LIntegral
public import TauCeti.Probability.Process.Jump.Sum
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.OuterMeasure.OfAddContent
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Sums of the jumps of a process with predictable weights

Let `X` be a process with values in a pseudo-emetric space, indexed by a second countable linear
order with a least element, such that each `X t` is almost everywhere strongly measurable and
almost surely, at every time `s > ⊥`, the path is right-continuous and has a left value `X' s ω`.
Let `ν` be a measure on `ι × Ω` which satisfies the following two conditions.

* It is finite up to every time: `ν ([⊥, t] × Ω) < ∞` for all `t`.
* It dominates the `p`-th powers of the increments of `X` on the predictable rectangles:
  `E[1_A d(X u, X v) ^ p] ≤ ν ((u, v] × A)` for `u ≤ v` and `A ∈ 𝓕 u`.

Then for every predictable function `f : ι × Ω → [0, ∞]`,
`E[∑ s, f(s) d(X' s, X s) ^ p] ≤ ∫ f dν`,
where the sum is over all times `s > ⊥`.

For `p = 2` both conditions hold for a square-integrable martingale `X` and the Doléans measure `ν`
of its predictable quadratic variation. The second one is the hypothesis on `ν` in the construction
of the stochastic integral against `X`, where `ν` is finite. Neither the martingale property nor an
inner product is used here.

The sum over the times is not assumed to be measurable in `ω`, and the inequality holds for its
outer expectation `TauCeti.outerLIntegral`. This gives the statement for the expectation, and the
almost sure finiteness of the sum when `∫ f dν` is finite. The outer expectation is also what makes
the proof work. For the indicator `f` of a set `D ⊆ ι × Ω`, the left-hand side is an outer measure
of `D`. On a predictable rectangle it is at most `ν D`, by a bound of the sum of the jumps by sums
of increments along finite grids. The predictable rectangles form a semiring of sets which generates
the predictable σ-algebra, and `ν` is finite up to every time, hence the same bound holds for all
predictable sets.

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one.

## Main statements

* `TauCeti.outerLIntegral_tsum_mul_edist_rpow_le`, `TauCeti.lintegral_tsum_mul_edist_rpow_le`: the
  inequality for the outer expectation and for the expectation.
* `TauCeti.outerLIntegral_tsum_Ioc_mul_edist_rpow_le`: the inequality for the times of `(⊥, t]`.
* `TauCeti.ae_tsum_mul_edist_rpow_lt_top`, `TauCeti.ae_forall_tsum_Ioc_mul_edist_rpow_lt_top`:
  almost sure finiteness of the sums over all times, and over `(⊥, t]` for all `t`.
* `TauCeti.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`,
  `TauCeti.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top`: the case `f = ‖V‖²`, `p = 2`, for
  processes with values in normed spaces.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22 for the squared jumps of a martingale without weights.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {ν : Measure (ι × Ω)}

section EDist

variable [PseudoEMetricSpace E] {X X' : ι → Ω → E} {p : ℝ}
  (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) (Ioi ⊥))
  (hX' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, edist (X u ω) (X v ω) ^ p ∂P ≤ ν (Ioc u v ×ˢ A))

include hX hX_rc hX' hν

/-- The bound for the indicator of a predictable rectangle `(u, v] × A`. -/
private theorem outerLIntegral_tsum_indicator_Ioc_prod_le {u v : ι} (huv : u ≤ v) {A : Set Ω}
    (hA : MeasurableSet[𝓕 u] A) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι),
      (Ioc u v ×ˢ A).indicator 1 (s.val, ω) * edist (X' s ω) (X s ω) ^ p) ≤ ν (Ioc u v ×ˢ A) := by
  have hAm : MeasurableSet A := 𝓕.le u A hA
  have heq : (fun ω ↦ ∑' s : Ioi (⊥ : ι),
      (Ioc u v ×ˢ A).indicator 1 (s.val, ω) * edist (X' s ω) (X s ω) ^ p) =
      A.indicator fun ω ↦ ∑' s : Ioc u v, edist (X' s ω) (X s ω) ^ p := by
    ext ω
    rw [tsum_subtype (Ioi ⊥) fun s ↦ (Ioc u v ×ˢ A).indicator 1 (s, ω) * edist (X' s ω) (X s ω) ^ p]
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, tsum_subtype (Ioc u v) fun s ↦ edist (X' s ω) (X s ω) ^ p]
      refine tsum_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioc u v
      · have : s ∈ Ioi ⊥ := bot_le.trans_lt hs.1
        simp [hs, this, hω, -mem_Ioc, -mem_Ioi]
      · simp [hs, -mem_Ioc, indicator_apply]
    · simp [hω]
  rw [heq, outerLIntegral_indicator hAm]
  suffices h : ∃ g : Ω → ℝ≥0∞, AEMeasurable g (P.restrict A) ∧
      (∀ᵐ ω ∂P.restrict A, ∑' s : Ioc u v, edist (X' s ω) (X s ω) ^ p ≤ g ω) ∧
      ∫⁻ ω in A, g ω ∂P ≤ ν (Ioc u v ×ˢ A) by
    obtain ⟨g, hg, hle, hgν⟩ := h
    exact (outerLIntegral_le_lintegral_of_ae hg hle).trans hgν
  refine (isLeast_Icc huv).exists_aemeasurable_tsum_edist_rpow_le (J := Icc u v) (S := Ioc u v)
    (fun s hs ↦ ⟨Ioc_subset_Icc_self hs, hs.1⟩) (fun t _ ↦ (hX t).restrict)
    (ae_restrict_of_ae <| hX_rc.mono fun ω h s hs ↦ ?_)
    (ae_restrict_of_ae <| hX'.mono fun ω h s hs ↦ h s (bot_le.trans_lt hs.1)) fun N x hx hxJ _ ↦ ?_
  · exact (continuousWithinAt_Ioi_iff_Ici.1
      (isOpen_Ioi.isRightContinuousOn_iff.1 h s (bot_le.trans_lt hs.1))).mono inter_subset_right
  · calc ∫⁻ ω in A, ∑ i ∈ Finset.range N, edist (X (x i) ω) (X (x (i + 1)) ω) ^ p ∂P
      _ = ∑ i ∈ Finset.range N, ∫⁻ ω in A, edist (X (x i) ω) (X (x (i + 1)) ω) ^ p ∂P :=
        lintegral_finsetSum' _ fun i _ ↦ (((hX _).edist (hX _)).pow_const p).restrict
      _ ≤ ∑ i ∈ Finset.range N, ν (Ioc (x i) (x (i + 1)) ×ˢ A) :=
        Finset.sum_le_sum fun i _ ↦ hν _ _ (hx i.le_succ) A (𝓕.mono (hxJ i).1 _ hA)
      _ = ν (⋃ i ∈ Finset.range N, Ioc (x i) (x (i + 1)) ×ˢ A) :=
        (measure_biUnion_finset (fun i _ j _ hij ↦
          (Monotone.pairwise_disjoint_on_Ioc_succ hx hij).set_prod_left A A)
          fun i _ ↦ measurableSet_Ioc.prod hAm).symm
      _ ≤ ν (Ioc u v ×ˢ A) := measure_mono <| iUnion₂_subset fun i _ ↦
        prod_mono_left (Ioc_subset_Ioc (hxJ i).1 (hxJ (i + 1)).2)

variable (hν_fin : ∀ t, ν (Iic t ×ˢ univ) ≠ ∞)

include hν_fin

/-- The bound for the indicator of a predictable set. -/
private theorem outerLIntegral_tsum_indicator_le {D : Set (ι × Ω)}
    (hD : MeasurableSet[𝓕.predictable] D) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι),
      D.indicator 1 (s.val, ω) * edist (X' s ω) (X s ω) ^ p) ≤ ν D := by
  -- as a function of the set, the left-hand side is an outer measure
  let θ : OuterMeasure (ι × Ω) :=
    { measureOf := fun D ↦ outerLIntegral P fun ω ↦ ∑' s : Ioi (⊥ : ι),
        D.indicator 1 (s.val, ω) * edist (X' s ω) (X s ω) ^ p
      empty := by simp
      mono := fun {D D'} h ↦ outerLIntegral_mono fun ω ↦ tsum_le_tsum fun s ↦ by
        gcongr
      iUnion_nat := fun D _ ↦ by
        refine (outerLIntegral_mono fun ω ↦ ?_).trans (outerLIntegral_tsum_le P _)
        rw [tsum_comm]
        refine tsum_le_tsum fun s ↦ ?_
        rw [ENNReal.tsum_mul_right]
        gcongr
        by_cases h : (s.val, ω) ∈ ⋃ i, D i
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          refine le_trans ?_ (le_tsum _ i)
          simp [h, hi]
        · simp [h] }
  obtain ⟨S, hS, hS_univ⟩ := 𝓕.isCountablySpanning_elementarySets
  have hfin (n : ℕ) : ν (S n) ≠ ∞ := by
    rcases 𝓕.mem_elementarySets_iff.1 (hS n) with ⟨A, -, h⟩ | ⟨s, t, A, -, h⟩ <;> rw [h]
    · exact measure_ne_top_of_subset (prod_mono (by simp) (subset_univ A)) (hν_fin ⊥)
    · exact measure_ne_top_of_subset (prod_mono Ioc_subset_Iic_self (subset_univ A)) (hν_fin t)
  have htrim {D : Set (ι × Ω)} (hD : MeasurableSet[𝓕.predictable] D) :
      ν.trim 𝓕.predictable_le_prod D = ν D :=
    trim_measurableSet_eq 𝓕.predictable_le_prod hD
  have hle (D : Set (ι × Ω)) : θ D ≤ ν.trim 𝓕.predictable_le_prod D := by
    let : MeasurableSpace (ι × Ω) := 𝓕.predictable
    refine 𝓕.isSetSemiring_elementarySets.le_toOuterMeasure
      𝓕.predictable_eq_generateFrom_elementarySets ⟨S, hS, fun n ↦ ?_, hS_univ⟩ (fun D hD ↦ ?_) D
    · rw [htrim (𝓕.measurableSet_predictable_of_mem_elementarySets (hS n))]
      exact (hfin n).lt_top
    rw [htrim (𝓕.measurableSet_predictable_of_mem_elementarySets hD)]
    rcases 𝓕.mem_elementarySets_iff.1 hD with ⟨A, -, rfl⟩ | ⟨u, v, A, hA, rfl⟩
    · refine le_of_eq_of_le ?_ zero_le
      refine outerLIntegral_eq_zero_iff.2 (ae_of_all _ fun ω ↦ tsum_eq_zero_iff.2 fun s ↦ ?_)
      simp [s.property.ne']
    · rcases le_or_gt u v with huv | huv
      · exact outerLIntegral_tsum_indicator_Ioc_prod_le hX hX_rc hX' hν huv hA
      · rw [Ioc_eq_empty huv.not_gt, empty_prod, measure_empty]
        exact zero_le
  exact (hle D).trans_eq (htrim hD)

/-- **Jump sums with predictable weights.** Let each `X t` be almost everywhere strongly measurable
and let the paths of `X` be almost surely right-continuous with left values `X' s ω` at the times
`s > ⊥`. Let `ν` dominate the expectations `E[1_A d(X u, X v) ^ p]` on the predictable rectangles
`(u, v] × A`, and be finite on `[⊥, t] × Ω` for every `t`. For every predictable `f ≥ 0`, the outer
expectation of the sum of `f(s) d(X' s, X s) ^ p` over the times `s > ⊥` is at most `∫ f dν`. -/
theorem outerLIntegral_tsum_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), f (s.val, ω) * edist (X' s ω) (X s ω) ^ p) ≤
      ∫⁻ q, f q ∂ν := by
  let J (ω : Ω) (s : Ioi (⊥ : ι)) : ℝ≥0∞ := edist (X' s ω) (X s ω) ^ p
  refine @Measurable.ennreal_induction _ 𝓕.predictable
    (fun f ↦ outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), f (s.val, ω) * J ω s) ≤ ∫⁻ q, f q ∂ν)
    (fun c D hD ↦ ?_) (fun f g _ hf _ hfJ hgJ ↦ ?_) (fun f hf hf_mono hfJ ↦ ?_) f hf
  · have hc (q : ι × Ω) : D.indicator (fun _ ↦ c) q = c * D.indicator 1 q := by
      by_cases hq : q ∈ D <;> simp [hq]
    simp_rw [hc, mul_assoc, ENNReal.tsum_mul_left]
    rw [outerLIntegral_const_mul, lintegral_const_mul c
      (measurable_one.indicator (𝓕.predictable_le_prod _ hD)),
      lintegral_indicator_one (𝓕.predictable_le_prod _ hD)]
    gcongr
    exact outerLIntegral_tsum_indicator_le hX hX_rc hX' hν hν_fin hD
  · simp_rw [Pi.add_apply, add_mul, tsum_add]
    rw [lintegral_add_left (hf.mono 𝓕.predictable_le_prod le_rfl)]
    exact (outerLIntegral_add_le P _ _).trans (add_le_add hfJ hgJ)
  · have hsup (ω : Ω) : ∑' s : Ioi (⊥ : ι), (⨆ n, f n (s.val, ω)) * J ω s =
        ⨆ n, ∑' s : Ioi (⊥ : ι), f n (s.val, ω) * J ω s := by
      simp_rw [ENNReal.iSup_mul, tsum_eq_iSup_sum]
      rw [iSup_comm]
      refine iSup_congr fun t ↦ ENNReal.finsetSum_iSup_of_monotone fun s m n hmn ↦ ?_
      exact mul_le_mul_left (hf_mono hmn _) _
    simp_rw [hsup]
    rw [outerLIntegral_iSup, lintegral_iSup (fun n ↦ (hf n).mono 𝓕.predictable_le_prod le_rfl)
      hf_mono]
    · exact iSup_mono hfJ
    · exact fun m n hmn ω ↦ tsum_le_tsum fun s ↦ mul_le_mul_left (hf_mono hmn _) _

/-- **Jump sums with predictable weights**, for the expectation. Let `X` and `ν` be as in
`TauCeti.outerLIntegral_tsum_mul_edist_rpow_le`, the version for the outer expectation; in
particular `ν` is finite on `[⊥, t] × Ω` for every `t`. Then the expected sum of
`f(s) d(X' s, X s) ^ p` over the times `s > ⊥` is at most `∫ f dν`. -/
theorem lintegral_tsum_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f) :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), f (s.val, ω) * edist (X' s ω) (X s ω) ^ p ∂P ≤ ∫⁻ q, f q ∂ν :=
  (lintegral_le_outerLIntegral _ _).trans
    (outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf)

/-- **Jump sums with predictable weights**, over `(⊥, t]`. Let `X` and `ν` be as in
`TauCeti.outerLIntegral_tsum_mul_edist_rpow_le`; in particular `ν` is finite on `[⊥, r] × Ω` for
every `r`. Then the outer expectation of the sum of `f(s) d(X' s, X s) ^ p` over the times `s` of
`(⊥, t]` is at most the integral of `f` for `ν` on `(⊥, t] × Ω`. -/
theorem outerLIntegral_tsum_Ioc_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) (t : ι) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioc ⊥ t, f (s.val, ω) * edist (X' s ω) (X s ω) ^ p) ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, f q ∂ν := by
  have hm : MeasurableSet[𝓕.predictable] (Ioc ⊥ t ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod ⊥ t .univ
  rw [← lintegral_indicator (𝓕.predictable_le_prod _ hm)]
  refine le_of_eq_of_le (congrArg _ ?_) (outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν
    hν_fin (hf.indicator hm))
  ext ω
  rw [tsum_subtype (Ioi ⊥) fun s ↦
      (Ioc ⊥ t ×ˢ univ).indicator f (s, ω) * edist (X' s ω) (X s ω) ^ p,
    tsum_subtype (Ioc ⊥ t) fun s ↦ f (s, ω) * edist (X' s ω) (X s ω) ^ p]
  refine tsum_congr fun s ↦ ?_
  by_cases h0 : ⊥ < s <;> by_cases hs : s ≤ t <;> simp [h0, hs, indicator_apply]

/-- Let `X` and `ν` be as in `TauCeti.outerLIntegral_tsum_mul_edist_rpow_le`; in particular `ν` is
finite on `[⊥, t] × Ω` for every `t`. If the predictable function `f ≥ 0` is integrable for `ν`,
then the sum of `f(s) d(X' s, X s) ^ p` over all times `s > ⊥` is almost surely finite. -/
theorem ae_tsum_mul_edist_rpow_lt_top {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f)
    (hf_fin : ∫⁻ q, f q ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' s : Ioi (⊥ : ι), f (s.val, ω) * edist (X' s ω) (X s ω) ^ p < ∞ :=
  ae_lt_top_of_outerLIntegral_ne_top
    ((outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf).trans_lt hf_fin.lt_top).ne

/-- Let `X` and `ν` be as in `TauCeti.outerLIntegral_tsum_mul_edist_rpow_le`; in particular `ν` is
finite on `[⊥, t] × Ω` for every `t`. If the predictable function `f ≥ 0` is integrable for `ν` on
`(⊥, t] × Ω` for every `t`, then almost surely the sum of `f(s) d(X' s, X s) ^ p` over `(⊥, t]` is
finite for every `t`. -/
theorem ae_forall_tsum_Ioc_mul_edist_rpow_lt_top {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f)
    (hf_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, f q ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, f (s.val, ω) * edist (X' s ω) (X s ω) ^ p < ∞ := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ ae_lt_top_of_outerLIntegral_ne_top
    ((outerLIntegral_tsum_Ioc_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf (u n)).trans_lt
      (hf_fin (u n)).lt_top).ne] with ω hω t
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
  exact (tsum_mono_subtype (fun s ↦ f (s, ω) * edist (X' s ω) (X s ω) ^ p)
    (Ioc_subset_Ioc_right hn)).trans_lt (hω n)

end EDist

section Norm

variable {F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {X X' : ι → Ω → F}
  {V : ι → Ω → E}
  (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) (Ioi ⊥))
  (hX' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
  (hν_fin : ∀ t, ν (Iic t ×ˢ univ) ≠ ∞)

include hX hX_rc hX' hν hν_fin

/-- **Squared jumps with predictable weights.** Let each `X t` be almost everywhere strongly
measurable and let the paths of `X` be almost surely right-continuous with left values `X' s ω` at
the times `s > ⊥`. Let `ν` dominate the expectations `E[1_A ‖X v - X u‖²]` on the predictable
rectangles `(u, v] × A`, and be finite on `[⊥, t] × Ω` for every `t`. For every predictable process
`V`, the outer expectation of the sum of `‖V s‖² ‖X s - X' s‖²` over the times `s > ⊥` is at most
`∫ ‖V‖² dν`. -/
theorem outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le (hV : IsStronglyPredictable 𝓕 V) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖X s ω - X' s ω‖ₑ ^ 2) ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simp_rw [← eDist_eq_eNorm_sub, ← ENNReal.rpow_two (edist _ _)] at hν ⊢
  simp_rw [edist_comm (X _ _) (X' _ _)]
  exact outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX'
    (fun u v huv A hA ↦ by simpa only [edist_comm (X u _)] using hν u v huv A hA) hν_fin
    (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2)

/-- Let `X` and `ν` be as in `TauCeti.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`; in
particular `ν` is finite on `[⊥, t] × Ω` for every `t`. If `‖V‖²` is integrable for `ν` on
`(⊥, t] × Ω` for every `t`, then almost surely the sum of `‖V s‖² ‖X s - X' s‖²` over the times `s`
of `(⊥, t]` is finite for every `t`. -/
theorem ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top (hV : IsStronglyPredictable 𝓕 V)
    (hV_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖X s ω - X' s ω‖ₑ ^ 2 < ∞ := by
  simp_rw [← eDist_eq_eNorm_sub, ← ENNReal.rpow_two (edist _ _)] at hν ⊢
  simp_rw [edist_comm (X _ _) (X' _ _)]
  exact ae_forall_tsum_Ioc_mul_edist_rpow_lt_top hX hX_rc hX'
    (fun u v huv A hA ↦ by simpa only [edist_comm (X u _)] using hν u v huv A hA) hν_fin
    (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2) hV_fin

end Norm

end TauCeti
