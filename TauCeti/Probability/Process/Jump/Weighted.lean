/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Integral.OuterIntegral.LIntegral
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Integral.OuterIntegral.SetSemiring
import TauCeti.Probability.Process.Jump.Sum
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Sums of the jumps of a process with predictable weights

Let `X` be a process with values in a pseudo-emetric space, indexed by a second countable linear
order with a least element, such that each `X t` is almost everywhere strongly measurable and
almost surely, at every time `s > ⊥`, the path is right-continuous and has a left value `X' s ω`.
Let `ν` be a measure on `ι × Ω` which satisfies the following two conditions.

* It is finite on bounded time intervals: `ν ((⊥, t] × Ω) < ∞` for all `t`.
* It dominates the `p`-th powers of the increments of `X` on the predictable rectangles:
  `E[1_A d(X v, X u) ^ p] ≤ ν ((u, v] × A)` for `u ≤ v` and `A ∈ 𝓕 u`.

Then for every predictable function `f : ι × Ω → [0, ∞]`,
`E[∑ s, f(s) d(X s, X' s) ^ p] ≤ ∫ f dν`,
where the sum is over all times `s > ⊥`.

For `p = 2` this is the weighted Bessel inequality
`E[∑ s, ‖V s‖² ‖X s - X' s‖²] ≤ ∫ ‖V‖² dν`
(`TauCeti.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le`). Neither the martingale property nor an
inner product is used: `X` can be a martingale with values in a Banach space. The second condition
is then the hypothesis on `ν` in the construction of the stochastic integral against `X`. For a
Hilbert-valued martingale, `ν` can be the Doléans measure of a compensator of `‖X‖²`; this case is
in `TauCeti.Probability.Martingale.JumpSum.Weighted`. With `V = 1` it is Bessel's inequality for the
jumps of a martingale.

## Proof

The sum over the jumps runs over uncountably many times and is not assumed to be measurable in `ω`,
so the bounds are first proved for its outer integral `TauCeti.outerLIntegral`. If `f` is the
indicator of a predictable rectangle, the inequality follows from a bound of the sum of the jumps by
sums of increments along finite grids. The predictable rectangles form a semiring of sets, and the
outer integral is countably subadditive, so the inequality extends to the nonnegative predictable
functions (`MeasureTheory.IsSetSemiring.outerLIntegral_tsum_mul_le_lintegral`).

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one.

## Main statements

In the names, `tsum_Ioi` is for a sum over all times `s > ⊥`, and `tsum` alone is for a sum over the
times of `(⊥, t]`.

* `TauCeti.outerLIntegral_tsum_Ioi_mul_edist_rpow_le`,
  `TauCeti.lintegral_tsum_Ioi_mul_edist_rpow_le`: the inequality over all times, for the outer
  expectation and for the expectation.
* `TauCeti.outerLIntegral_tsum_mul_edist_rpow_le`, `TauCeti.lintegral_tsum_mul_edist_rpow_le`: the
  inequality over `(⊥, t]`, for the outer expectation and for the expectation.
* `TauCeti.ae_tsum_Ioi_mul_edist_rpow_lt_top`, `TauCeti.ae_forall_tsum_mul_edist_rpow_lt_top`:
  almost sure finiteness of the sums over all times, and over `(⊥, t]` for all `t`.
* `TauCeti.outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le`,
  `TauCeti.outerLIntegral_tsum_mul_eNorm_sub_sq_le`: the case `p = 2`, for processes with values in
  normed spaces, over all times and over `(⊥, t]`.
* `TauCeti.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le`,
  `TauCeti.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`: the weighted Bessel inequality, over all
  times and over `(⊥, t]`.
* `TauCeti.ae_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_lt_top`,
  `TauCeti.ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top`: almost sure summability of the weighted
  squared jumps.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22 for the squared jumps of a martingale without weights.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace TauCeti

/-- The sum over the times after `⊥` of `f` cut off outside `(u, v] × A`, with weights `a`, is the
sum over `(u, v]`, cut off outside `A`. -/
private theorem tsum_Ioi_indicator_Ioc_prod_mul {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] (u v : ι)
    (A : Set Ω) (f : ι × Ω → ℝ≥0∞) (a : ι → Ω → ℝ≥0∞) (ω : Ω) :
    ∑' s : Ioi (⊥ : ι), (Ioc u v ×ˢ A).indicator f (s.val, ω) * a s ω =
      A.indicator (fun ω ↦ ∑' s : Ioc u v, f (s.val, ω) * a s ω) ω := by
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω, tsum_subtype (Ioi ⊥) fun s ↦ (Ioc u v ×ˢ A).indicator f (s, ω) * a s ω,
      tsum_subtype (Ioc u v) fun s ↦ f (s, ω) * a s ω]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioc u v
    · have : s ∈ Ioi ⊥ := bot_le.trans_lt hs.1
      simp [hs, this, hω, -mem_Ioc, -mem_Ioi]
    · simp [hs, -mem_Ioc, indicator_apply]
  · simp [hω]

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {ν : Measure (ι × Ω)}

section EDist

variable [PseudoEMetricSpace E] {X X' : ι → Ω → E} {p : ℝ}
  (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) (Ioi ⊥))
  (hX' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, edist (X v ω) (X u ω) ^ p ∂P ≤ ν (Ioc u v ×ˢ A))

include hX hX_rc hX' hν

/-- The bound for the indicator of a predictable rectangle `(u, v] × A`. -/
private theorem outerLIntegral_tsum_Ioi_indicator_Ioc_prod_le {u v : ι} (huv : u ≤ v) {A : Set Ω}
    (hA : MeasurableSet[𝓕 u] A) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι),
      (Ioc u v ×ˢ A).indicator 1 (s.val, ω) * edist (X s ω) (X' s ω) ^ p) ≤ ν (Ioc u v ×ˢ A) := by
  have hAm : MeasurableSet A := 𝓕.le u A hA
  simp_rw [tsum_Ioi_indicator_Ioc_prod_mul u v A 1 fun s ω ↦ edist (X s ω) (X' s ω) ^ p,
    Pi.one_apply, one_mul]
  rw [outerLIntegral_indicator hAm]
  simp_rw [edist_comm (X _ _) (X' _ _)]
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
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [edist_comm (X (x i) _)] using
            hν _ _ (hx i.le_succ) A (𝓕.mono (hxJ i).1 _ hA)
      _ = ν (⋃ i ∈ Finset.range N, Ioc (x i) (x (i + 1)) ×ˢ A) :=
        (measure_biUnion_finset (fun i _ j _ hij ↦
          (Monotone.pairwise_disjoint_on_Ioc_succ hx hij).set_prod_left A A)
          fun i _ ↦ measurableSet_Ioc.prod hAm).symm
      _ ≤ ν (Ioc u v ×ˢ A) := measure_mono <| iUnion₂_subset fun i _ ↦
        prod_mono_left (Ioc_subset_Ioc (hxJ i).1 (hxJ (i + 1)).2)

variable (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)

include hν_fin

/-- **Jump sums with predictable weights.** Let each `X t` be almost everywhere strongly measurable
and let the paths of `X` be almost surely right-continuous with left values `X' s ω` at the times
`s > ⊥`. Let `ν` dominate the expectations `E[1_A d(X v, X u) ^ p]` on the predictable rectangles
`(u, v] × A`, and be finite on `(⊥, t] × Ω` for every `t`. For every predictable `f ≥ 0`, the outer
expectation of the sum of `f(s) d(X s, X' s) ^ p` over the times `s > ⊥`, which need not be
measurable, is at most `∫ f dν`. -/
theorem outerLIntegral_tsum_Ioi_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), f (s.val, ω) * edist (X s ω) (X' s ω) ^ p) ≤
      ∫⁻ q, f q ∂ν := by
  -- `ν` may charge the initial time, where there is no jump: remove this part of it
  let ρ : Measure[𝓕.predictable] (ι × Ω) :=
    (ν.restrict (Ioi ⊥ ×ˢ univ)).trim 𝓕.predictable_le_prod
  have hρ {R : Set (ι × Ω)} (hR : R ∈ 𝓕.elementarySets) :
      ρ R = ν (R ∩ Ioi ⊥ ×ˢ univ) := by
    have hR' := 𝓕.measurableSet_predictable_of_mem_elementarySets hR
    rw [trim_measurableSet_eq _ hR', Measure.restrict_apply (𝓕.predictable_le_prod _ hR')]
  have hsub (u v : ι) : Ioc u v ⊆ Ioi ⊥ := fun s hs ↦ bot_le.trans_lt hs.1
  have hρ_fin : ∀ R ∈ 𝓕.elementarySets, ρ R ≠ ∞ := by
    intro R hR
    rw [hρ hR]
    rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, -, rfl⟩ | ⟨u, v, A, -, rfl⟩
    · simp [prod_inter_prod]
    · exact measure_ne_top_of_subset (inter_subset_left.trans
        (prod_mono (Ioc_subset_Ioc_left bot_le) (subset_univ A))) (hν_fin v)
  have hspan : ρ.FiniteSpanningSetsIn 𝓕.elementarySets :=
    let t := 𝓕.isCountablySpanning_elementarySets
    { set := t.choose
      set_mem := t.choose_spec.1
      finite := fun n ↦ (hρ_fin _ (t.choose_spec.1 n)).lt_top
      spanning := t.choose_spec.2 }
  have hrect : ∀ R ∈ 𝓕.elementarySets, outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι),
      R.indicator 1 ((s : ι), ω) * edist (X s ω) (X' s ω) ^ p) ≤ ρ R := by
    intro R hR
    rw [hρ hR]
    rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, -, rfl⟩ | ⟨u, v, A, hA, rfl⟩
    · have h0 (s : Ioi (⊥ : ι)) (ω : Ω) :
          ({⊥} ×ˢ A).indicator (1 : ι × Ω → ℝ≥0∞) ((s : ι), ω) = 0 := by
        simp [(mem_Ioi.1 s.property).ne']
      simp [h0]
    rcases lt_or_ge v u with hvu | huv
    · simp [Ioc_eq_empty hvu.not_gt]
    rw [inter_eq_left.2 (prod_mono (hsub u v) (subset_univ A))]
    exact outerLIntegral_tsum_Ioi_indicator_Ioc_prod_le hX hX_rc hX' hν huv hA
  refine (𝓕.isSetSemiring_elementarySets.outerLIntegral_tsum_mul_le_lintegral (P := P)
    (T := Ioi ⊥) (a := fun s ω ↦ edist (X s ω) (X' s ω) ^ p) (mα := 𝓕.predictable)
    𝓕.predictable_eq_generateFrom_elementarySets hspan hrect hf).trans ?_
  rw [lintegral_trim _ hf]
  exact setLIntegral_le_lintegral _ _

/-- **Jump sums with predictable weights**, for the expectation. Let `X` and `ν` be as in
`TauCeti.outerLIntegral_tsum_Ioi_mul_edist_rpow_le`, the version for the outer expectation; in
particular `ν` is finite on `(⊥, t] × Ω` for every `t`. Then the expected sum of
`f(s) d(X s, X' s) ^ p` over the times `s > ⊥` is at most `∫ f dν`. -/
theorem lintegral_tsum_Ioi_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f) :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), f (s.val, ω) * edist (X s ω) (X' s ω) ^ p ∂P ≤ ∫⁻ q, f q ∂ν :=
  (lintegral_le_outerLIntegral _ _).trans
    (outerLIntegral_tsum_Ioi_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf)

/-- **Jump sums with predictable weights**, over `(⊥, t]`. Let `X` and `ν` be as in
`TauCeti.outerLIntegral_tsum_Ioi_mul_edist_rpow_le`; in particular `ν` is finite on `(⊥, r] × Ω` for
every `r`. Then the outer expectation of the sum of `f(s) d(X s, X' s) ^ p` over the times `s` of
`(⊥, t]` is at most the integral of `f` for `ν` on `(⊥, t] × Ω`. -/
theorem outerLIntegral_tsum_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) (t : ι) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioc ⊥ t, f (s.val, ω) * edist (X s ω) (X' s ω) ^ p) ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, f q ∂ν := by
  have hm : MeasurableSet[𝓕.predictable] (Ioc ⊥ t ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod ⊥ t .univ
  rw [← lintegral_indicator (𝓕.predictable_le_prod _ hm)]
  simpa only [tsum_Ioi_indicator_Ioc_prod_mul ⊥ t univ f fun s ω ↦ edist (X s ω) (X' s ω) ^ p,
    indicator_univ] using
    outerLIntegral_tsum_Ioi_mul_edist_rpow_le hX hX_rc hX' hν hν_fin (hf.indicator hm)

/-- **Jump sums with predictable weights**, over `(⊥, t]`, for the expectation. Let `X` and `ν` be
as in `TauCeti.outerLIntegral_tsum_Ioi_mul_edist_rpow_le`; in particular `ν` is finite on
`(⊥, r] × Ω` for every `r`. Then the expected sum of `f(s) d(X s, X' s) ^ p` over the times `s` of
`(⊥, t]` is at most the integral of `f` for `ν` on `(⊥, t] × Ω`. -/
theorem lintegral_tsum_mul_edist_rpow_le {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f)
    (t : ι) :
    ∫⁻ ω, ∑' s : Ioc ⊥ t, f (s.val, ω) * edist (X s ω) (X' s ω) ^ p ∂P ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, f q ∂ν :=
  (lintegral_le_outerLIntegral _ _).trans
    (outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf t)

/-- Let `X` and `ν` be as in `TauCeti.outerLIntegral_tsum_Ioi_mul_edist_rpow_le`; in particular `ν`
is finite on `(⊥, t] × Ω` for every `t`. If the predictable function `f ≥ 0` is integrable for `ν`,
then the sum of `f(s) d(X s, X' s) ^ p` over all times `s > ⊥` is almost surely finite. -/
theorem ae_tsum_Ioi_mul_edist_rpow_lt_top {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f)
    (hf_fin : ∫⁻ q, f q ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' s : Ioi (⊥ : ι), f (s.val, ω) * edist (X s ω) (X' s ω) ^ p < ∞ :=
  ae_lt_top_of_outerLIntegral_ne_top <| ne_top_of_le_ne_top hf_fin <|
    outerLIntegral_tsum_Ioi_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf

/-- Let `X` and `ν` be as in `TauCeti.outerLIntegral_tsum_Ioi_mul_edist_rpow_le`; in particular `ν`
is finite on `(⊥, t] × Ω` for every `t`. If the predictable function `f ≥ 0` is integrable for `ν`
on `(⊥, t] × Ω` for every `t`, then almost surely the sum of `f(s) d(X s, X' s) ^ p` over `(⊥, t]`
is finite for every `t`. -/
theorem ae_forall_tsum_mul_edist_rpow_lt_top {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f)
    (hf_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, f q ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, f (s.val, ω) * edist (X s ω) (X' s ω) ^ p < ∞ := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ ae_lt_top_of_outerLIntegral_ne_top
    ((outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf (u n)).trans_lt
      (hf_fin (u n)).lt_top).ne] with ω hω t
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
  exact (tsum_mono_subtype (fun s ↦ f (s, ω) * edist (X s ω) (X' s ω) ^ p)
    (Ioc_subset_Ioc_right hn)).trans_lt (hω n)

end EDist

section Norm

variable {F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {X X' : ι → Ω → F}
  {V : ι → Ω → E}
  (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
  (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) (Ioi ⊥))
  (hX' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))

include hX hν hν_fin hX_rc hX'

/-- **The weighted Bessel inequality**, for nonnegative predictable functions. Let each `X t` be
almost everywhere strongly measurable and let the paths of `X` be almost surely right-continuous
with left values `X' s ω` at the times `s > ⊥`. Let `ν` be finite on bounded time intervals and
dominate the masses `E[1_A ‖X v - X u‖²]` on the predictable rectangles `(u, v] × A`. For every
predictable `f ≥ 0`, the outer integral of the sum `∑ s, f (s, ω) ‖X s ω - X' s ω‖²`, which need not
be measurable, is at most `∫ f dν`. -/
theorem outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), f (s, ω) * ‖X s ω - X' s ω‖ₑ ^ 2) ≤
      ∫⁻ q, f q ∂ν := by
  simp_rw [← eDist_eq_eNorm_sub, ← ENNReal.rpow_two (edist _ _)] at hν ⊢
  exact outerLIntegral_tsum_Ioi_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf

/-- **The weighted Bessel inequality**, for nonnegative predictable functions, over `(⊥, t]`. Let
`X` and `ν` be as in `TauCeti.outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le`; in particular `ν` is
finite on bounded time intervals. For every predictable `f ≥ 0`, the outer integral of the sum of
`f (s, ω) ‖X s ω - X' s ω‖²` over the times `s` of `(⊥, t]` is at most the integral of `f` for `ν`
on `(⊥, t] × Ω`. -/
theorem outerLIntegral_tsum_mul_eNorm_sub_sq_le {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable[𝓕.predictable] f) (t : ι) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioc ⊥ t, f (s, ω) * ‖X s ω - X' s ω‖ₑ ^ 2) ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, f q ∂ν := by
  simp_rw [← eDist_eq_eNorm_sub, ← ENNReal.rpow_two (edist _ _)] at hν ⊢
  exact outerLIntegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν hν_fin hf t

/-- **The weighted Bessel inequality for the jumps of a process**, over all times. Let `X` and `ν`
be as in `TauCeti.outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le`; in particular `ν` is finite on
bounded time intervals. For every predictable `V`,
`E[∑ s, ‖V s‖² ‖X s - X' s‖²] ≤ ∫ ‖V‖² dν`. -/
theorem lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le (hV : IsStronglyPredictable 𝓕 V) :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖X s ω - X' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν :=
  (lintegral_le_outerLIntegral P _).trans
    (outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le hX hν hν_fin hX_rc hX'
      (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2))

/-- **The weighted squared jumps of a process are summable**, over all times. Let `X` and `ν` be as
in `TauCeti.outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le`; in particular `ν` is finite on bounded
time intervals. If a predictable process `V` has `∫ ‖V‖² dν < ∞`, then almost surely the sum over
all times of the squared jumps of `X`, weighted by `‖V‖²`, is finite. -/
theorem ae_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_lt_top (hV : IsStronglyPredictable 𝓕 V)
    (hV_fin : ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖X s ω - X' s ω‖ₑ ^ 2 < ∞ :=
  ae_lt_top_of_outerLIntegral_ne_top (ne_top_of_le_ne_top hV_fin
    (outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le hX hν hν_fin hX_rc hX'
      (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2)))

/-- **The weighted Bessel inequality for the jumps of a process**, over `(⊥, t]`. Let `X` and `ν` be
as in `TauCeti.outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le`; in particular `ν` is finite on bounded
time intervals. For every predictable `V`,
`E[∑ s ∈ (⊥, t], ‖V s‖² ‖X s - X' s‖²] ≤ ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ ω, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖X s ω - X' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simp_rw [← eDist_eq_eNorm_sub, ← ENNReal.rpow_two (edist _ _)] at hν ⊢
  exact lintegral_tsum_mul_edist_rpow_le hX hX_rc hX' hν hν_fin
    (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2) t

/-- **The weighted squared jumps of a process are summable.** Let `X` and `ν` be as in
`TauCeti.outerLIntegral_tsum_Ioi_mul_eNorm_sub_sq_le`; in particular `ν` is finite on bounded time
intervals. If the integral for `ν` of `‖V‖²` over `(⊥, t] × Ω` is finite for every `t`, with `V`
predictable, then almost surely, for every `t`, the sum over `(⊥, t]` of the squared jumps of `X`,
weighted by `‖V‖²`, is finite. -/
theorem ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top (hV : IsStronglyPredictable 𝓕 V)
    (hV_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖X s ω - X' s ω‖ₑ ^ 2 < ∞ := by
  simp_rw [← eDist_eq_eNorm_sub, ← ENNReal.rpow_two (edist _ _)] at hν ⊢
  exact ae_forall_tsum_mul_edist_rpow_lt_top hX hX_rc hX' hν hν_fin
    (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2) hV_fin

end Norm

end TauCeti
