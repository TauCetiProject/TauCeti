/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian.ImageBound

/-!
# Null images of sets under differentiable maps

Let `f : E → E` be a map of a finite-dimensional real normed space with derivative `f' x` within
an arbitrary set `s` at every point `x ∈ s`, and let `μ` be an additive Haar measure. By
`MeasureTheory.addHaar_image_eq_zero_of_ae_det_eq_zero`, `f(s)` is null when
`det f' = 0` almost everywhere on `s`. This file proves the converse: if `f(s)` is null, then
`det f' = 0` almost everywhere on `s`, for the outer measure and without any measurability
assumption on `s`. On the real line, where `det f' x = f' x`, this is the forward direction of
Benedetto–Czaja, Theorem 4.6.4.

## Main results

* `MeasureTheory.ae_det_eq_zero_of_addHaar_image_eq_zero`: if `f(s)` is null, then `det f' = 0`
  almost everywhere on `s`;
* `MeasureTheory.addHaar_image_eq_zero_iff_ae_det_eq_zero`: `f(s)` is null if and only if
  `det f' = 0` almost everywhere on `s`;
* `TauCeti.ae_deriv_eq_zero_of_volume_image_eq_zero`: for `f : ℝ → ℝ`, if `f(A)` is null, then
  `f' = 0` almost everywhere on `A`;
* `TauCeti.volume_image_eq_zero_iff_of_hasDerivWithinAt`: `f(A)` is null if and only if
  `{x ∈ A | f' x ≠ 0}` is null.

## Implementation notes

The points of `s` with `det f' x ≠ 0` are covered by countably many pieces on which `f` is close
to an invertible linear map `f' y` (`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`).
On such a piece `f` expands measure by a positive factor
(`MeasureTheory.mul_le_addHaar_image_of_lt_det`), so each piece, whose image lies in the null set
`f(s)`, is null.

## References

* J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Birkhäuser, 2009,
  Theorem 4.6.4, p. 198.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {s : Set E} {f' : E → E →L[ℝ] E}

/-- **Null images, forward direction**: if `f` has derivative `f' x` within `s` at every point of
an arbitrary set `s`, and `f '' s` is null, then `det f' x = 0` for almost every `x ∈ s`. -/
theorem ae_det_eq_zero_of_addHaar_image_eq_zero
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (h : μ (f '' s) = 0) :
    ∀ᵐ x ∂μ, x ∈ s → (f' x).det = 0 := by
  set s' := {x | x ∈ s ∧ (f' x).det ≠ 0}
  suffices hs' : μ s' = 0 by
    rw [ae_iff]
    simpa only [not_imp] using hs'
  rcases s'.eq_empty_or_nonempty with hs | hs
  · rw [hs, measure_empty]
  -- Near an invertible `A`, `f` expands measure by the factor `m A = |det A| / 2`.
  let m (A : E →L[ℝ] E) : ℝ≥0 := Real.toNNReal |A.det| / 2
  have hδ (A : E →L[ℝ] E) : ∃ δ : ℝ≥0, 0 < δ ∧ (A.det ≠ 0 → ∀ t : Set E,
      ApproximatesLinearOn f A t δ → (m A : ℝ≥0∞) * μ t ≤ μ (f '' t)) := by
    by_cases hA : A.det = 0
    · exact ⟨1, one_pos, fun h ↦ (h hA).elim⟩
    have hm : (m A : ℝ≥0∞) < ENNReal.ofReal |A.det| :=
      ENNReal.coe_lt_coe.2 (NNReal.half_lt_self (Real.toNNReal_pos.2 (abs_pos.2 hA)).ne')
    obtain ⟨δ, hδ, hδ0⟩ := ((mul_le_addHaar_image_of_lt_det μ A hm).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, fun _ t ht ↦ hδ t f ht⟩
  choose δ hδpos hδ using hδ
  obtain ⟨t, A, -, -, hst, hA, hAy⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    f s' f' (fun x hx ↦ (hf' x hx.1).mono (sep_subset _ _)) δ fun B ↦ (hδpos B).ne'
  have hn (n : ℕ) : μ (s' ∩ t n) = 0 := by
    obtain ⟨y, hy, hAn⟩ := hAy hs n
    have hdet : (A n).det ≠ 0 := hAn ▸ hy.2
    have hle := hδ (A n) hdet (s' ∩ t n) (hA n)
    rw [measure_mono_null (image_mono (inter_subset_left.trans (sep_subset _ _))) h] at hle
    exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hle)).resolve_left
      (ENNReal.coe_ne_zero.2 (div_pos (Real.toNNReal_pos.2 (abs_pos.2 hdet)) two_pos).ne')
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hn)
  obtain ⟨n, hxn⟩ := mem_iUnion.1 (hst hx)
  exact mem_iUnion.2 ⟨n, hx, hxn⟩

/-- **Null images**: if `f` has derivative `f' x` within `s` at every point of an arbitrary set
`s`, then `f '' s` is null if and only if `det f' x = 0` for almost every `x ∈ s`. -/
theorem addHaar_image_eq_zero_iff_ae_det_eq_zero
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    μ (f '' s) = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → (f' x).det = 0 :=
  ⟨ae_det_eq_zero_of_addHaar_image_eq_zero μ hf', addHaar_image_eq_zero_of_ae_det_eq_zero μ hf'⟩

end MeasureTheory

namespace TauCeti

variable {f f' : ℝ → ℝ} {A : Set ℝ}

/-- **Null images, forward direction** (Benedetto–Czaja, Theorem 4.6.4, p. 198): if `f` has a
derivative `f' x` within `A` at every point of an arbitrary set `A` and `f(A)` is Lebesgue null,
then `f' = 0` almost everywhere on `A`. -/
theorem ae_deriv_eq_zero_of_volume_image_eq_zero
    (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x) (h : volume (f '' A) = 0) :
    ∀ᵐ x, x ∈ A → f' x = 0 := by
  simpa only [ContinuousLinearMap.det_toSpanSingleton] using
    ae_det_eq_zero_of_addHaar_image_eq_zero volume (fun x hx ↦ (hf x hx).hasFDerivWithinAt) h

/-- **Null images** (Benedetto–Czaja, Theorem 4.6.4, p. 198): if `f` has a derivative `f' x`
within `A` at every point of an arbitrary set `A`, then `f(A)` is Lebesgue null if and only if
`f' = 0` almost everywhere on `A`, that is, `{x ∈ A | f' x ≠ 0}` is null. -/
theorem volume_image_eq_zero_iff_of_hasDerivWithinAt
    (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x) :
    volume (f '' A) = 0 ↔ volume {x ∈ A | f' x ≠ 0} = 0 := by
  have hset : {x ∈ A | f' x ≠ 0} = {x | ¬(x ∈ A → f' x = 0)} := by
    ext x
    simp only [mem_ofPred_eq, not_imp, ne_eq]
  rw [hset, ← ae_iff]
  exact ⟨ae_deriv_eq_zero_of_volume_image_eq_zero hf, volume_image_eq_zero_of_ae_deriv_eq_zero hf⟩

end TauCeti
