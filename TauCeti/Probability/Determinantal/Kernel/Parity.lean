/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Determinantal.Kernel.OrthogonalSum

/-!
# The even and odd parts of a kernel

A kernel `K` on a space with an involution `x ↦ -x` is the sum of its even part
`K₊(x, y) = (K(x, y) + K(x, -y)) / 2` and its odd part `K₋(x, y) = (K(x, y) - K(x, -y)) / 2`. If
`K(-x, -y) = K(x, y)`, then `K₊` is even and `K₋` is odd in each variable, and for a measure that
is invariant under the involution the integral operators of `K₊` and `K₋` are the restrictions of
that of `K` to the even and to the odd functions. Their compositions vanish, so the Fredholm
determinant factors: `det(I - K) = det(I - K₊) det(I - K₋)`.

For the sine kernel on a symmetric interval, `det(I - K)` is the limit of the gap probabilities of
the Gaussian unitary ensemble, rescaled in the bulk. By Gaudin's formula the first factor
`det(I - K₊)` is the limit of the gap probabilities of the Gaussian orthogonal ensembles of even
size, rescaled in the bulk.

## Main definitions

* `TauCeti.evenKernel K`, `TauCeti.oddKernel K`: the even and the odd part of `K`.

## Main results

* `TauCeti.evenKernel_add_oddKernel`: a kernel is the sum of its parts.
* `TauCeti.evenKernel_eq_self_iff`, `TauCeti.oddKernel_eq_zero_iff`: a kernel is its even part, or
  its odd part vanishes, if and only if it is even in the second variable;
  `TauCeti.oddKernel_eq_self_iff`, `TauCeti.evenKernel_eq_zero_iff`: likewise for odd kernels.
* `TauCeti.integral_evenKernel_mul_oddKernel`, `TauCeti.integral_oddKernel_mul_evenKernel`: both
  compositions of the parts vanish, if `K(-x, -y) = K(x, y)`.
* `Measurable.fredholmDet_eq_evenKernel_mul_oddKernel`: the factorization of the Fredholm
  determinant.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 6.
-/

public section

noncomputable section

open MeasureTheory Function

namespace TauCeti

variable {S 𝕜 : Type*}

section Field

variable [Field 𝕜]

/-- The **even part** `(K(x, y) + K(x, -y)) / 2` of a kernel. -/
def evenKernel [Neg S] (K : S → S → 𝕜) (x y : S) : 𝕜 := (K x y + K x (-y)) / 2

/-- The **odd part** `(K(x, y) - K(x, -y)) / 2` of a kernel. -/
def oddKernel [Neg S] (K : S → S → 𝕜) (x y : S) : 𝕜 := (K x y - K x (-y)) / 2

/-- The defining formula of `TauCeti.evenKernel`. -/
theorem evenKernel_apply [Neg S] (K : S → S → 𝕜) (x y : S) :
    evenKernel K x y = (K x y + K x (-y)) / 2 := (rfl)

/-- The defining formula of `TauCeti.oddKernel`. -/
theorem oddKernel_apply [Neg S] (K : S → S → 𝕜) (x y : S) :
    oddKernel K x y = (K x y - K x (-y)) / 2 := (rfl)

/-- A kernel is the sum of its even part and its odd part. -/
@[simp]
theorem evenKernel_add_oddKernel [Neg S] [NeZero (2 : 𝕜)] (K : S → S → 𝕜) :
    evenKernel K + oddKernel K = K := by
  ext x y
  rw [Pi.add_apply, Pi.add_apply, evenKernel_apply, oddKernel_apply, ← add_div,
    add_add_sub_cancel, add_self_div_two]

/-- A kernel is its even part if and only if it is even in the second variable. -/
theorem evenKernel_eq_self_iff [Neg S] [NeZero (2 : 𝕜)] {K : S → S → 𝕜} :
    evenKernel K = K ↔ ∀ x y, K x (-y) = K x y := by
  simp only [funext_iff, evenKernel_apply, div_eq_iff (two_ne_zero (α := 𝕜)), mul_two,
    add_right_inj]

/-- The even part of a kernel vanishes if and only if the kernel is odd in the second variable. -/
theorem evenKernel_eq_zero_iff [Neg S] [NeZero (2 : 𝕜)] {K : S → S → 𝕜} :
    evenKernel K = 0 ↔ ∀ x y, K x (-y) = -K x y := by
  simp only [funext_iff, evenKernel_apply, Pi.zero_apply, div_eq_zero_iff,
    two_ne_zero (α := 𝕜), or_false, add_eq_zero_iff_eq_neg']

/-- A kernel is its odd part if and only if it is odd in the second variable. -/
theorem oddKernel_eq_self_iff [Neg S] [NeZero (2 : 𝕜)] {K : S → S → 𝕜} :
    oddKernel K = K ↔ ∀ x y, K x (-y) = -K x y := by
  simp only [funext_iff, oddKernel_apply, div_eq_iff (two_ne_zero (α := 𝕜)), mul_two,
    sub_eq_add_neg, add_right_inj, neg_eq_iff_eq_neg]

/-- The odd part of a kernel vanishes if and only if the kernel is even in the second variable. -/
theorem oddKernel_eq_zero_iff [Neg S] [NeZero (2 : 𝕜)] {K : S → S → 𝕜} :
    oddKernel K = 0 ↔ ∀ x y, K x (-y) = K x y := by
  simp only [funext_iff, oddKernel_apply, Pi.zero_apply, div_eq_zero_iff,
    two_ne_zero (α := 𝕜), or_false, sub_eq_zero]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- The even part of a measurable kernel is measurable. -/
protected theorem _root_.Measurable.evenKernel [Neg S] [MeasurableSpace S] [MeasurableNeg S]
    [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableDiv 𝕜] {K : S → S → 𝕜}
    (hK : Measurable (uncurry K)) : Measurable (uncurry (evenKernel K)) :=
  (hK.add (hK.comp (measurable_fst.prodMk measurable_snd.neg))).div_const 2

/-- The odd part of a measurable kernel is measurable. -/
protected theorem _root_.Measurable.oddKernel [Neg S] [MeasurableSpace S] [MeasurableNeg S]
    [MeasurableSpace 𝕜] [MeasurableSub₂ 𝕜] [MeasurableDiv 𝕜] {K : S → S → 𝕜}
    (hK : Measurable (uncurry K)) : Measurable (uncurry (oddKernel K)) :=
  (hK.sub (hK.comp (measurable_fst.prodMk measurable_snd.neg))).div_const 2

variable [InvolutiveNeg S] {K : S → S → 𝕜}

/-- The even part of a kernel is even in the second variable. -/
@[simp]
theorem evenKernel_neg_right (K : S → S → 𝕜) (x y : S) :
    evenKernel K x (-y) = evenKernel K x y := by
  rw [evenKernel_apply, evenKernel_apply, neg_neg, add_comm]

/-- The odd part of a kernel is odd in the second variable. -/
@[simp]
theorem oddKernel_neg_right (K : S → S → 𝕜) (x y : S) :
    oddKernel K x (-y) = -oddKernel K x y := by
  rw [oddKernel_apply, oddKernel_apply, neg_neg, ← neg_div, neg_sub]

/-- The even part of the even part of a kernel is the even part. -/
@[simp]
theorem evenKernel_evenKernel (K : S → S → 𝕜) : evenKernel (evenKernel K) = evenKernel K := by
  ext x y
  rcases eq_or_ne (2 : 𝕜) 0 with h | h
  · simp only [evenKernel_apply, h, div_zero]
  · rw [evenKernel_apply, evenKernel_neg_right, ← mul_two, mul_div_cancel_right₀ _ h]

/-- The odd part of the odd part of a kernel is the odd part. -/
@[simp]
theorem oddKernel_oddKernel (K : S → S → 𝕜) : oddKernel (oddKernel K) = oddKernel K := by
  ext x y
  rcases eq_or_ne (2 : 𝕜) 0 with h | h
  · simp only [oddKernel_apply, h, div_zero]
  · rw [oddKernel_apply, oddKernel_neg_right, sub_neg_eq_add, ← mul_two, mul_div_cancel_right₀ _ h]

/-- The even part of the odd part of a kernel vanishes. -/
@[simp]
theorem evenKernel_oddKernel (K : S → S → 𝕜) : evenKernel (oddKernel K) = 0 := by
  ext x y
  rw [evenKernel_apply, oddKernel_neg_right, add_neg_cancel, zero_div, Pi.zero_apply, Pi.zero_apply]

/-- The odd part of the even part of a kernel vanishes. -/
@[simp]
theorem oddKernel_evenKernel (K : S → S → 𝕜) : oddKernel (evenKernel K) = 0 := by
  ext x y
  rw [oddKernel_apply, evenKernel_neg_right, sub_self, zero_div, Pi.zero_apply, Pi.zero_apply]

/-- If `K(-x, ·) = K(x, -·)` at `y` and at `-y`, then the even part of `K` is even in the first
variable at `(x, y)`. Both hypotheses hold if `K(-x, -y) = K(x, y)` for all `x` and `y`. -/
theorem evenKernel_neg_left {x y : S} (h : K (-x) (-y) = K x y) (h' : K (-x) y = K x (-y)) :
    evenKernel K (-x) y = evenKernel K x y := by
  rw [evenKernel_apply, evenKernel_apply, h, h', add_comm]

/-- If `K(-x, ·) = K(x, -·)` at `y` and at `-y`, then the odd part of `K` is odd in the first
variable at `(x, y)`. Both hypotheses hold if `K(-x, -y) = K(x, y)` for all `x` and `y`. -/
theorem oddKernel_neg_left {x y : S} (h : K (-x) (-y) = K x y) (h' : K (-x) y = K x (-y)) :
    oddKernel K (-x) y = -oddKernel K x y := by
  rw [oddKernel_apply, oddKernel_apply, h, h', ← neg_div, neg_sub]

end Field

variable [RCLike 𝕜] {K : S → S → 𝕜}

/-- A bound for a kernel at `(x, y)` and at `(x, -y)` is a bound for its even part. -/
theorem norm_evenKernel_le [Neg S] {c : ℝ} {x y : S} (h : ‖K x y‖ ≤ c) (h' : ‖K x (-y)‖ ≤ c) :
    ‖evenKernel K x y‖ ≤ c := by
  rw [evenKernel_apply, norm_div, RCLike.norm_two, div_le_iff₀ two_pos]
  linarith [norm_add_le (K x y) (K x (-y))]

/-- A bound for a kernel at `(x, y)` and at `(x, -y)` is a bound for its odd part. -/
theorem norm_oddKernel_le [Neg S] {c : ℝ} {x y : S} (h : ‖K x y‖ ≤ c) (h' : ‖K x (-y)‖ ≤ c) :
    ‖oddKernel K x y‖ ≤ c := by
  rw [oddKernel_apply, norm_div, RCLike.norm_two, div_le_iff₀ two_pos]
  linarith [norm_sub_le (K x y) (K x (-y))]

variable [InvolutiveNeg S] [MeasurableSpace S] [MeasurableNeg S] {μ : Measure S} [μ.IsNegInvariant]

omit [RCLike 𝕜] in
/-- If `K(-z, -y) = K(z, y)` for almost every `z`, then `K(-z, y) = K(z, -y)` for almost every `z`,
by the invariance of the measure. -/
private theorem ae_neg_left_eq {y : S} (hK : ∀ᵐ z ∂μ, K (-z) (-y) = K z y) :
    ∀ᵐ z ∂μ, K (-z) y = K z (-y) := by
  filter_upwards [(Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae hK] with z hz
  rw [← hz, neg_neg]

/-- **The even and the odd part of a kernel are orthogonal**, for a measure invariant under
`x ↦ -x` and a kernel with `K(-z, -y) = K(z, y)` for almost every `z`. -/
theorem integral_evenKernel_mul_oddKernel (x : S) {y : S} (hK : ∀ᵐ z ∂μ, K (-z) (-y) = K z y) :
    ∫ z, evenKernel K x z * oddKernel K z y ∂μ = 0 :=
  integral_eq_zero_of_odd <| by
    filter_upwards [hK, ae_neg_left_eq hK] with z h h'
    rw [evenKernel_neg_right, oddKernel_neg_left h h', mul_neg]

/-- **The odd and the even part of a kernel are orthogonal**, for a measure invariant under
`x ↦ -x` and a kernel with `K(-z, -y) = K(z, y)` for almost every `z`. -/
theorem integral_oddKernel_mul_evenKernel (x : S) {y : S} (hK : ∀ᵐ z ∂μ, K (-z) (-y) = K z y) :
    ∫ z, oddKernel K x z * evenKernel K z y ∂μ = 0 :=
  integral_eq_zero_of_odd <| by
    filter_upwards [hK, ae_neg_left_eq hK] with z h h'
    rw [oddKernel_neg_right, evenKernel_neg_left h h', neg_mul]

/-- **The Fredholm determinant factors over the parity.** Let the finite measure `μ` be invariant
under `x ↦ -x` and carried by a set `s` on which the measurable kernel `K` is bounded. If
`K(-x, -y) = K(x, y)` for `x, y ∈ s`, then `det(I - K) = det(I - K₊) det(I - K₋)`. -/
theorem _root_.Measurable.fredholmDet_eq_evenKernel_mul_oddKernel [IsFiniteMeasure μ] {s : Set S}
    {c : ℝ} (hKm : Measurable (uncurry K)) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hKb : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (hK : ∀ x ∈ s, ∀ y ∈ s, K (-x) (-y) = K x y) :
    fredholmDet K μ = fredholmDet (evenKernel K) μ * fredholmDet (oddKernel K) μ := by
  -- The measure is also carried by the symmetric set `s ∩ -s`.
  have hs' : ∀ᵐ x ∂μ, x ∈ {x | x ∈ s ∧ -x ∈ s} :=
    hs.and ((Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae hs)
  rw [← hKm.evenKernel.fredholmDet_add hKm.oddKernel hs'
    (fun x hx y hy ↦ norm_evenKernel_le (hKb x hx.1 y hy.1) (hKb x hx.1 _ hy.2))
    (fun x hx y hy ↦ norm_oddKernel_le (hKb x hx.1 y hy.1) (hKb x hx.1 _ hy.2))
    fun x _ y hy ↦ integral_evenKernel_mul_oddKernel x (hs.mono fun z hz ↦ hK z hz y hy.1),
    evenKernel_add_oddKernel]

end TauCeti
