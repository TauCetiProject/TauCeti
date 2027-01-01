/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.EvenFunction
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Determinantal.Kernel.OrthogonalSum

/-!
# The even and odd parts of a kernel

A kernel `K` on a space with an involution `x ↦ -x` is the sum of its even part
`K₊(x, y) = (K(x, y) + K(x, -y)) / 2` and its odd part `K₋(x, y) = (K(x, y) - K(x, -y)) / 2`, the
parts `TauCeti.evenPart` and `TauCeti.oddPart` of the functions `K(x, ·)`. If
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

section CommRing

variable [CommRing 𝕜] [Invertible (2 : 𝕜)]

/-- The **even part** `(K(x, y) + K(x, -y)) / 2` of a kernel: in the second variable, the even part
`TauCeti.evenPart` of the function `K(x, ·)`. -/
def evenKernel [Neg S] (K : S → S → 𝕜) (x : S) : S → 𝕜 := evenPart 𝕜 S 𝕜 (K x)

/-- The **odd part** `(K(x, y) - K(x, -y)) / 2` of a kernel: in the second variable, the odd part
`TauCeti.oddPart` of the function `K(x, ·)`. -/
def oddKernel [Neg S] (K : S → S → 𝕜) (x : S) : S → 𝕜 := oddPart 𝕜 S 𝕜 (K x)

/-- The defining formula of `TauCeti.evenKernel`. -/
theorem evenKernel_def [Neg S] (K : S → S → 𝕜) (x : S) :
    evenKernel K x = evenPart 𝕜 S 𝕜 (K x) := (rfl)

/-- The defining formula of `TauCeti.oddKernel`. -/
theorem oddKernel_def [Neg S] (K : S → S → 𝕜) (x : S) :
    oddKernel K x = oddPart 𝕜 S 𝕜 (K x) := (rfl)

/-- Over a field, the even part of a kernel is `(K(x, y) + K(x, -y)) / 2`. -/
theorem evenKernel_apply {𝕜 : Type*} [Field 𝕜] [Invertible (2 : 𝕜)] [Neg S] (K : S → S → 𝕜)
    (x y : S) : evenKernel K x y = (K x y + K x (-y)) / 2 := by
  rw [evenKernel_def, evenPart_apply, smul_eq_mul, invOf_eq_inv, div_eq_inv_mul]

/-- Over a field, the odd part of a kernel is `(K(x, y) - K(x, -y)) / 2`. -/
theorem oddKernel_apply {𝕜 : Type*} [Field 𝕜] [Invertible (2 : 𝕜)] [Neg S] (K : S → S → 𝕜)
    (x y : S) : oddKernel K x y = (K x y - K x (-y)) / 2 := by
  rw [oddKernel_def, oddPart_apply, smul_eq_mul, invOf_eq_inv, div_eq_inv_mul]

/-- A kernel is the sum of its even part and its odd part. -/
@[simp]
theorem evenKernel_add_oddKernel [Neg S] (K : S → S → 𝕜) : evenKernel K + oddKernel K = K := by
  ext1 x
  rw [Pi.add_apply, evenKernel_def, oddKernel_def, evenPart_add_oddPart]

/-- A kernel is its even part if and only if it is even in the second variable. -/
theorem evenKernel_eq_self_iff [Neg S] {K : S → S → 𝕜} :
    evenKernel K = K ↔ ∀ x y, K x (-y) = K x y := by
  rw [funext_iff]
  simp only [evenKernel_def, evenPart_eq_self_iff, Function.Even]

/-- The even part of a kernel vanishes if and only if the kernel is odd in the second variable. -/
theorem evenKernel_eq_zero_iff [Neg S] {K : S → S → 𝕜} :
    evenKernel K = 0 ↔ ∀ x y, K x (-y) = -K x y := by
  rw [funext_iff]
  simp only [evenKernel_def, Pi.zero_apply, evenPart_eq_zero_iff, Function.Odd]

/-- A kernel is its odd part if and only if it is odd in the second variable. -/
theorem oddKernel_eq_self_iff [Neg S] {K : S → S → 𝕜} :
    oddKernel K = K ↔ ∀ x y, K x (-y) = -K x y := by
  rw [funext_iff]
  simp only [oddKernel_def, oddPart_eq_self_iff, Function.Odd]

/-- The odd part of a kernel vanishes if and only if the kernel is even in the second variable. -/
theorem oddKernel_eq_zero_iff [Neg S] {K : S → S → 𝕜} :
    oddKernel K = 0 ↔ ∀ x y, K x (-y) = K x y := by
  rw [funext_iff]
  simp only [oddKernel_def, Pi.zero_apply, oddPart_eq_zero_iff, Function.Even]

/-- The even part of a measurable kernel is measurable. -/
protected theorem _root_.Measurable.evenKernel [Neg S] [MeasurableSpace S] [MeasurableNeg S]
    [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul 𝕜] {K : S → S → 𝕜}
    (hK : Measurable (uncurry K)) : Measurable (uncurry (evenKernel K)) := by
  simp only [uncurry_def, evenKernel_def, evenPart_apply, smul_eq_mul]
  exact (hK.add (hK.comp (measurable_fst.prodMk measurable_snd.neg))).const_mul _

/-- The odd part of a measurable kernel is measurable. -/
protected theorem _root_.Measurable.oddKernel [Neg S] [MeasurableSpace S] [MeasurableNeg S]
    [MeasurableSpace 𝕜] [MeasurableSub₂ 𝕜] [MeasurableMul 𝕜] {K : S → S → 𝕜}
    (hK : Measurable (uncurry K)) : Measurable (uncurry (oddKernel K)) := by
  simp only [uncurry_def, oddKernel_def, oddPart_apply, smul_eq_mul]
  exact (hK.sub (hK.comp (measurable_fst.prodMk measurable_snd.neg))).const_mul _

/-- If `K(-x, ·) = K(x, -·)` at `y` and at `-y`, then the even part of `K` is even in the first
variable at `(x, y)`. Both hypotheses hold if `K(-x, -y) = K(x, y)` for all `x` and `y`. -/
theorem evenKernel_neg_left [Neg S] {K : S → S → 𝕜} {x y : S} (h : K (-x) (-y) = K x y)
    (h' : K (-x) y = K x (-y)) :
    evenKernel K (-x) y = evenKernel K x y := by
  rw [evenKernel_def, evenKernel_def, evenPart_apply, evenPart_apply, h, h', add_comm]

/-- If `K(-x, ·) = K(x, -·)` at `y` and at `-y`, then the odd part of `K` is odd in the first
variable at `(x, y)`. Both hypotheses hold if `K(-x, -y) = K(x, y)` for all `x` and `y`. -/
theorem oddKernel_neg_left [Neg S] {K : S → S → 𝕜} {x y : S} (h : K (-x) (-y) = K x y)
    (h' : K (-x) y = K x (-y)) :
    oddKernel K (-x) y = -oddKernel K x y := by
  rw [oddKernel_def, oddKernel_def, oddPart_apply, oddPart_apply, h, h', ← smul_neg, neg_sub]

variable [InvolutiveNeg S]

/-- The even part of a kernel is even in the second variable. -/
@[simp]
theorem evenKernel_neg_right (K : S → S → 𝕜) (x y : S) :
    evenKernel K x (-y) = evenKernel K x y := by
  rw [evenKernel_def, even_evenPart]

/-- The odd part of a kernel is odd in the second variable. -/
@[simp]
theorem oddKernel_neg_right (K : S → S → 𝕜) (x y : S) :
    oddKernel K x (-y) = -oddKernel K x y := by
  rw [oddKernel_def, odd_oddPart]

/-- The even part of the even part of a kernel is the even part. -/
@[simp]
theorem evenKernel_evenKernel (K : S → S → 𝕜) : evenKernel (evenKernel K) = evenKernel K := by
  ext1 x
  rw [evenKernel_def, evenKernel_def, evenPart_evenPart]

/-- The odd part of the odd part of a kernel is the odd part. -/
@[simp]
theorem oddKernel_oddKernel (K : S → S → 𝕜) : oddKernel (oddKernel K) = oddKernel K := by
  ext1 x
  rw [oddKernel_def, oddKernel_def, oddPart_oddPart]

/-- The even part of the odd part of a kernel vanishes. -/
@[simp]
theorem evenKernel_oddKernel (K : S → S → 𝕜) : evenKernel (oddKernel K) = 0 := by
  ext1 x
  rw [evenKernel_def, oddKernel_def, evenPart_oddPart, Pi.zero_apply]

/-- The odd part of the even part of a kernel vanishes. -/
@[simp]
theorem oddKernel_evenKernel (K : S → S → 𝕜) : oddKernel (evenKernel K) = 0 := by
  ext1 x
  rw [oddKernel_def, evenKernel_def, oddPart_evenPart, Pi.zero_apply]

end CommRing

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
