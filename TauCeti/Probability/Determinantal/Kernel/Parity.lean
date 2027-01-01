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

For the sine kernel on a symmetric interval this is the factorization of the gap probability of the
Gaussian unitary ensemble. By Gaudin's formula its first factor is the gap probability of the
Gaussian orthogonal ensemble.

## Main definitions

* `TauCeti.evenKernel K`, `TauCeti.oddKernel K`: the even and the odd part of `K`.

## Main results

* `TauCeti.evenKernel_add_oddKernel`: a kernel is the sum of its parts.
* `TauCeti.integral_evenKernel_mul_oddKernel`: the parts are orthogonal.
* `TauCeti.fredholmDet_eq_evenKernel_mul_oddKernel`: the factorization of the Fredholm determinant.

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

/-- If `K(-x, -y) = K(x, y)`, then the even part of `K` is even in the first variable. -/
theorem evenKernel_neg_left (hK : ∀ x y, K (-x) (-y) = K x y) (x y : S) :
    evenKernel K (-x) y = evenKernel K x y := by
  have h := hK x (-y)
  rw [neg_neg] at h
  rw [evenKernel_apply, evenKernel_apply, hK, h, add_comm]

/-- If `K(-x, -y) = K(x, y)`, then the odd part of `K` is odd in the first variable. -/
theorem oddKernel_neg_left (hK : ∀ x y, K (-x) (-y) = K x y) (x y : S) :
    oddKernel K (-x) y = -oddKernel K x y := by
  have h := hK x (-y)
  rw [neg_neg] at h
  rw [oddKernel_apply, oddKernel_apply, hK, h, ← neg_div, neg_sub]

end Field

variable [RCLike 𝕜] {K : S → S → 𝕜}

/-- The even part of a measurable kernel is measurable. -/
theorem measurable_evenKernel [Neg S] [MeasurableSpace S] [MeasurableNeg S]
    (hK : Measurable (uncurry K)) : Measurable (uncurry (evenKernel K)) :=
  (hK.add (hK.comp (measurable_fst.prodMk measurable_snd.neg))).div_const 2

/-- The odd part of a measurable kernel is measurable. -/
theorem measurable_oddKernel [Neg S] [MeasurableSpace S] [MeasurableNeg S]
    (hK : Measurable (uncurry K)) : Measurable (uncurry (oddKernel K)) :=
  (hK.sub (hK.comp (measurable_fst.prodMk measurable_snd.neg))).div_const 2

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

/-- **The even and the odd part of a kernel are orthogonal**, for a measure invariant under
`x ↦ -x`. -/
theorem integral_evenKernel_mul_oddKernel (hK : ∀ x y, K (-x) (-y) = K x y) (x y : S) :
    ∫ z, evenKernel K x z * oddKernel K z y ∂μ = 0 :=
  integral_eq_zero_of_odd (.of_forall fun z ↦ by
    rw [evenKernel_neg_right, oddKernel_neg_left hK, mul_neg])

/-- **The Fredholm determinant factors over the parity.** Let the finite measure `μ` be invariant
under `x ↦ -x` and carried by a set `s` on which the measurable kernel `K` is bounded. If
`K(-x, -y) = K(x, y)`, then `det(I - K) = det(I - K₊) det(I - K₋)`. -/
theorem fredholmDet_eq_evenKernel_mul_oddKernel [IsFiniteMeasure μ] {s : Set S} {c : ℝ}
    (hKm : Measurable (uncurry K)) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hKb : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (hK : ∀ x y, K (-x) (-y) = K x y) :
    fredholmDet K μ = fredholmDet (evenKernel K) μ * fredholmDet (oddKernel K) μ := by
  -- The measure is also carried by the symmetric set `s ∩ -s`.
  have hs' : ∀ᵐ x ∂μ, x ∈ {x | x ∈ s ∧ -x ∈ s} :=
    hs.and ((Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae hs)
  rw [← fredholmDet_add (measurable_evenKernel hKm) (measurable_oddKernel hKm) hs'
    (fun x hx y hy ↦ norm_evenKernel_le (hKb x hx.1 y hy.1) (hKb x hx.1 _ hy.2))
    (fun x hx y hy ↦ norm_oddKernel_le (hKb x hx.1 y hy.1) (hKb x hx.1 _ hy.2))
    fun x _ y _ ↦ integral_evenKernel_mul_oddKernel hK x y, evenKernel_add_oddKernel]

end TauCeti
