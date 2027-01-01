/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Antidiagonal
import TauCeti.Algebra.Star.Pi

/-!
# The real quadratic form of the split skew-hermitian form on `ℂ^(2n)`

Let `J = TauCeti.JAntidiag n ℂ` be the antidiagonal matrix of the skew-hermitian form

`⟨x, y⟩ = xᵀ J (star y) = ∑ᵢ (x_i star y_(2n-1-i) - x_(2n-1-i) star y_i)`,

the sum over `0 ≤ i < n`, on `ℂ^(2n)`. The values `⟨x, x⟩` are purely imaginary, so that
`h(x, x) = -i ⟨x, x⟩ = Im ⟨x, x⟩` is a real quadratic form on `ℂ^(2n)`, the quadratic form of the
hermitian form `h(x, y) = -i ⟨x, y⟩`. This file defines this quadratic form, and shows that a
unitary similitude of `J` with real multiplier `c` scales it by `c`.

The choice of the square root `i` of `-1` fixes the signs: for `n = 1` the vector `(z, 1)` is
positive exactly when `z` lies in the upper half plane.

## Main definitions

* `TauCeti.quasiSplitQuadraticForm n`: the real quadratic form `h(x, x) = Im (xᵀ J (star x))` on
  `ℂ^(2n)`.

## Main results

* `TauCeti.quasiSplitQuadraticForm_apply_eq_sum`: the formula in coordinates.
* `TauCeti.quasiSplitQuadraticForm_smul`: `h(a x, a x) = |a|² h(x, x)` for a complex scalar `a`.
* `TauCeti.dotProduct_JAntidiag_mulVec_star_self`: `⟨x, x⟩ = i h(x, x)`.
* `TauCeti.quasiSplitQuadraticForm_mulVec`: a similitude with multiplier `c` scales `h` by `c`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace TauCeti

variable {n : ℕ}

variable (n) in
/-- **The quadratic form `h(x, x) = Im (xᵀ J (star x))`** on `ℂ^(2n)` of the hermitian form
`h(x, y) = -i xᵀ J (star y)`, where `J` is the antidiagonal matrix of the skew-hermitian form of the
quasi-split unitary similitude group. -/
def quasiSplitQuadraticForm : QuadraticForm ℝ (Fin (n + n) → ℂ) :=
  LinearMap.BilinMap.toQuadraticMap <| LinearMap.mk₂ ℝ
    (fun x y ↦ (x ⬝ᵥ JAntidiag n ℂ *ᵥ star y).im)
    (fun x x' y ↦ by rw [add_dotProduct, Complex.add_im])
    (fun c x y ↦ by rw [smul_dotProduct, Complex.smul_im])
    (fun x y y' ↦ by rw [star_add, mulVec_add, dotProduct_add, Complex.add_im])
    (fun c x y ↦ by rw [star_smul, star_trivial, mulVec_smul, dotProduct_smul, Complex.smul_im])

theorem quasiSplitQuadraticForm_apply (x : Fin (n + n) → ℂ) :
    quasiSplitQuadraticForm n x = (x ⬝ᵥ JAntidiag n ℂ *ᵥ star x).im :=
  (rfl)

/-- **The form in coordinates**: `h(x, x) = 2 ∑ᵢ Im (x_i star x_(2n-1-i))`, the sum over
`0 ≤ i < n`. -/
theorem quasiSplitQuadraticForm_apply_eq_sum (x : Fin (n + n) → ℂ) :
    quasiSplitQuadraticForm n x =
      2 * ∑ i : Fin n, (x (i.castAdd n) * conj (x (i.rev.addNat n))).im := by
  rw [quasiSplitQuadraticForm_apply, ← toBilin'_apply', toBilin'_JAntidiag_apply, Complex.im_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp
  ring

/-- **A complex scalar `a` scales the form by `|a|²`.** -/
@[simp]
theorem quasiSplitQuadraticForm_smul (a : ℂ) (x : Fin (n + n) → ℂ) :
    quasiSplitQuadraticForm n (a • x) = Complex.normSq a * quasiSplitQuadraticForm n x := by
  rw [quasiSplitQuadraticForm_apply, quasiSplitQuadraticForm_apply, star_smul, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_smul, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    smul_eq_mul, Complex.im_ofReal_mul]

/-- **The skew-hermitian form takes purely imaginary values** `⟨x, x⟩ = i h(x, x)`. -/
theorem dotProduct_JAntidiag_mulVec_star_self (x : Fin (n + n) → ℂ) :
    x ⬝ᵥ JAntidiag n ℂ *ᵥ star x = quasiSplitQuadraticForm n x * Complex.I := by
  refine Complex.ext ?_ (by simp [quasiSplitQuadraticForm_apply])
  rw [← toBilin'_apply', toBilin'_JAntidiag_apply, Complex.re_sum]
  simp [mul_comm]

/-- The form with the conjugation on the first variable, as for `Matrix.similitudeGroupOf`. -/
private theorem star_dotProduct_JAntidiag_mulVec (x : Fin (n + n) → ℂ) :
    star x ⬝ᵥ JAntidiag n ℂ *ᵥ x = -(quasiSplitQuadraticForm n x * Complex.I) := by
  rw [← dotProduct_JAntidiag_mulVec_star_self, ← dotProduct_transpose_mulVec _ x (star x),
    JAntidiag_transpose, neg_mulVec, dotProduct_neg]

/-- **A similitude with multiplier `c` scales the form by `c`.** -/
@[simp]
theorem quasiSplitQuadraticForm_mulVec
    (p : similitudeGroupOf ℝ (starRingEnd ℂ) (JAntidiag n ℂ)) (x : Fin (n + n) → ℂ) :
    quasiSplitQuadraticForm n ((p : GL (Fin (n + n)) ℂ × ℝˣ).1.val *ᵥ x) =
      (p : GL (Fin (n + n)) ℂ × ℝˣ).2 * quasiSplitQuadraticForm n x := by
  have h := mem_similitudeGroupOf_iff_forall.mp p.property x x
  rw [starRingEnd_comp_eq_star, starRingEnd_comp_eq_star, star_dotProduct_JAntidiag_mulVec,
    star_dotProduct_JAntidiag_mulVec] at h
  simpa using congrArg Complex.im h

end TauCeti
