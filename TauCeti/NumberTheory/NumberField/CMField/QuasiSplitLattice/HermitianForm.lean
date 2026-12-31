/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.MatrixPoints
import TauCeti.RingTheory.TensorProduct.Conjugation

/-!
# The hermitian form of the quasi-split unitary similitude group at a complex embedding

Let `F` be a CM field with complex conjugation `x ↦ star x`, and let

`⟨x, y⟩ = xᵀ J (star y) = ∑ᵢ (x_i star y_(2n-1-i) - x_(2n-1-i) star y_i)`,

the sum over `0 ≤ i < n`, be the skew-hermitian form of the quasi-split unitary similitude group on
`V = F^(2n)`. An embedding `φ : F → ℂ`, lying over the embedding `τ` of the maximal totally real
subfield `F⁺` in `ℝ`, identifies `V ⊗_(F⁺,τ) ℝ` with `ℂ^(2n)`, on which `⟨·,·⟩` extends to the
skew-hermitian form with the same formula.

The values `⟨x, x⟩` are purely imaginary, so that `h(x, x) = -i ⟨x, x⟩ = Im ⟨x, x⟩` is a real
quadratic form on `ℂ^(2n)`, the quadratic form of the hermitian form `h(x, y) = -i ⟨x, y⟩`. This
file defines this form and the component at `φ` of a real unitary similitude, and shows that a
similitude with multiplier `c` scales `h` by `c`.

The choice of the square root `i` of `-1` fixes the signs: for `n = 1` the vector `(z, 1)` is
positive exactly when `z` lies in the upper half plane. The conjugate embedding of `F` gives the
opposite sign.

## Main definitions

* `TauCeti.quasiSplitHermitianForm n`: the real quadratic form `h(x, x) = Im (xᵀ J (star x))` on
  `ℂ^(2n)`.
* `TauCeti.quasiSplitUnitarySimilitudeMatricesAt n φ`: the component at `φ` of a real unitary
  similitude, a complex matrix with a real multiplier.

## Main results

* `TauCeti.quasiSplitHermitianForm_apply_eq_sum`: the formula in coordinates.
* `TauCeti.dotProduct_JAntidiag_mulVec_star_self`: `⟨x, x⟩ = i h(x, x)`.
* `TauCeti.quasiSplitHermitianForm_mulVec`: a similitude with multiplier `c` scales `h` by `c`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

open Matrix NumberField
open scoped TensorProduct ComplexConjugate

namespace TauCeti

variable {n : ℕ}

/-! ### The quadratic form on `ℂ^(2n)` -/

variable (n) in
/-- **The quadratic form `h(x, x) = Im (xᵀ J (star x))`** on `ℂ^(2n)` of the hermitian form
`h(x, y) = -i xᵀ J (star y)`, where `J` is the antidiagonal matrix of the skew-hermitian form of the
quasi-split unitary similitude group. -/
def quasiSplitHermitianForm : QuadraticForm ℝ (Fin (n + n) → ℂ) :=
  LinearMap.BilinMap.toQuadraticMap <| LinearMap.mk₂ ℝ
    (fun x y ↦ (x ⬝ᵥ JAntidiag n ℂ *ᵥ star y).im)
    (fun x x' y ↦ by rw [add_dotProduct, Complex.add_im])
    (fun c x y ↦ by rw [smul_dotProduct, Complex.smul_im])
    (fun x y y' ↦ by rw [star_add, mulVec_add, dotProduct_add, Complex.add_im])
    (fun c x y ↦ by rw [star_smul, star_trivial, mulVec_smul, dotProduct_smul, Complex.smul_im])

theorem quasiSplitHermitianForm_apply (x : Fin (n + n) → ℂ) :
    quasiSplitHermitianForm n x = (x ⬝ᵥ JAntidiag n ℂ *ᵥ star x).im :=
  (rfl)

/-- **The form in coordinates**: `h(x, x) = 2 ∑ᵢ Im (x_i star x_(2n-1-i))`, the sum over
`0 ≤ i < n`. -/
theorem quasiSplitHermitianForm_apply_eq_sum (x : Fin (n + n) → ℂ) :
    quasiSplitHermitianForm n x =
      2 * ∑ i : Fin n, (x (i.castAdd n) * conj (x (i.rev.addNat n))).im := by
  rw [quasiSplitHermitianForm_apply, ← toBilin'_apply', toBilin'_JAntidiag_apply, Complex.im_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp
  ring

/-- **The skew-hermitian form takes purely imaginary values** `⟨x, x⟩ = i h(x, x)`. -/
theorem dotProduct_JAntidiag_mulVec_star_self (x : Fin (n + n) → ℂ) :
    x ⬝ᵥ JAntidiag n ℂ *ᵥ star x = quasiSplitHermitianForm n x * Complex.I := by
  refine Complex.ext ?_ (by simp [quasiSplitHermitianForm_apply])
  rw [← toBilin'_apply', toBilin'_JAntidiag_apply, Complex.re_sum]
  simp [mul_comm]

/-- The form with the conjugation on the first variable, as for `Matrix.similitudeGroupOf`. -/
private theorem star_dotProduct_JAntidiag_mulVec (x : Fin (n + n) → ℂ) :
    star x ⬝ᵥ JAntidiag n ℂ *ᵥ x = -(quasiSplitHermitianForm n x * Complex.I) := by
  rw [← dotProduct_JAntidiag_mulVec_star_self, dotProduct_comm, ← dotProduct_transpose_mulVec,
    JAntidiag_transpose, neg_mulVec, dotProduct_neg, neg_neg, dotProduct_comm]

/-- **A similitude with multiplier `c` scales the form by `c`.** -/
@[simp]
theorem quasiSplitHermitianForm_mulVec
    (p : similitudeGroupOf ℝ (starRingEnd ℂ) (JAntidiag n ℂ)) (x : Fin (n + n) → ℂ) :
    quasiSplitHermitianForm n ((p : GL (Fin (n + n)) ℂ × ℝˣ).1.val *ᵥ x) =
      (p : GL (Fin (n + n)) ℂ × ℝˣ).2 * quasiSplitHermitianForm n x := by
  have h := mem_similitudeGroupOf_iff_forall.mp p.property x x
  have hstar (y : Fin (n + n) → ℂ) : starRingEnd ℂ ∘ y = star y := rfl
  rw [hstar, hstar, star_dotProduct_JAntidiag_mulVec, star_dotProduct_JAntidiag_mulVec] at h
  simpa using congrArg Complex.im h

/-! ### Real points at an embedding -/

section Embedding

variable {F : Type*} [Field F] [NumberField F] [IsCMField F]

/-- Evaluation at an embedding `φ` of a CM field turns the conjugation of `ℝ ⊗[ℚ] F` into complex
conjugation. -/
theorem liftEquiv_complexConjBaseChangeLeft (φ : F →+* ℂ) (x : ℝ ⊗[ℚ] F) :
    AlgHom.liftEquiv ℚ ℝ F ℂ φ.toRatAlgHom (complexConjBaseChangeLeft F ℝ x) =
      conj (AlgHom.liftEquiv ℚ ℝ F ℂ φ.toRatAlgHom x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

variable (n) in
/-- **The component at an embedding `φ` of a real unitary similitude** `(g, c)`: the pair of the
complex matrix `φ(g)`, for the evaluation `r ⊗ a ↦ r φ(a)`, and the real multiplier `c`. It is a
similitude of the skew-hermitian form `xᵀ J (star y)` on `ℂ^(2n)`. -/
def quasiSplitUnitarySimilitudeMatricesAt (φ : F →+* ℂ) :
    quasiSplitUnitarySimilitudeMatrices F n ℝ →*
      similitudeGroupOf ℝ (starRingEnd ℂ) (JAntidiag n ℂ) :=
  similitudeGroupOf.map (AlgHom.liftEquiv ℚ ℝ F ℂ φ.toRatAlgHom : ℝ ⊗[ℚ] F →+* ℂ) (RingHom.id ℝ)
    (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (liftEquiv_complexConjBaseChangeLeft φ) (JAntidiag_map _)

@[simp]
theorem coe_quasiSplitUnitarySimilitudeMatricesAt (φ : F →+* ℂ)
    (p : quasiSplitUnitarySimilitudeMatrices F n ℝ) :
    (quasiSplitUnitarySimilitudeMatricesAt n φ p : GL (Fin (n + n)) ℂ × ℝˣ) =
      (GeneralLinearGroup.map (AlgHom.liftEquiv ℚ ℝ F ℂ φ.toRatAlgHom : ℝ ⊗[ℚ] F →+* ℂ)
          (p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).1,
        (p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2) :=
  (similitudeGroupOf.coe_map p).trans <| Prod.ext rfl <| by simp

end Embedding

end TauCeti
