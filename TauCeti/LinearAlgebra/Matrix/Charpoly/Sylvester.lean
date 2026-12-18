/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Algebra.Sylvester
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Sylvester equations and reordering of linear matrix factors

Let `X` and `Y` be square matrices over a commutative ring `R` whose characteristic polynomials
are coprime. By Sylvester's theorem the operator `Λ ↦ Y * Λ - Λ * X` is invertible, so the
equation `Y * Λ - Λ * X = Z` has a unique solution for every `Z`. Over an algebraically closed
field coprimality means that `X` and `Y` have no common eigenvalue.

This governs the reordering of the monic linear factors `charmatrix X = z I - X` and
`charmatrix Y = z I - Y` of a matrix polynomial. Let `Λ` solve `Y * Λ - Λ * X = 1`. If `Λ` is
invertible, then with `S = X + Λ⁻¹ = Λ⁻¹ Y Λ` and `T = Y - Λ⁻¹ = Λ X Λ⁻¹`,
```
(z I - X) (z I - Y) = (z I - S) (z I - T),
```
where `S` has the characteristic polynomial of `Y` and `T` that of `X`. Such a factorization with
exchanged characteristic polynomials is unique, and it exists exactly when `Λ` is invertible.
Over a field the reordering therefore exists exactly where `det Λ ≠ 0`.

## Main results

* `Matrix.isUnit_mulLeft_sub_mulRight_of_isCoprime`,
  `Matrix.existsUnique_mul_sub_mul_eq_of_isCoprime`: Sylvester's theorem for matrices with
  coprime characteristic polynomials.
* `Matrix.existsUnique_mul_sub_mul_eq_of_isAlgClosed`: the same over an algebraically closed
  field, for matrices without a common eigenvalue.
* `Matrix.charmatrix_mul_charmatrix_eq_add_inv`, `Matrix.charpoly_add_inv`,
  `Matrix.charpoly_sub_inv`: the reordering identity and the exchange of characteristic
  polynomials.
* `Matrix.eq_and_eq_of_mul_charmatrix_eq`: uniqueness of a right linear factor with an arbitrary
  left cofactor when the cofactor determinant is coprime to the other right factor's characteristic
  polynomial.
* `Matrix.eq_and_eq_of_charmatrix_mul_charmatrix_eq`: uniqueness of the reordered factors.
* `Matrix.exists_charmatrix_mul_charmatrix_eq_iff_isUnit`: a reordering with exchanged
  characteristic polynomials exists if and only if the Sylvester solution `Λ` is invertible.
* `Matrix.existsUnique_charmatrix_mul_charmatrix_eq`: when `Λ` is invertible, the reordering is
  unique.

## References

* J. J. Sylvester, *Sur l'équation en matrices `px = xq`*, C. R. Acad. Sci. Paris **99** (1884).
* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

section Sylvester

variable {X Y : Matrix n n R}

/-- **Sylvester's theorem for matrices.** If the characteristic polynomials of `X` and `Y` are
coprime, the Sylvester operator `Λ ↦ Y * Λ - Λ * X` is invertible. -/
theorem isUnit_mulLeft_sub_mulRight_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly) :
    IsUnit (LinearMap.mulLeft R Y - LinearMap.mulRight R X) :=
  LinearMap.isUnit_mulLeft_sub_mulRight (aeval_self_charpoly X)
    (isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm)

/-- If the characteristic polynomials of `X` and `Y` are coprime, `Λ ↦ Y * Λ - Λ * X` is
injective. -/
theorem mul_sub_mul_injective_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly) :
    Function.Injective fun Λ ↦ Y * Λ - Λ * X := fun _ _ hab ↦
  ((Module.End.isUnit_iff _).1 (isUnit_mulLeft_sub_mulRight_of_isCoprime h)).1 <| by
    simpa only [LinearMap.mulLeft_sub_mulRight_apply] using hab

/-- If the characteristic polynomials of `X` and `Y` are coprime, the Sylvester equation
`Y * Λ - Λ * X = Z` has a unique solution `Λ` for every `Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly)
    (Z : Matrix n n R) : ∃! Λ, Y * Λ - Λ * X = Z :=
  TauCeti.existsUnique_mul_sub_mul_eq (aeval_self_charpoly X)
    (isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm) Z

/-- Over an algebraically closed field, if `X` and `Y` have no common eigenvalue, the Sylvester
equation `Y * Λ - Λ * X = Z` has a unique solution `Λ` for every `Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {X Y : Matrix n n K} (h : ∀ a, X.charpoly.IsRoot a → ¬Y.charpoly.IsRoot a)
    (Z : Matrix n n K) : ∃! Λ, Y * Λ - Λ * X = Z := by
  refine existsUnique_mul_sub_mul_eq_of_isCoprime
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun a ↦ ?_) Z
  simpa [or_iff_not_imp_left] using h a

end Sylvester

section Reordering

variable {X Y S T : Matrix n n R}

/-- **Reordering two linear matrix factors.** If `Y * Λ - Λ * X = 1` for an invertible `Λ`, then
`(z I - X) (z I - Y) = (z I - (X + Λ⁻¹)) (z I - (Y - Λ⁻¹))`. -/
theorem charmatrix_mul_charmatrix_eq_add_inv {Λ : (Matrix n n R)ˣ} (h : Y * Λ - Λ * X = 1) :
    charmatrix X * charmatrix Y =
      charmatrix (X + (↑Λ⁻¹ : Matrix n n R)) * charmatrix (Y - (↑Λ⁻¹ : Matrix n n R)) :=
  charmatrix_mul_charmatrix_eq_iff.2 <|
    X_sub_C_mul_X_sub_C_eq_iff.1 (X_sub_C_mul_X_sub_C_eq_add_inv h)

/-- If `Y * Λ - Λ * X = 1` for an invertible `Λ`, the left reordered factor `X + Λ⁻¹` has the
characteristic polynomial of `Y`. -/
theorem charpoly_add_inv {Λ : (Matrix n n R)ˣ} (h : Y * Λ - Λ * X = 1) :
    (X + ↑Λ⁻¹).charpoly = Y.charpoly := by
  rw [← Λ.inv_mul_mul_eq_add_inv h, coe_units_inv, charpoly_units_conj']

/-- If `Y * Λ - Λ * X = 1` for an invertible `Λ`, the right reordered factor `Y - Λ⁻¹` has the
characteristic polynomial of `X`. -/
theorem charpoly_sub_inv {Λ : (Matrix n n R)ˣ} (h : Y * Λ - Λ * X = 1) :
    (Y - ↑Λ⁻¹).charpoly = X.charpoly := by
  rw [← Λ.mul_mul_inv_eq_sub_inv h, coe_units_inv, charpoly_units_conj]

/-- **Right-factor uniqueness.** If `P * (z I - U) = Q * (z I - V)`
and `IsCoprime P.det V.charpoly`,
then `U = V` and `P = Q`. -/
theorem eq_and_eq_of_mul_charmatrix_eq {P Q : Matrix n n R[X]} {U V : Matrix n n R}
    (h : P * U.charmatrix = Q * V.charmatrix) (hc : IsCoprime P.det V.charpoly) :
    U = V ∧ P = Q := by
  have h1 : P.det • (U.charmatrix * V.charmatrix.adjugate) = V.charpoly • (P.adjugate * Q) := by
    calc P.det • (U.charmatrix * V.charmatrix.adjugate)
        = (P.adjugate * P) * (U.charmatrix * V.charmatrix.adjugate) := by
            rw [adjugate_mul, smul_mul_assoc, one_mul]
      _ = P.adjugate * (Q * V.charmatrix) * V.charmatrix.adjugate := by
            rw [← h]; simp [Matrix.mul_assoc]
      _ = V.charpoly • (P.adjugate * Q) := by simp [Matrix.mul_assoc, mul_adjugate, charpoly]
  choose Rmat hR using fun i j ↦ hc.symm.dvd_of_dvd_mul_left ⟨(P.adjugate * Q) i j, by
    simpa [smul_apply] using congrFun (congrFun h1 i) j⟩
  have hRmat : U.charmatrix * V.charmatrix.adjugate = V.charpoly • of Rmat := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, of_apply, smul_eq_mul]
    exact hR i j
  have h2 := congrArg (· * V.charmatrix) hRmat
  rw [Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, mul_smul_one] at h2
  have hUV : U.charmatrix = of Rmat * V.charmatrix := Matrix.ext fun i j ↦
    V.charpoly_monic.isRegular.left (by
      simpa [charpoly, smul_mul_assoc, smul_apply] using congrFun (congrFun h2 i) j)
  have hmp := congrArg matPolyEquiv hUV
  rw [map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix] at hmp
  have hVU : V - U = 0 := by
    simpa [Polynomial.eval_mul_X_sub_C] using congrArg (Polynomial.eval V) hmp
  have hUV' : U = V := (sub_eq_zero.1 hVU).symm
  subst hUV'
  exact ⟨rfl, matPolyEquiv.injective ((monic_X_sub_C U).isRegular.right (by
    simpa [map_mul, matPolyEquiv_charmatrix] using congrArg matPolyEquiv h))⟩

/-- **Uniqueness of reordered factors.** If `(z I - S) (z I - T) = (z I - S') (z I - T')` and the
characteristic polynomials of `T'` and `S` are coprime, then `S = S'` and `T = T'`. -/
theorem eq_and_eq_of_charmatrix_mul_charmatrix_eq {S' T' : Matrix n n R}
    (h : charmatrix S * charmatrix T = charmatrix S' * charmatrix T')
    (hc : IsCoprime T'.charpoly S.charpoly) : S = S' ∧ T = T' := by
  obtain ⟨hT, hS⟩ := eq_and_eq_of_mul_charmatrix_eq h hc.symm
  have heval := congrArg (fun M ↦ M.map (eval 0)) hS
  exact ⟨by simpa using heval, hT⟩

/-- **Existence of a reordering.** Let the characteristic polynomials of `X` and `Y` be coprime
and let `Y * Λ - Λ * X = 1`. Then `(z I - X) (z I - Y) = (z I - S) (z I - T)` for some `S` with
the characteristic polynomial of `Y` and `T` with that of `X` if and only if `Λ` is invertible. -/
theorem exists_charmatrix_mul_charmatrix_eq_iff_isUnit {Λ : Matrix n n R}
    (hc : IsCoprime X.charpoly Y.charpoly) (hΛ : Y * Λ - Λ * X = 1) :
    (∃ S T : Matrix n n R, S.charpoly = Y.charpoly ∧ T.charpoly = X.charpoly ∧
      charmatrix X * charmatrix Y = charmatrix S * charmatrix T) ↔ IsUnit Λ := by
  refine ⟨fun ⟨S, T, hS, hT, hST⟩ ↦ ?_, fun ⟨Λ', hΛ'⟩ ↦ ?_⟩
  · have hinv := mul_sub_eq_one_and_sub_mul_eq_one_of_X_sub_C_mul_X_sub_C_eq hΛ
      (X_sub_C_mul_X_sub_C_eq_iff.2 (charmatrix_mul_charmatrix_eq_iff.1 hST))
      (mul_sub_mul_injective_of_isCoprime (hT ▸ hc)) (mul_sub_mul_injective_of_isCoprime (hS ▸ hc))
    exact ⟨⟨Λ, S - X, hinv.1, hinv.2⟩, rfl⟩
  · subst hΛ'
    exact ⟨_, _, charpoly_add_inv hΛ, charpoly_sub_inv hΛ, charmatrix_mul_charmatrix_eq_add_inv hΛ⟩

/-- **Unique reordering.** Let the characteristic polynomials of `X` and `Y` be coprime, and let
`Y * Λ - Λ * X = 1` with `Λ` invertible. Then there is exactly one pair `(S, T)` with
`(z I - X) (z I - Y) = (z I - S) (z I - T)` such that `S` has the characteristic polynomial of `Y`
and `T` that of `X`. -/
theorem existsUnique_charmatrix_mul_charmatrix_eq {Λ : Matrix n n R}
    (hc : IsCoprime X.charpoly Y.charpoly) (hΛ : Y * Λ - Λ * X = 1) (hu : IsUnit Λ) :
    ∃! ST : Matrix n n R × Matrix n n R, ST.1.charpoly = Y.charpoly ∧ ST.2.charpoly = X.charpoly ∧
      charmatrix X * charmatrix Y = charmatrix ST.1 * charmatrix ST.2 := by
  obtain ⟨S, T, hST⟩ := (exists_charmatrix_mul_charmatrix_eq_iff_isUnit hc hΛ).2 hu
  refine ⟨(S, T), hST, fun ⟨S', T'⟩ ⟨hS', _, h'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_charmatrix_mul_charmatrix_eq (h'.symm.trans hST.2.2)
    (by rw [hST.2.1, hS']; exact hc)
  rfl

end Reordering

end Matrix
