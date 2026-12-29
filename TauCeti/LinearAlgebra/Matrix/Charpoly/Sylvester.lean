/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Algebra.Sylvester
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.LinearAlgebra.Matrix.Bilinear
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Sylvester equations and reordering of linear matrix factors

Let `X` and `Y` be square matrices over a commutative ring `R`, of possibly different sizes,
whose characteristic polynomials are coprime. By Sylvester's theorem the operator
`Λ ↦ Y * Λ - Λ * X` on rectangular matrices is bijective, so the equation `Y * Λ - Λ * X = Z` has a
unique solution for every `Z`. Over an algebraically closed field coprimality means that `X` and
`Y` have no common eigenvalue.

The same holds blockwise. Let `D` be block diagonal for a partition `p` of the indices, with
pairwise coprime characteristic polynomials of its diagonal blocks. Then the commutator
`M ↦ D * M - M * D` maps the block-off-diagonal matrices bijectively onto themselves: on the block
of the labels `a ≠ b` it is the Sylvester operator of the diagonal blocks `a` and `b`. This is the
step that splits a block-diagonal leading term off a formal linear differential system.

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
  `Matrix.sylvesterMap_bijective_of_isCoprime`,
  `Matrix.existsUnique_mul_sub_mul_eq_of_isCoprime`: Sylvester's theorem for matrices with
  coprime characteristic polynomials.
* `Matrix.existsUnique_mul_sub_mul_eq_of_isCoprime_toBlock`: the blockwise Sylvester theorem for a
  block-diagonal matrix whose diagonal blocks have pairwise coprime characteristic polynomials.
* `Matrix.existsUnique_mul_sub_mul_sub_eq_of_isCoprime_toBlock`: the same with a block-diagonal
  correction, splitting every matrix uniquely as `D * M - M * D - N`.
* `Matrix.existsUnique_mul_sub_mul_eq_of_isAlgClosed`: the same over an algebraically closed
  field, for matrices without a common eigenvalue.
* `Matrix.charmatrix_mul_charmatrix_eq_add_inv`, `Matrix.charpoly_add_inv`,
  `Matrix.charpoly_sub_inv`: the reordering identity and the exchange of characteristic
  polynomials.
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

variable {m : Type*} [Fintype m] [DecidableEq m] {X : Matrix n n R} {Y : Matrix m m R}

/-- **Sylvester's theorem for matrices.** If the characteristic polynomials of `X` and `Y` are
coprime, the Sylvester operator `Λ ↦ Y * Λ - Λ * X` is invertible. -/
theorem isUnit_mulLeft_sub_mulRight_of_isCoprime {X Y : Matrix n n R}
    (h : IsCoprime X.charpoly Y.charpoly) :
    IsUnit (LinearMap.mulLeft R Y - LinearMap.mulRight R X) :=
  LinearMap.isUnit_mulLeft_sub_mulRight (aeval_self_charpoly X)
    (isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm)

/-- **Sylvester's theorem for rectangular matrices.** If the characteristic polynomials of the
square matrices `X` and `Y` are coprime, the Sylvester map `Λ ↦ Y * Λ - Λ * X` on rectangular
matrices is bijective. -/
theorem sylvesterMap_bijective_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly) :
    Function.Bijective (sylvesterMap Y X) := by
  obtain ⟨u, hu⟩ := isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm
  rw [← Module.End.isUnit_iff, sylvesterMap_def]
  refine Commute.isUnit_sub_of_aeval_eq_zero (p := X.charpoly)
    (commute_mulLeftLinearMap_mulRightLinearMap Y X)
    (by rw [aeval_mulRightLinearMap, aeval_self_charpoly, mulRightLinearMap_zero_eq_zero]) ?_
  rw [aeval_mulLeftLinearMap, ← hu]
  refine isUnit_iff_exists.2 ⟨mulLeftLinearMap n R ↑u⁻¹, ?_, ?_⟩ <;>
    rw [Module.End.mul_eq_comp, ← mulLeftLinearMap_mul] <;> simp [Module.End.one_eq_id]

/-- If the characteristic polynomials of `X` and `Y` are coprime, `Λ ↦ Y * Λ - Λ * X` is
injective. -/
theorem mul_sub_mul_injective_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly) :
    Function.Injective fun Λ : Matrix m n R ↦ Y * Λ - Λ * X := fun _ _ hΛ ↦
  (sylvesterMap_bijective_of_isCoprime h).1 (by simpa only [sylvesterMap_apply] using hΛ)

/-- If the characteristic polynomials of `X` and `Y` are coprime, the Sylvester equation
`Y * Λ - Λ * X = Z` has a unique solution `Λ` for every `Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly)
    (Z : Matrix m n R) : ∃! Λ : Matrix m n R, Y * Λ - Λ * X = Z := by
  simpa only [sylvesterMap_apply] using (sylvesterMap_bijective_of_isCoprime h).existsUnique Z

/-- Over an algebraically closed field, if `X` and `Y` have no common eigenvalue, the Sylvester
equation `Y * Λ - Λ * X = Z` has a unique solution `Λ` for every `Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {X : Matrix n n K} {Y : Matrix m m K} (h : ∀ a, X.charpoly.IsRoot a → ¬Y.charpoly.IsRoot a)
    (Z : Matrix m n K) : ∃! Λ : Matrix m n K, Y * Λ - Λ * X = Z := by
  refine existsUnique_mul_sub_mul_eq_of_isCoprime
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun a ↦ ?_) Z
  simpa [or_iff_not_imp_left] using h a

end Sylvester

section Blocks

variable {κ : Type*} [DecidableEq κ] {p : n → κ} {D : Matrix n n R}

/-- **The blockwise Sylvester theorem.** Let `D` be block diagonal for the partition `p`, with
pairwise coprime characteristic polynomials of its diagonal blocks. Then for every `Z` there is
exactly one block-off-diagonal `M` whose commutator `D * M - M * D` agrees with `Z` off the
diagonal blocks. -/
theorem existsUnique_mul_sub_mul_eq_of_isCoprime_toBlock (hD : ∀ i j, p i ≠ p j → D i j = 0)
    (h : Pairwise fun a b ↦ IsCoprime (D.toSquareBlock p a).charpoly (D.toSquareBlock p b).charpoly)
    (Z : Matrix n n R) :
    ∃! M : Matrix n n R, (∀ i j, p i = p j → M i j = 0) ∧
      ∀ i j, p i ≠ p j → (D * M - M * D) i j = Z i j := by
  -- The block `(a, b)`, `a ≠ b`, of a solution solves the Sylvester equation of the diagonal
  -- blocks `a` and `b`, whose solution `Λ a b` is unique.
  have hsol (M : Matrix n n R) (hM : ∀ i j, p i ≠ p j → (D * M - M * D) i j = Z i j) (a b : κ)
      (hab : a ≠ b) :
      D.toSquareBlock p a * M.toBlock (p · = a) (p · = b) -
        M.toBlock (p · = a) (p · = b) * D.toSquareBlock p b =
          Z.toBlock (p · = a) (p · = b) := by
    rw [← toBlock_mul_sub_mul_of_blockDiagonal hD]
    ext i j
    rw [toBlock_apply, toBlock_apply]
    exact hM i j (by rw [i.property, j.property]; exact hab)
  have hΛ (a b : κ) : ∃ Λ : Matrix {i // p i = a} {i // p i = b} R, a ≠ b →
      D.toSquareBlock p a * Λ - Λ * D.toSquareBlock p b =
        Z.toBlock (p · = a) (p · = b) := by
    by_cases hab : a = b
    · exact ⟨0, fun h ↦ (h hab).elim⟩
    · exact ((existsUnique_mul_sub_mul_eq_of_isCoprime (h (Ne.symm hab)) _).exists).imp
        fun _ h _ ↦ h
  choose Λ hΛ using hΛ
  set M : Matrix n n R := of fun i j ↦ if p i = p j then 0 else Λ (p i) (p j) ⟨i, rfl⟩ ⟨j, rfl⟩
  have hM (a b : κ) (hab : a ≠ b) : M.toBlock (p · = a) (p · = b) = Λ a b := by
    ext ⟨i, rfl⟩ ⟨j, rfl⟩
    simp [M, hab]
  refine ⟨M, ⟨fun i j hij ↦ by simp [M, hij], fun i j hij ↦ ?_⟩, ?_⟩
  · have := congrFun₂ (toBlock_mul_sub_mul_of_blockDiagonal hD M (p i) (p j)) ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [hM _ _ hij, hΛ _ _ hij] at this
    simpa using this
  · rintro M' ⟨hM'₀, hM'⟩
    ext i j
    by_cases hij : p i = p j
    · simp [M, hij, hM'₀ i j hij]
    · have := mul_sub_mul_injective_of_isCoprime (h (Ne.symm hij))
        ((hsol M' hM' _ _ hij).trans (hΛ _ _ hij).symm)
      simpa [M, hij] using congrFun₂ this ⟨i, rfl⟩ ⟨j, rfl⟩

/-- When the right-hand side vanishes on the diagonal blocks, the unique off-diagonal
solution of the blockwise Sylvester equation satisfies the equality on all entries. -/
theorem existsUnique_mul_sub_mul_eq_of_forall_ne_apply_eq_zero
    (hD : ∀ i j, p i ≠ p j → D i j = 0)
    (h : Pairwise fun a b ↦ IsCoprime (D.toSquareBlock p a).charpoly (D.toSquareBlock p b).charpoly)
    {Z : Matrix n n R} (hZ : ∀ i j, p i = p j → Z i j = 0) :
    ∃! M : Matrix n n R, (∀ i j, p i = p j → M i j = 0) ∧ D * M - M * D = Z := by
  obtain ⟨M, ⟨hM₀, hM⟩, huniq⟩ := existsUnique_mul_sub_mul_eq_of_isCoprime_toBlock hD h Z
  refine ⟨M, ⟨hM₀, ?_⟩, fun N hN ↦ huniq N ⟨hN.1, fun i j _ ↦ congrFun₂ hN.2 i j⟩⟩
  ext i j
  by_cases hij : p i = p j
  · have hzero : M.toBlock (p · = p i) (p · = p i) = 0 := by
      ext a b
      exact hM₀ a b (a.property.trans b.property.symm)
    have hblock := toBlock_mul_sub_mul_of_blockDiagonal hD M (p i) (p i)
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hblock
    rw [hZ i j hij]
    exact congrFun₂ hblock ⟨i, rfl⟩ ⟨j, hij.symm⟩
  · exact hM i j hij

/-- **The blockwise Sylvester theorem with a block-diagonal correction.** Let `D` be block diagonal
for the partition `p`, with pairwise coprime characteristic polynomials of its diagonal blocks.
Then every `W` can be written in exactly one way as `D * M - M * D - N` with `M`
block-off-diagonal and `N` block diagonal. -/
theorem existsUnique_mul_sub_mul_sub_eq_of_isCoprime_toBlock (hD : ∀ i j, p i ≠ p j → D i j = 0)
    (h : Pairwise fun a b ↦ IsCoprime (D.toSquareBlock p a).charpoly (D.toSquareBlock p b).charpoly)
    (W : Matrix n n R) :
    ∃! x : Matrix n n R × Matrix n n R, ((∀ i j, p i = p j → x.1 i j = 0) ∧
      ∀ i j, p i ≠ p j → x.2 i j = 0) ∧ D * x.1 - x.1 * D - x.2 = W := by
  obtain ⟨M, ⟨hM₀, hM⟩, huniq⟩ := existsUnique_mul_sub_mul_eq_of_isCoprime_toBlock hD h W
  refine ⟨(M, D * M - M * D - W), ⟨⟨hM₀, fun i j hij ↦ ?_⟩, by simp⟩, ?_⟩
  · simp [hM i j hij]
  · rintro ⟨M', N'⟩ ⟨⟨hM'₀, hN'⟩, hW⟩
    dsimp only at hM'₀ hN' hW
    obtain rfl : M' = M := huniq M' ⟨hM'₀, fun i j hij ↦ by
      rw [← hW]
      simp [hN' i j hij]⟩
    simp [← hW]

end Blocks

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

/-- **Uniqueness of reordered factors.** If `(z I - S) (z I - T) = (z I - S') (z I - T')` and the
characteristic polynomials of `T'` and `S` are coprime, then `S = S'` and `T = T'`. -/
theorem eq_and_eq_of_charmatrix_mul_charmatrix_eq {S' T' : Matrix n n R}
    (h : charmatrix S * charmatrix T = charmatrix S' * charmatrix T')
    (hc : IsCoprime T'.charpoly S.charpoly) : S = S' ∧ T = T' :=
  eq_and_eq_of_X_sub_C_mul_X_sub_C_eq
    (X_sub_C_mul_X_sub_C_eq_iff.2 (charmatrix_mul_charmatrix_eq_iff.1 h))
    (mul_sub_mul_injective_of_isCoprime hc)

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
