/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Algebra.Sylvester
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Sylvester equations and reordering of linear matrix factors

Let `X` and `Y` be square matrices over a commutative ring `R`, possibly of different sizes, whose
characteristic polynomials are coprime. By Sylvester's theorem the equation `Y * Λ - Λ * X = Z`
has a unique rectangular solution `Λ` for every `Z`. Over an algebraically closed field
coprimality means that `X` and `Y` have no common eigenvalue. Applied block by block, this gives
the block form: if `M` is block diagonal for a partition of the indices, with pairwise coprime
characteristic polynomials of the diagonal blocks, then `M * Λ - Λ * M = Z` has exactly one
solution `Λ` vanishing on the diagonal blocks for every `Z` vanishing there.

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
  coprime characteristic polynomials, the second for rectangular solutions.
* `Matrix.aeval_mulLeftLinearMap`, `Matrix.aeval_mulRightLinearMap`: polynomials in left and right
  multiplication by a square matrix on rectangular matrices.
* `Matrix.existsUnique_mul_sub_mul_eq_of_isAlgClosed`: the same over an algebraically closed
  field, for matrices without a common eigenvalue.
* `Matrix.existsUnique_mul_sub_mul_eq_of_forall_ne_apply_eq_zero`: Sylvester's theorem for the
  commutator with a block diagonal matrix, on matrices vanishing on the diagonal blocks.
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

section Bilinear

variable {R l m : Type*} [CommSemiring R]

/-- Evaluating a polynomial at left multiplication by a square matrix `Y` on `l × m` matrices
gives left multiplication by its value at `Y`. -/
@[simp]
theorem aeval_mulLeftLinearMap [Fintype l] [DecidableEq l] (Y : Matrix l l R) (p : R[X]) :
    aeval (mulLeftLinearMap m R Y) p = mulLeftLinearMap m R (aeval Y p) := by
  ext Λ : 1
  simp [aeval_eq_sum_range, Matrix.sum_mul]

/-- Evaluating a polynomial at right multiplication by a square matrix `X` on `l × m` matrices
gives right multiplication by its value at `X`. -/
@[simp]
theorem aeval_mulRightLinearMap [Fintype m] [DecidableEq m] (X : Matrix m m R) (p : R[X]) :
    aeval (mulRightLinearMap l R X) p = mulRightLinearMap l R (aeval X p) := by
  ext Λ : 1
  simp [aeval_eq_sum_range, Matrix.mul_sum]

end Bilinear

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

end Sylvester

section Rectangular

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Coprime characteristic polynomials make the rectangular Sylvester map bijective. -/
theorem bijective_sylvesterMap_of_isCoprime {X : Matrix m m R} {Y : Matrix n n R}
    (h : IsCoprime X.charpoly Y.charpoly) : Function.Bijective (sylvesterMap Y X) := by
  have hc : Commute (mulLeftLinearMap m R Y) (mulRightLinearMap n R X) :=
    commute_mulLeftLinearMap_mulRightLinearMap Y X
  rw [sylvesterMap_def]
  apply OrzechProperty.bijective_of_surjective_endomorphism
  apply hc.surjective_sub_of_aeval (p := X.charpoly)
  · simp [aeval_self_charpoly]
  · rw [aeval_mulLeftLinearMap]
    have hu := isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm
    exact fun Z ↦ ⟨(↑hu.unit⁻¹ : Matrix n n R) * Z, by
      simp only [mulLeftLinearMap_apply, ← Matrix.mul_assoc, hu.mul_val_inv, Matrix.one_mul]⟩

/-- **Sylvester's theorem for rectangular matrices.** If the characteristic polynomials of the
square matrices `X` and `Y` are coprime, the Sylvester equation `Y * Λ - Λ * X = Z` has a unique
`n × m` solution `Λ` for every `Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isCoprime {X : Matrix m m R} {Y : Matrix n n R}
    (h : IsCoprime X.charpoly Y.charpoly) (Z : Matrix n m R) :
    ∃! Λ : Matrix n m R, Y * Λ - Λ * X = Z := by
  simpa using (bijective_sylvesterMap_of_isCoprime h).existsUnique Z

/-- Over an algebraically closed field, if `X` and `Y` have no common eigenvalue, the Sylvester
equation `Y * Λ - Λ * X = Z` has a unique solution `Λ` for every `Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {X : Matrix m m K} {Y : Matrix n n K} (h : ∀ a, X.charpoly.IsRoot a → ¬Y.charpoly.IsRoot a)
    (Z : Matrix n m K) : ∃! Λ : Matrix n m K, Y * Λ - Λ * X = Z := by
  have hd : Disjoint (spectrum K Y) (spectrum K X) := by
    simp only [Set.disjoint_left, mem_spectrum_iff_isRoot_charpoly]
    exact fun a hy hx ↦ h a hx hy
  simpa using ((bijective_sylvesterMap_iff Y X).2 hd).existsUnique Z

end Rectangular

section BlockProducts

variable {R n o κ : Type*} [Fintype n] {p : n → κ}

/-- If `M` is block diagonal for the partition `p`, the block of `M * Λ` with rows labelled `a`
and columns selected by `q` is the diagonal block `a` of `M` times that block of `Λ`. -/
theorem toBlock_mul_of_forall_ne_apply_eq_zero_left [NonUnitalNonAssocSemiring R]
    [DecidableEq κ] {M : Matrix n n R} {Λ : Matrix n o R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (a : κ) (q : o → Prop) :
    (M * Λ).toBlock (p · = a) q = M.toSquareBlock p a * Λ.toBlock (p · = a) q := by
  refine toBlock_mul_of_mul_eq_zero M Λ _ (p · = a) q fun i j _ hi hj _ ↦ ?_
  rw [hM i j (hi.trans_ne (Ne.symm hj)), zero_mul]

/-- If `M` is block diagonal for the partition `p`, the block of `Λ * M` with rows selected by `q`
and columns labelled `b` is the corresponding block of `Λ` times the diagonal block `b` of `M`. -/
theorem toBlock_mul_of_forall_ne_apply_eq_zero_right [NonUnitalNonAssocSemiring R]
    [DecidableEq κ] {M : Matrix n n R} {Λ : Matrix o n R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (q : o → Prop) (b : κ) :
    (Λ * M).toBlock q (p · = b) = Λ.toBlock q (p · = b) * M.toSquareBlock p b := by
  refine toBlock_mul_of_mul_eq_zero Λ M q (p · = b) _ fun _ i j _ hi hj ↦ ?_
  rw [hM i j (fun h ↦ hi (h.trans hj)), mul_zero]

/-- If `M` is block diagonal and `Λ` vanishes on the diagonal blocks of the partition `p`, then
so does the commutator `M * Λ - Λ * M`. -/
theorem mul_sub_mul_apply_eq_zero_of_forall_ne_apply_eq_zero [NonUnitalNonAssocRing R]
    {M Λ : Matrix n n R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (hΛ : ∀ i j, p i = p j → Λ i j = 0) {i j : n} (hij : p i = p j) : (M * Λ - Λ * M) i j = 0 := by
  have h₁ : (M * Λ) i j = 0 := by
    refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ ↦ ?_)
    by_cases hl : p i = p l
    · rw [hΛ l j (hl ▸ hij), mul_zero]
    · rw [hM i l hl, zero_mul]
  have h₂ : (Λ * M) i j = 0 := by
    refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ ↦ ?_)
    by_cases hl : p l = p j
    · rw [hΛ i l (hij.trans hl.symm), zero_mul]
    · rw [hM l j hl, mul_zero]
  rw [Matrix.sub_apply, h₁, h₂, sub_zero]

end BlockProducts

section Blocks

variable {κ : Type*} {p : n → κ} {M : Matrix n n R}

/-- **Sylvester's theorem for block matrices.** Let `M` be block diagonal for a partition `p` of
the indices, with pairwise coprime characteristic polynomials of the diagonal blocks. Then for
every `Z` vanishing on the diagonal blocks there is exactly one `Λ` vanishing on the diagonal
blocks with `M * Λ - Λ * M = Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_forall_ne_apply_eq_zero [DecidableEq κ]
    (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (hc : ∀ a b, a ≠ b → IsCoprime (M.toSquareBlock p a).charpoly (M.toSquareBlock p b).charpoly)
    {Z : Matrix n n R} (hZ : ∀ i j, p i = p j → Z i j = 0) :
    ∃! Λ : Matrix n n R, (∀ i j, p i = p j → Λ i j = 0) ∧ M * Λ - Λ * M = Z := by
  -- The block `(a, b)` of the equation is a rectangular Sylvester equation.
  have hblock (Λ : Matrix n n R) (a b : κ) : (M * Λ - Λ * M).toBlock (p · = a) (p · = b) =
      M.toSquareBlock p a * Λ.toBlock (p · = a) (p · = b) -
        Λ.toBlock (p · = a) (p · = b) * M.toSquareBlock p b := by
    rw [← toBlock_mul_of_forall_ne_apply_eq_zero_left hM,
      ← toBlock_mul_of_forall_ne_apply_eq_zero_right hM]
    rfl
  choose S hS hSu using fun a b (hab : a ≠ b) ↦
    existsUnique_mul_sub_mul_eq_of_isCoprime (hc b a hab.symm) (Z.toBlock (p · = a) (p · = b))
  set Λ₀ : Matrix n n R :=
    of fun i j ↦ if h : p i = p j then 0 else S (p i) (p j) h ⟨i, rfl⟩ ⟨j, rfl⟩ with hΛ₀
  have hΛ₀d (i j : n) (hij : p i = p j) : Λ₀ i j = 0 := by simp [hΛ₀, hij]
  have hΛ₀S (a b : κ) (hab : a ≠ b) : Λ₀.toBlock (p · = a) (p · = b) = S a b hab := by
    ext ⟨i, rfl⟩ ⟨j, rfl⟩
    simp [hΛ₀, hab]
  refine ⟨Λ₀, ⟨hΛ₀d, ?_⟩, fun Λ ⟨hΛ, hΛZ⟩ ↦ ?_⟩
  · ext i j
    by_cases hij : p i = p j
    · rw [mul_sub_mul_apply_eq_zero_of_forall_ne_apply_eq_zero hM hΛ₀d hij, hZ i j hij]
    · have := Matrix.ext_iff.mpr (hblock Λ₀ (p i) (p j)) ⟨i, rfl⟩ ⟨j, rfl⟩
      rwa [hΛ₀S _ _ hij, hS _ _ hij] at this
  · ext i j
    by_cases hij : p i = p j
    · rw [hΛ i j hij, hΛ₀d i j hij]
    · have := hSu _ _ hij (Λ.toBlock (p · = p i) (p · = p j))
        (by beta_reduce; rw [← hblock, hΛZ])
      rw [← hΛ₀S _ _ hij] at this
      exact Matrix.ext_iff.mpr this ⟨i, rfl⟩ ⟨j, rfl⟩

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
