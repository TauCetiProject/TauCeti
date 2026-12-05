/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Rank.UnitKernel
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Orbit

/-!
# Negative lines in frame stabilizers

A frame representing a positive vector can be moved by an indefinite unitary matrix so that
its negative block loses rank. There is then room in the negative coordinate space for a
unit vector orthogonal both to the moved frame and to a prescribed family of test columns.
Rotating this line gives compact unitary transformations that fix the frame and the test columns.

This is the linear algebra used to test fixed Fock polynomials in a frame stabilizer. The
geometric argument follows `New.Exchange.exists_unitary_mulVec_eq_single`,
`New.Exchange.exists_unit_dotProduct_col_eq_zero` and
`New.Exchange.exists_mem_maxCompactU_eq_rotation` in
[lsernau/grh-lean, `New/Determinant/Exchange/NegativeIndices.lean`][negative-indices].

[negative-indices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/NegativeIndices.lean
-/

public section

open LieAlgebra.Orthogonal
open TauCeti.Matrix (indefiniteUnitaryGroup)
open scoped Matrix ComplexOrder

namespace Matrix

/-- If the negative block of `X` has a nonzero null vector, the negative coordinate space has
room for a unit row annihilating both `X` and `Y`, even when the number of columns of `X` and `Y`
is exactly its dimension. No independence of the test columns `Y` is required. -/
theorem exists_vecMul_toRows₂_eq_zero {𝕜 p q b a : Type*} [RCLike 𝕜]
    [Fintype q] [Fintype b] [Fintype a] (X : Matrix (p ⊕ q) b 𝕜) (Y : Matrix (p ⊕ q) a 𝕜)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card q)
    {v : b → 𝕜} (hv : v ≠ 0) (hX : X.toRows₂ *ᵥ v = 0) :
    ∃ r : q → 𝕜, r ᵥ* X.toRows₂ = 0 ∧ r ᵥ* Y.toRows₂ = 0 ∧ r ⬝ᵥ star r = 1 := by
  let A := fromCols X.toRows₂ Y.toRows₂
  have hker : A *ᵥ Sum.elim v 0 = 0 := by simp [A, fromCols_mulVec, hX]
  have hA : ¬ Function.Injective A.mulVec := by
    intro hi
    apply hv
    have he := hi (hker.trans (mulVec_zero A).symm)
    exact funext fun j ↦ congrFun he (Sum.inl j)
  obtain ⟨r, hr, hunit⟩ := A.exists_vecMul_eq_zero_of_not_injective
    (by simpa only [Fintype.card_sum] using hcard) hA
  simp only [A, vecMul_fromCols] at hr
  exact ⟨r, funext fun j ↦ congrFun hr (Sum.inl j), funext fun j ↦ congrFun hr (Sum.inr j), hunit⟩

/-- A positive vector represented by a frame can be moved onto any specified positive coordinate
line. The entire frame is moved by the same Hermitian isometry. -/
theorem exists_indefiniteUnitaryGroup_mulVec_eq_single_of_pos {𝕜 p q b : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype b]
    (X : Matrix (p ⊕ q) b 𝕜) (i : p) (v : b → 𝕜)
    (hv : 0 < star (X *ᵥ v) ⬝ᵥ indefiniteDiagonal p q 𝕜 *ᵥ (X *ᵥ v)) :
    ∃ (u : indefiniteUnitaryGroup p q 𝕜) (c : 𝕜), c ≠ 0 ∧
      (((u : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) * X) *ᵥ v =
        Pi.single (Sum.inl i) c := by
  let J := indefiniteDiagonal p q 𝕜
  let y := X *ᵥ v
  let c : ℝ := Real.sqrt (RCLike.re (star y ⬝ᵥ J *ᵥ y))
  have hc : 0 < c := Real.sqrt_pos.2 (RCLike.pos_iff.mp hv).1
  have hc₂ : (c : 𝕜) * (c : 𝕜) = star y ⬝ᵥ J *ᵥ y := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (RCLike.pos_iff.mp hv).1.le]
    apply RCLike.conj_eq_iff_re.mp
    simpa only [← RCLike.star_def] using
      isHermitian_indefiniteDiagonal.star_dotProduct_mulVec_comm y y
  have hxy : star (Pi.single (Sum.inl i) (c : 𝕜)) ⬝ᵥ
      J *ᵥ Pi.single (Sum.inl i) (c : 𝕜) = star y ⬝ᵥ J *ᵥ y := by
    rw [← hc₂, Pi.star_single, single_dotProduct]
    simp [J, indefiniteDiagonal]
  obtain ⟨u, hu⟩ := unitaryGroupOf.exists_mulVec_eq_of_eq_of_ne_zero
    isHermitian_indefiniteDiagonal hxy (ne_of_gt hv)
  exact ⟨u, c, RCLike.ofReal_ne_zero.mpr hc.ne', by rwa [← mulVec_mulVec]⟩

/-- The rank-one rotation of a unit row in the negative block is both definite and indefinite
unitary, and its determinant is the phase `z`. It fixes a matrix whose negative block is
annihilated by that row. -/
theorem exists_indefiniteUnitaryGroup_fix_of_vecMul_toRows₂_eq_zero
    {R p q b : Type*} [CommRing R] [StarRing R] [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Matrix (p ⊕ q) b R) {r : q → R}
    (hr : r ⬝ᵥ star r = 1) (hX : r ᵥ* X.toRows₂ = 0) (z : unitary R) :
    ∃ g : indefiniteUnitaryGroup p q R,
      ((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) =
        fromBlocks 1 0 0 (1 + ((z : R) - 1) • vecMulVec (star r) r) ∧
      ((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) ∈ unitaryGroup (p ⊕ q) R ∧
      ((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R).det = (z : R) ∧
      ((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) * X = X := by
  let P := vecMulVec (star r) r
  let B := 1 + ((z : R) - 1) • P
  have hP : star P = P := by simp [P, star_eq_conjTranspose, conjTranspose_vecMulVec]
  have hPP : P * P = P := by simp [P, vecMulVec_mul_vecMulVec, hr]
  have hB : B ∈ unitaryGroup q R := by
    rw [mem_unitaryGroup_iff']
    have hz : star (z : R) * (z : R) = 1 := z.property.1
    simp only [B, star_add, star_one, star_smul, hP, star_sub, add_mul, mul_add, one_mul, mul_one,
      smul_mul_smul_comm, hPP]
    linear_combination (norm := module) hz • P
  let g := TauCeti.Matrix.indefiniteUnitaryGroup.fromBlocksHom p q R (1, ⟨B, hB⟩)
  have hg : ((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) = fromBlocks 1 0 0 B := by
    simp [g, TauCeti.Matrix.indefiniteUnitaryGroup.val_fromBlocksHom]
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [hg, mem_unitaryGroup_iff', star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    simp [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hB, fromBlocks_one]
  · rw [hg, det_fromBlocks_zero₂₁, det_one, one_mul]
    simp [B, P, TauCeti.det_one_add_smul_vecMulVec, hr]
  · have hfix : B * X.toRows₂ = X.toRows₂ := by
      simp [B, P, Matrix.add_mul, vecMulVec_mul, hX]
    calc
      _ = fromBlocks 1 0 0 B * fromRows X.toRows₁ X.toRows₂ := by rw [hg, fromRows_toRows]
      _ = X := by
        rw [fromBlocks_mul_fromRows]
        simp [hfix]

/-- If the Gram matrix of a frame is not negative semidefinite, a change of coordinates by an
indefinite unitary matrix puts its stabilizer in a form that admits negative-line rotations.
Each test matrix with at most `card q - card b` columns can be fixed by all rotations of some
such line, using the same change of coordinates for all tests. -/
theorem exists_indefiniteUnitaryGroup_negative_line_stabilizer {𝕜 p q b a : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype b] [Fintype a]
    (X : Matrix (p ⊕ q) b 𝕜) (hX : ¬ (-(Xᴴ * indefiniteDiagonal p q 𝕜 * X)).PosSemidef)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card q) :
    ∃ u : indefiniteUnitaryGroup p q 𝕜, ∀ Y : Matrix (p ⊕ q) a 𝕜,
      ∃ r : q → 𝕜, r ⬝ᵥ star r = 1 ∧ ∀ z : unitary 𝕜,
        ∃ g : indefiniteUnitaryGroup p q 𝕜,
          ((g : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) =
            fromBlocks 1 0 0 (1 + ((z : 𝕜) - 1) • vecMulVec (star r) r) ∧
          ((g : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) ∈ unitaryGroup (p ⊕ q) 𝕜 ∧
          ((g : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜).det = (z : 𝕜) ∧
          ((g : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) *
            (((u : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) * X) =
            ((u : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) * X ∧
          ((g : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) * Y = Y := by
  let J := indefiniteDiagonal p q 𝕜
  have hJ : J.IsHermitian := isHermitian_indefiniteDiagonal
  obtain ⟨v, hv⟩ : ∃ v, 0 < star (X *ᵥ v) ⬝ᵥ J *ᵥ (X *ᵥ v) := by
    by_contra! h
    apply hX
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_conjTranspose_mul_mul X hJ).neg
      fun v ↦ ?_
    rw [neg_mulVec, dotProduct_neg, neg_nonneg, star_dotProduct_conjTranspose_mul_mul_mulVec]
    have he := RCLike.conj_eq_iff_im.mp (hJ.star_dotProduct_mulVec_comm (X *ᵥ v) (X *ᵥ v))
    exact RCLike.nonpos_iff.mpr ⟨le_of_not_gt (fun h' ↦ h v (RCLike.pos_iff.mpr ⟨h', he⟩)), he⟩
  have hp : Nonempty p := by
    by_contra! h
    have hJ' : J = -(1 : Matrix (p ⊕ q) (p ⊕ q) 𝕜) := by
      ext i j
      rcases i with i | i
      · exact isEmptyElim i
      rcases j with j | j
      · exact isEmptyElim j
      by_cases hij : i = j <;> simp [J, indefiniteDiagonal, hij]
    rw [hJ', neg_mulVec, dotProduct_neg, one_mulVec] at hv
    exact (not_lt_of_ge (neg_nonpos.mpr (dotProduct_star_self_nonneg _))) hv
  obtain ⟨i⟩ := hp
  obtain ⟨u, c, _, hu⟩ := X.exists_indefiniteUnitaryGroup_mulVec_eq_single_of_pos i v hv
  let A := ((u : GL (p ⊕ q) 𝕜) : Matrix (p ⊕ q) (p ⊕ q) 𝕜) * X
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hA : A.toRows₂ *ᵥ v = 0 := by
    have h : A *ᵥ v = Pi.single (Sum.inl i) c := hu
    rw [← fromRows_toRows A, fromRows_mulVec] at h
    exact funext fun j ↦ by simpa using congrFun h (Sum.inr j)
  refine ⟨u, fun Y ↦ ?_⟩
  obtain ⟨r, hrA, hrY, hr⟩ := A.exists_vecMul_toRows₂_eq_zero Y hcard hv₀ hA
  refine ⟨r, hr, fun z ↦ ?_⟩
  obtain ⟨g, hg, hgU, hd, hgA⟩ :=
    A.exists_indefiniteUnitaryGroup_fix_of_vecMul_toRows₂_eq_zero hr hrA z
  obtain ⟨g', hg', _, _, hgY⟩ :=
    Y.exists_indefiniteUnitaryGroup_fix_of_vecMul_toRows₂_eq_zero hr hrY z
  have heq : g = g' := unitaryGroupOf.ext (hg.trans hg'.symm)
  exact ⟨g, hg, hgU, hd, hgA, heq ▸ hgY⟩

end Matrix
