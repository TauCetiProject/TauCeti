/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Normalizer

/-!
# Determinant-one monomial matrices and the normalizer of the diagonal torus of `SLₙ`

The determinant-one monomial matrices, the preimage in `SLₙ(k)` of the monomial subgroup
`TauCeti.monomialGL k n` of `GLₙ(k)`, always normalize the diagonal torus of `SLₙ(k)`. This file
determines when they are the whole normalizer: over a nontrivial commutative ring with
cancellation by nonzero elements, this holds exactly when the determinant-one diagonal torus
separates every pair of coordinates.

If the torus does not separate the coordinates `i` and `j`, every determinant-one diagonal
matrix has equal entries at `i` and `j`, so it commutes with the transvections `1 + c Eᵢⱼ`. These
centralize the torus, and for `c ≠ 0` they are not monomial. This is what happens for `SL₂` over
`𝔽₂` and `𝔽₃`, where the torus is the centre and its normalizer is all of `SL₂`, and for every
`SLₙ` with `n ≥ 2` over `𝔽₂`, where it is trivial.

## Main declarations

* `Matrix.SpecialLinearGroup.mem_diagonalTorus_two_iff` and
  `Matrix.SpecialLinearGroup.toGL_mem_monomialGL_two_iff`: a matrix of `SL₂` is diagonal exactly
  when its off-diagonal entries vanish, and monomial exactly when it is diagonal or antidiagonal.
* `Matrix.SpecialLinearGroup.comap_monomialGL_le_normalizer_diagonalTorus`: determinant-one
  monomial matrices normalize the diagonal torus.
* `Matrix.SpecialLinearGroup.transvection_mem_centralizer_diagonalTorus`: a transvection at two
  coordinates that the torus does not separate commutes with the torus.
* `Matrix.SpecialLinearGroup.normalizer_diagonalTorus_eq_comap_monomialGL_iff`: the normalizer of
  the diagonal torus is the group of determinant-one monomial matrices exactly when the torus
  separates coordinates.
* `Matrix.SpecialLinearGroup.normalizer_diagonalTorus_two_eq_top`: over a ring in which every unit
  has square one, the normalizer of the diagonal torus of `SL₂` is the whole group.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), Section 26.3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter IV, §2.
-/

public section

open Matrix TauCeti

namespace Matrix.SpecialLinearGroup

universe u

variable {k : Type u} {n : ℕ} [CommRing k]

/-- A matrix of `SL₂` over a commutative ring is diagonal exactly when its two off-diagonal entries
vanish. -/
theorem mem_diagonalTorus_two_iff {g : SpecialLinearGroup (Fin 2) k} :
    g ∈ diagonalTorus k 2 ↔ g 0 1 = 0 ∧ g 1 0 = 0 := by
  rw [mem_diagonalTorus_iff]
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide)⟩, fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- A matrix of `SL₂` over a commutative ring lies in the monomial group exactly when it is
diagonal or antidiagonal. -/
theorem toGL_mem_monomialGL_two_iff {g : SpecialLinearGroup (Fin 2) k} :
    toGL g ∈ monomialGL k 2 ↔ (g 0 1 = 0 ∧ g 1 0 = 0) ∨ (g 0 0 = 0 ∧ g 1 1 = 0) := by
  have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  rw [mem_monomialGL_iff_exists_perm, coe_GL_coe_matrix]
  constructor
  · rintro ⟨σ, hσ⟩
    rcases hperm σ with rfl | rfl
    · exact Or.inl ⟨hσ 0 1 (by simp), hσ 1 0 (by simp)⟩
    · exact Or.inr ⟨hσ 0 0 (by simp), hσ 1 1 (by simp)⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h, h']⟩
    · exact ⟨Equiv.swap 0 1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h, h']⟩

/-- The determinant-one monomial matrices normalize the diagonal torus of `SLₙ(k)`. -/
theorem comap_monomialGL_le_normalizer_diagonalTorus :
    (monomialGL k n).comap toGL ≤
      Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) :=
  fun _ hg ↦ mem_normalizer_diagonalTorus_of_toGL_mem (monomialGL_le_normalizer hg)

/-- **A transvection at two coordinates that the diagonal torus does not separate centralizes the
torus.** If every determinant-one diagonal matrix of units has the same entry at `i` and at `j`,
then the transvection `1 + c Eᵢⱼ` commutes with the diagonal torus of `SLₙ(k)`. -/
theorem transvection_mem_centralizer_diagonalTorus {i j : Fin n} (hij : i ≠ j)
    (h : ∀ t : Fin n → kˣ, ∏ r, (t r : k) = 1 → t i = t j) (c : k) :
    transvection hij c ∈
      Subgroup.centralizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) := by
  refine Subgroup.mem_centralizer_iff.mpr fun g hg ↦ ?_
  obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.mp (mem_diagonalTorus_iff_toGL_mem.mp hg)
  have hprod : ∏ r, (t r : k) = 1 := by
    rw [← Units.coe_prod, ← det_diagGL, ht, coeToGL_det, Units.val_one]
  have hc : (((t i)⁻¹ : kˣ) : k) * c * (t j : k) = c := by
    rw [h t hprod, mul_right_comm, Units.inv_mul, one_mul]
  apply toGL_injective
  rw [map_mul, map_mul, toGL_transvection_eq_transvectionUnit, ← ht,
    transvectionUnit_mul_diagGL, hc]

/-- **Over a ring in which every unit has square one, every matrix of `SL₂(k)` normalizes the
diagonal torus**, because the torus is then the centre
(`Matrix.SpecialLinearGroup.diagonalTorus_two_eq_center_iff`). This applies to `𝔽₂` and `𝔽₃`. -/
theorem normalizer_diagonalTorus_two_eq_top (h : ∀ a : kˣ, a ^ 2 = 1) :
    Subgroup.normalizer (diagonalTorus k 2 : Set (SpecialLinearGroup (Fin 2) k)) = ⊤ := by
  rw [diagonalTorus_two_eq_center_iff.mpr h]
  exact (Subgroup.center (SpecialLinearGroup (Fin 2) k)).normalizer_eq_top

variable [IsCancelMulZero k]

/-- When the determinant-one diagonal torus separates coordinates, its normalizer in `SLₙ(k)` is
the group of determinant-one monomial matrices. -/
theorem normalizer_diagonalTorus_eq_comap_monomialGL
    (hsep : DiagonalTorusSeparatesCoordinates k n) :
    Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) =
      (monomialGL k n).comap toGL := by
  refine le_antisymm (fun g hg ↦ Subgroup.mem_comap.mpr ?_)
    comap_monomialGL_le_normalizer_diagonalTorus
  by_cases hn : Subsingleton (Fin n)
  · -- In dimensions zero and one every matrix is diagonal.
    exact diagonalTorus_le_monomialGL
      (TauCeti.mem_diagonalTorus_iff.mpr (Matrix.isDiag_of_subsingleton _))
  · have := hsep.nontrivial_of_not_subsingleton hn
    rw [← normalizer_diagonalTorus_eq_monomialGL]
    exact (mem_normalizer_diagonalTorus_iff_toGL_mem hsep).mp hg

/-- **The normalizer of the diagonal torus of `SLₙ(k)` is the group of determinant-one monomial
matrices exactly when the torus separates coordinates.** If two coordinates `i` and `j` are not
separated, the transvections `1 + c Eᵢⱼ` with `c ≠ 0` normalize the torus without being
monomial. -/
theorem normalizer_diagonalTorus_eq_comap_monomialGL_iff [Nontrivial k] :
    Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) =
        (monomialGL k n).comap toGL ↔
      DiagonalTorusSeparatesCoordinates k n := by
  refine ⟨fun h ↦ diagonalTorusSeparatesCoordinates_iff.mpr fun i j hij ↦ ?_,
    normalizer_diagonalTorus_eq_comap_monomialGL⟩
  by_contra hne
  push Not at hne
  have hmem := Subgroup.centralizer_le_normalizer _
    (transvection_mem_centralizer_diagonalTorus hij hne 1)
  rw [h, Subgroup.mem_comap, toGL_transvection_eq_transvectionUnit] at hmem
  exact transvectionUnit_notMem_monomialGL hij one_ne_zero hmem

end Matrix.SpecialLinearGroup
