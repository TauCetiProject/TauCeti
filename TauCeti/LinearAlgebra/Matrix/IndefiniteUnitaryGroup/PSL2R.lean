/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.RealSymplectic

/-!
# `SL(2, ℝ)` inside `U(1, 1)` through the Cayley matrix

Let `J = [[0, -1], [1, 0]]` be the standard symplectic form `Matrix.J (Fin 1) ℂ` on
`Fin 1 ⊕ Fin 1`. A real matrix of determinant one preserves the Hermitian form of Gram matrix
`-i J`, so `SL(2, ℝ)` lies in `Matrix.unitaryGroupOf (-i J)`, and an element of this group of
determinant one is real (`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.RealSymplectic`).

The **Cayley matrix** `C = [[i, i], [1, -1]]` (`TauCeti.Matrix.cayleyMatrix`) satisfies
`Cᴴ (2⁻¹ • (-i J)) C = diag(1, -1)`, the Gram matrix of `U(1, 1)`. So conjugation `g ↦ C⁻¹ g C`
(`Matrix.unitaryGroupOf.conjEquiv`) maps `Matrix.unitaryGroupOf (-i J)` isomorphically onto
`U(1, 1)`. Its restriction to `SL(2, ℝ)` is the homomorphism `TauCeti.Matrix.cayleyHom`. It is
injective, and `cayleyHom M` is central in `U(1, 1)` exactly when `M = ± 1`. Every element of
`U(1, 1)` of determinant one is in its image. As a map of projective lines, `C` sends `[1 : w]`
to `[i (1 + w) : 1 - w]`, that is `w` to the Cayley transform `i (1 + w) / (1 - w)` of the unit
disc onto the upper half-plane.

The topological statements, the isomorphism `PSL(2, ℝ) ≃ₜ* PU(1, 1)` and the comparison of the
actions on the unit disc and on the upper half-plane are in
`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PSL2R`.

## Main definitions

* `TauCeti.Matrix.cayleyMatrix`: the Cayley matrix `[[i, i], [1, -1]]` on `Fin 1 ⊕ Fin 1`.
* `TauCeti.Matrix.cayleyHom`: the homomorphism `M ↦ C⁻¹ M C` from `SL(2, ℝ)` to `U(1, 1)`.

## Main statements

* `TauCeti.Matrix.star_cayleyMatrix_mul_smul_mul_cayleyMatrix`: the congruence
  `Cᴴ (2⁻¹ • (-i J)) C = diag(1, -1)`.
* `TauCeti.Matrix.cayleyHom_injective`: `cayleyHom` is injective.
* `TauCeti.Matrix.cayleyHom_mem_center_iff`: `cayleyHom M` is central in `U(1, 1)` exactly when
  `M` is central in `SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.det_coe_cayleyHom`: `cayleyHom M` has determinant one.
* `TauCeti.Matrix.exists_cayleyHom_eq_of_det_eq_one`: every element of `U(1, 1)` of determinant
  one is in the image of `cayleyHom`.
* `TauCeti.Matrix.mem_range_cayleyHom_iff`: an element of `U(1, 1)` is in the image of
  `cayleyHom` exactly when its determinant is one.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Complex LieAlgebra.Orthogonal Matrix
open scoped MatrixGroups

namespace TauCeti.Matrix

/-- The **Cayley matrix** `C = [[i, i], [1, -1]]` on `Fin 1 ⊕ Fin 1`, with inverse
`2⁻¹ • Cᴴ`. As a map of projective lines it sends `[1 : w]` to `[i (1 + w) : 1 - w]`, so it carries
the unit disc to the upper half-plane by the Cayley transform `w ↦ i (1 + w) / (1 - w)`; it
transforms the Hermitian form of `U(1, 1)` into a multiple of `-i J`
(`TauCeti.Matrix.star_cayleyMatrix_mul_smul_mul_cayleyMatrix`). -/
noncomputable def cayleyMatrix : GL (Fin 1 ⊕ Fin 1) ℂ where
  val := fromBlocks (scalar (Fin 1) I) (scalar (Fin 1) I) 1 (-1)
  inv := (2⁻¹ : ℂ) • fromBlocks (scalar (Fin 1) (-I)) 1 (scalar (Fin 1) (-I)) (-1)
  val_inv := by
    ext (i | i) (j | j) <;>
      simp only [scalar_apply, Unique.eq_default i, Fin.default_eq_zero, Fin.isValue,
        Unique.eq_default j, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, Finset.univ_unique, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_singleton, diagonal_apply_eq,
        Matrix.one_apply, Matrix.neg_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, mul_neg, neg_mul, neg_neg, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_singleton, ↓reduceIte, Finset.sum_neg_distrib, add_neg_cancel, neg_add_cancel,
        reduceCtorEq] <;>
      grind [I_sq]
  inv_val := by
    ext (i | i) (j | j) <;>
      simp only [scalar_apply, Unique.eq_default i, Fin.default_eq_zero, Fin.isValue,
        Unique.eq_default j, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, Finset.univ_unique, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_singleton, diagonal_apply_eq,
        Matrix.one_apply, Matrix.neg_apply, mul_ite, mul_one, mul_zero, mul_neg, neg_mul,
        neg_neg, Finset.sum_ite_eq', Finset.mem_singleton, ↓reduceIte, Finset.sum_neg_distrib,
        reduceCtorEq] <;>
      grind [I_sq]

/-- The matrix of `TauCeti.Matrix.cayleyMatrix` is `[[i, i], [1, -1]]`. -/
theorem coe_cayleyMatrix : (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
    fromBlocks (scalar (Fin 1) I) (scalar (Fin 1) I) 1 (-1) :=
  (rfl)

/-- The inverse of the Cayley matrix is `2⁻¹ • [[-i, 1], [-i, -1]]`. -/
theorem coe_cayleyMatrix_inv : ((cayleyMatrix⁻¹ : GL (Fin 1 ⊕ Fin 1) ℂ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      (2⁻¹ : ℂ) • fromBlocks (scalar (Fin 1) (-I)) 1 (scalar (Fin 1) (-I)) (-1) :=
  (rfl)

/-- **The Cayley congruence**: `Cᴴ (2⁻¹ • (-i J)) C = diag(1, -1)`, so the Cayley matrix carries
the Hermitian form of Gram matrix `-i J` to `2` times the form of `U(1, 1)`. -/
theorem star_cayleyMatrix_mul_smul_mul_cayleyMatrix :
    star (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *
        ((2⁻¹ : ℝ) • ((-I) • J (Fin 1) ℂ)) * cayleyMatrix =
      indefiniteDiagonal (Fin 1) (Fin 1) ℂ := by
  rw [star_eq_conjTranspose, coe_cayleyMatrix]
  ext (i | i) (j | j) <;>
    simp only [scalar_apply, J, neg_smul, smul_neg, mul_neg, Algebra.mul_smul_comm,
      Unique.eq_default i, Fin.default_eq_zero, Fin.isValue, Unique.eq_default j,
      Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, conjTranspose_apply,
      Complex.star_def, Fintype.sum_sum_type, Finset.univ_unique, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_singleton,
      diagonal_apply_eq, diagonal_apply_ne, conj_I, neg_mul, map_neg, Finset.sum_neg_distrib,
      one_apply_eq, map_one, one_mul, smul_eq_mul, real_smul, ofReal_inv, ofReal_ofNat,
      Matrix.zero_apply, mul_zero, neg_zero, zero_add, mul_one, neg_neg, add_zero, I_mul_I,
      neg_add_rev, indefiniteDiagonal, Sum.elim_inl, Sum.elim_inr, ne_eq, reduceCtorEq,
      not_false_eq_true] <;>
    grind [I_sq]

/-- The homomorphism `M ↦ C⁻¹ M C` from `SL(2, ℝ)` to `U(1, 1)`, for the Cayley matrix `C`: the
real matrix `M`, read on `Fin 1 ⊕ Fin 1`, lies in `Matrix.unitaryGroupOf (-i J)`
(`Matrix.SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J`), and conjugation by `C`
(`Matrix.unitaryGroupOf.conjEquiv`) maps that group onto `U(1, 1)`. -/
noncomputable def cayleyHom : SL(2, ℝ) →* indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ :=
  (unitaryGroupOf.conjEquiv (by norm_num : (2⁻¹ : ℝ) ≠ 0)
      star_cayleyMatrix_mul_smul_mul_cayleyMatrix).toMonoidHom.comp
    (((SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (algebraMap ℝ ℂ))).comp
      (SpecialLinearGroup.reindex ℝ
        (finSumFinEquiv (m := 1) (n := 1)).symm).toMonoidHom).codRestrict _
      fun _ => SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J _ _)

/-- The matrix of `cayleyHom M` is `C⁻¹ M C`, with `M` read on `Fin 1 ⊕ Fin 1` over `ℂ`. -/
theorem _root_.Matrix.SpecialLinearGroup.coe_cayleyHom_apply (M : SL(2, ℝ)) :
    ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      ((cayleyMatrix⁻¹ : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *
        (reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).map (↑) *
        (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
  simp only [cayleyHom, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    unitaryGroupOf.coe_conjEquiv_apply, MonoidHom.codRestrict_apply, coe_units_inv,
    SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    Complex.coe_algebraMap]
  exact congrArg
    (fun X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ => _ * X.map ((↑) : ℝ → ℂ) * _)
    (SpecialLinearGroup.reindex_apply_coe _ _ M)

/-- The Cayley matrix intertwines `M` and `cayleyHom M`: `C * cayleyHom M = M * C`. -/
theorem _root_.Matrix.SpecialLinearGroup.cayleyMatrix_mul_coe_cayleyHom (M : SL(2, ℝ)) :
    (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *
        ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      (reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).map (↑) *
        (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
  rw [SpecialLinearGroup.coe_cayleyHom_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul]

/-- The image `cayleyHom M` has determinant one. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.det_coe_cayleyHom (M : SL(2, ℝ)) :
    ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).det = 1 := by
  rw [SpecialLinearGroup.coe_cayleyHom_apply, coe_units_inv, det_conj' cayleyMatrix.isUnit]
  have h := (algebraMap ℝ ℂ).map_det (reindex (finSumFinEquiv (m := 1) (n := 1)).symm
    finSumFinEquiv.symm (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ))
  rw [det_reindex_self, _root_.Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

/-- `TauCeti.Matrix.cayleyHom` is injective. -/
theorem cayleyHom_injective : Function.Injective cayleyHom := by
  intro M N h
  have h' := N.cayleyMatrix_mul_coe_cayleyHom
  rw [← h, SpecialLinearGroup.cayleyMatrix_mul_coe_cayleyHom,
    cayleyMatrix.isUnit.mul_left_inj] at h'
  exact Subtype.ext <| (reindex _ _).injective <| Matrix.map_injective ofReal_injective h'

/-- **The centre**: `cayleyHom M` is central in `U(1, 1)` exactly when `M` is central in
`SL(2, ℝ)`, that is `M = ± 1`. -/
@[simp]
theorem cayleyHom_mem_center_iff {M : SL(2, ℝ)} :
    cayleyHom M ∈ Subgroup.center (indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) ↔
      M ∈ Subgroup.center SL(2, ℝ) := by
  refine ⟨fun h => Subgroup.mem_center_iff.mpr fun N => cayleyHom_injective ?_, fun h => ?_⟩
  · rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp h (cayleyHom N)
  obtain ⟨r, hr, hrM⟩ := _root_.Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have hr2 : star (r : ℂ) * r = 1 := by
    rw [Complex.star_def, conj_ofReal, ← ofReal_mul, ← sq]
    simpa using congrArg ((↑) : ℝ → ℂ) hr
  have hscalar : (reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).map ((↑) : ℝ → ℂ) =
        scalar (Fin 1 ⊕ Fin 1) (r : ℂ) := by
    rw [← hrM]
    ext i j
    simp [scalar_apply, diagonal_apply, apply_ite ((↑) : ℝ → ℂ)]
  rw [indefiniteUnitaryGroup.center_eq_range_scalarHom]
  refine ⟨⟨(r : ℂ), Unitary.mem_iff_star_mul_self.mpr hr2⟩, unitaryGroupOf.ext ?_⟩
  rw [unitaryGroupOf.val_scalarHom, SpecialLinearGroup.coe_cayleyHom_apply, hscalar,
    Matrix.mul_assoc, (scalar_commute (r : ℂ) (Commute.all _) _).eq, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- **Every element of `U(1, 1)` of determinant one is `C⁻¹ M C` for some `M ∈ SL(2, ℝ)`.** -/
theorem exists_cayleyHom_eq_of_det_eq_one {g : indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ}
    (hg : ((g : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).det = 1) :
    ∃ M : SL(2, ℝ), cayleyHom M = g := by
  -- `C g C⁻¹` preserves the Hermitian form of `-i J` and has determinant one, so it is real.
  obtain ⟨h, rfl⟩ := (unitaryGroupOf.conjEquiv (by norm_num : (2⁻¹ : ℝ) ≠ 0)
      star_cayleyMatrix_mul_smul_mul_cayleyMatrix).surjective g
  rw [unitaryGroupOf.coe_conjEquiv_apply, det_conj' cayleyMatrix.isUnit] at hg
  obtain ⟨N, hN⟩ := exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J (neg_ne_zero.mpr I_ne_zero)
    h.property hg
  refine ⟨(SpecialLinearGroup.reindex ℝ (finSumFinEquiv (m := 1) (n := 1)).symm).symm N,
    unitaryGroupOf.ext ?_⟩
  have hM : reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((((SpecialLinearGroup.reindex ℝ (finSumFinEquiv (m := 1) (n := 1)).symm).symm N :
        SL(2, ℝ)) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)) = N :=
    (SpecialLinearGroup.reindex_apply_coe ℝ _ _).symm.trans
      (congrArg Subtype.val (MulEquiv.apply_symm_apply _ N))
  rw [SpecialLinearGroup.coe_cayleyHom_apply, unitaryGroupOf.coe_conjEquiv_apply, coe_units_inv,
    ← hN, SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe, hM,
    Complex.coe_algebraMap]

/-- **The image of `cayleyHom`**: an element of `U(1, 1)` is `C⁻¹ M C` for some `M ∈ SL(2, ℝ)`
exactly when its determinant is one. -/
theorem mem_range_cayleyHom_iff {g : indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ} :
    g ∈ cayleyHom.range ↔
      ((g : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).det = 1 := by
  refine ⟨fun h => ?_, fun hg => MonoidHom.mem_range.mpr (exists_cayleyHom_eq_of_det_eq_one hg)⟩
  obtain ⟨M, rfl⟩ := MonoidHom.mem_range.mp h
  exact M.det_coe_cayleyHom

/-- The kernel of `cayleyHom` followed by the quotient map onto `PU(1, 1)` is the centre of
`SL(2, ℝ)`. -/
theorem ker_mk_comp_cayleyHom :
    ((QuotientGroup.mk' (Subgroup.center (indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ))).comp
      cayleyHom).ker = Subgroup.center SL(2, ℝ) := by
  ext M
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, cayleyHom_mem_center_iff]

/-- The image under `cayleyHom` of `[[0, -1], [1, 0]]` is `i • diag(1, -1)`. -/
theorem coe_cayleyHom_eq_I_smul_indefiniteDiagonal {M : SL(2, ℝ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0]) :
    ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      I • indefiniteDiagonal (Fin 1) (Fin 1) ℂ := by
  have e0 : (finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) : Fin (1 + 1)) = 0 := (rfl)
  have e1 : (finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) : Fin (1 + 1)) = 1 := (rfl)
  rw [SpecialLinearGroup.coe_cayleyHom_apply, coe_cayleyMatrix_inv, coe_cayleyMatrix, hM]
  ext (i | i) (j | j)
  all_goals
    rw [Unique.eq_default i, Unique.eq_default j]
    simp only [scalar_apply, Nat.reduceAdd, reindex_apply, Equiv.symm_symm, Algebra.smul_mul_assoc,
      Fin.default_eq_zero, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply, map_apply,
      submatrix_apply, of_apply, cons_val', cons_val_fin_one, Fintype.sum_sum_type,
      Finset.univ_unique, fromBlocks_apply₁₁, Finset.sum_singleton, diagonal_apply_eq, e0,
      cons_val_zero, neg_mul, fromBlocks_apply₁₂, one_apply_eq, e1, cons_val_one, one_mul,
      smul_eq_mul, ofReal_zero, mul_zero, neg_zero, ofReal_one, zero_add, mul_one,
      fromBlocks_apply₂₁, ofReal_neg, mul_neg, neg_neg, add_zero, indefiniteDiagonal, Sum.elim_inl,
      fromBlocks_apply₂₂, Matrix.neg_apply, Finset.sum_neg_distrib, add_neg_cancel, ne_eq,
      reduceCtorEq, not_false_eq_true, diagonal_apply_ne, neg_add_cancel, Sum.elim_inr]
  all_goals ring_nf

end TauCeti.Matrix
