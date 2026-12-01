/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Reindex
public import TauCeti.Analysis.Matrix.Cartan.Closed.Symplectic
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Cartan decompositions of the matrix models of `Sp(2n, ℝ)` and `GL(n, ℂ)`

The real symplectic group `Sp(2n, ℝ)` and the realification `C_ℝ` of `GL(n, ℂ)`, written on
`Fin (n + n)` as `TauCeti.GLSymplecticFin n ℝ` and `TauCeti.realifyRangeFin n`, are global
matrix-cover models of themselves (`TauCeti.FiniteCartanMatrixModel.symplectic`,
`TauCeti.FiniteCartanMatrixModel.realifiedGL`). The generic theory of a model gives each a Cartan
decomposition `K × 𝔭_H ≃ₜ H` and a Cartan automorphism. Both groups also have direct Cartan
decompositions on the index type `Fin n ⊕ Fin n`, `U(n) × 𝔭 ≃ₜ H`, `(U, X) ↦ realify U * exp X`
(`TauCeti.GLSymplectic.cartanHomeomorph`, `Matrix.GeneralLinearGroup.realifyCartanHomeomorph`),
whose coordinates are the polar factors. This file shows that the two constructions agree, after
reindexing along `finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)`
(`TauCeti.GLSymplecticFin.mulEquivGLSymplectic`, `TauCeti.realifyRangeFinMulEquiv`).

* **The space `𝔭_H`.** It consists of the symmetric matrices whose back-reindexing lies in the
  symplectic Lie algebra `𝔰𝔭(2n, ℝ)` (`TauCeti.GLSymplecticFin.mem_hermitianLieSubmodule_iff`),
  respectively of the symmetric matrices commuting with `TauCeti.JFin`
  (`TauCeti.mem_hermitianLieSubmodule_realifyRangeFin_iff`).
* **The polar coordinates.** The `K`- and `𝔭_H`-coordinates of `g` in the model are the reindexed
  realified unitary coordinate and the reindexed symmetric coordinate of the direct
  decomposition: the orthogonal polar factor of `g` and the logarithm of its positive polar factor
  `√(gᵀ g)`.
* **The Cartan automorphism.** On `Sp(2n, ℝ)` it is the symplectic inverse-transpose involution
  `TauCeti.GLSymplectic.cartanInvolution`, conjugation by `J`; on `C_ℝ` it is the realification of
  `A ↦ (A*)⁻¹` on `GL(n, ℂ)`.

The coordinates are compared through the uniqueness of the Cartan decomposition of a model
(`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq`): reindexing commutes with
the matrix exponential (`Matrix.exp_reindex`), so the reindexed direct factorization
`g = realify U * exp X` is a factorization in the model.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17 and Chapter VI, Section 2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

variable {n : ℕ}

/-! ### The spaces `𝔭_H` -/

/-- **The space `𝔭` of `Sp(2n, ℝ)` on `Fin (n + n)`**: the symmetric matrices whose
back-reindexing along `finSumFinEquiv` lies in the symplectic Lie algebra `𝔰𝔭(2n, ℝ)`. -/
theorem GLSymplecticFin.mem_hermitianLieSubmodule_iff {X : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} :
    X ∈ (GLSymplecticFin n ℝ).hermitianLieSubmodule ↔
      X.IsHermitian ∧
        reindex finSumFinEquiv.symm finSumFinEquiv.symm X ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ := by
  rw [GLSymplecticFin_eq_map_reindexGL,
    Subgroup.mem_hermitianLieSubmodule_map_reindexGL_iff (isClosed_GLSymplectic (Fin n) ℝ),
    GLSymplectic.mem_hermitianLieSubmodule_iff, isHermitian_reindex_iff]

/-- **The space `𝔭` of the realified `GL(n, ℂ)` on `Fin (n + n)`**: the symmetric matrices
commuting with `TauCeti.JFin`. -/
theorem mem_hermitianLieSubmodule_realifyRangeFin_iff
    {X : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} :
    X ∈ (realifyRangeFin n).hermitianLieSubmodule ↔ X.IsHermitian ∧ Commute (JFin n ℝ) X := by
  rw [realifyRangeFin_def,
    Subgroup.mem_hermitianLieSubmodule_map_reindexGL_iff (isClosed_range_realify (Fin n) ℂ),
    mem_hermitianLieSubmodule_range_realify_iff, isHermitian_reindex_iff,
    ← commute_reindex_J_iff, Matrix.reindex_apply, ← JFin_eq_submatrix]

/-! ### The real symplectic group -/

namespace FiniteCartanMatrixModel

/-- The Cartan decomposition of the model of `Sp(2n, ℝ)` has the reindexed coordinates of the
direct Cartan decomposition `TauCeti.GLSymplectic.cartanHomeomorph`. -/
private theorem symplectic_cartanHomeomorph_symm (g : GLSymplecticFin n ℝ) :
    ((((symplectic n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
        reindex finSumFinEquiv finSumFinEquiv (((GLSymplectic.cartanHomeomorph (Fin n)).symm
          (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).1 : Matrix (Fin n) (Fin n) ℂ).realify ∧
      ((symplectic n).cartanHomeomorph.symm g).2.val =
        reindex finSumFinEquiv finSumFinEquiv ((((GLSymplectic.cartanHomeomorph (Fin n)).symm
          (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).2 :
            selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  set q := (GLSymplectic.cartanHomeomorph (Fin n)).symm
    (GLSymplecticFin.mulEquivGLSymplectic n ℝ g) with hq
  -- `g` is the reindexed product `realify U * exp X` of the direct decomposition
  have hg : ((g : GL (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv ((q.1 : Matrix (Fin n) (Fin n) ℂ).realify *
        NormedSpace.exp ((q.2 : selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
    rw [← GLSymplectic.val_cartanHomeomorph_apply, hq, Homeomorph.apply_symm_apply,
      GLSymplecticFin.coe_mulEquivGLSymplectic, Equiv.coe_reindexGL]
    simp [Matrix.reindex_apply]
  -- the reindexed realified unitary factor is orthogonal and symplectic
  have hU := (unitaryGroupEquivSymplecticInfOrthogonal q.1).property
  have hkH : finSumFinEquiv.reindexGL ℝ (unitaryGroupEquivSymplecticInfOrthogonal q.1 :
      GL (Fin n ⊕ Fin n) ℝ) ∈ GLSymplecticFin n ℝ :=
    GLSymplecticFin_eq_map_reindexGL n ℝ ▸ Subgroup.mem_map_of_mem _ hU.1
  have hk : finSumFinEquiv.reindexGL ℝ (unitaryGroupEquivSymplecticInfOrthogonal q.1 :
      GL (Fin n ⊕ Fin n) ℝ) ∈ unitarySubgroup (GL (Fin (n + n)) ℝ) :=
    Equiv.map_reindexGL_unitarySubgroup finSumFinEquiv ℝ ▸ Subgroup.mem_map_of_mem _ hU.2
  -- the reindexed symmetric factor lies in `𝔭_H`
  have hY : reindex finSumFinEquiv finSumFinEquiv
      ((q.2 : selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ (GLSymplecticFin n ℝ).hermitianLieSubmodule :=
    GLSymplecticFin.mem_hermitianLieSubmodule_iff.2
      ⟨(isHermitian_reindex_iff _).2 (isHermitian_iff_isSelfAdjoint.2 q.2.val.property), by
        rw [← Matrix.reindex_symm, Equiv.symm_apply_apply]
        exact q.2.property⟩
  have h : (symplectic n).cartanHomeomorph.symm g = _ :=
    ofSubgroup_cartanHomeomorph_symm_eq _ _ _ hkH hk hY (by
      rw [hg, exp_reindex]
      simp [unitaryGroupEquivSymplecticInfOrthogonal_apply, Matrix.reindex_apply,
        submatrix_mul_equiv])
  rw [h]
  exact ⟨by simp [unitaryGroupEquivSymplecticInfOrthogonal_apply, Matrix.reindex_apply], rfl⟩

/-- **The compact polar coordinate of the model of `Sp(2n, ℝ)`**: the `K`-coordinate of `g` is the
reindexed realification of the unitary coordinate of the direct Cartan decomposition
`TauCeti.GLSymplectic.cartanHomeomorph`, that is, of the orthogonal polar factor of `g`
(`TauCeti.GLSymplectic.realify_cartanHomeomorph_symm_apply_fst`). -/
theorem coe_symplectic_cartanHomeomorph_symm_apply_fst (g : GLSymplecticFin n ℝ) :
    ((((symplectic n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv (((GLSymplectic.cartanHomeomorph (Fin n)).symm
        (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).1 : Matrix (Fin n) (Fin n) ℂ).realify :=
  (symplectic_cartanHomeomorph_symm g).1

/-- **The symmetric polar coordinate of the model of `Sp(2n, ℝ)`**: the `𝔭_H`-coordinate of `g` is
the reindexed symmetric coordinate of the direct Cartan decomposition
`TauCeti.GLSymplectic.cartanHomeomorph`, that is, the logarithm of the positive polar factor
`√(gᵀ g)` (`TauCeti.GLSymplectic.coe_cartanHomeomorph_symm_apply_snd`). -/
theorem coe_symplectic_cartanHomeomorph_symm_apply_snd (g : GLSymplecticFin n ℝ) :
    ((symplectic n).cartanHomeomorph.symm g).2.val =
      reindex finSumFinEquiv finSumFinEquiv ((((GLSymplectic.cartanHomeomorph (Fin n)).symm
        (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).2 :
          selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  (symplectic_cartanHomeomorph_symm g).2

/-- **The Cartan automorphism of the model of `Sp(2n, ℝ)`** is the symplectic inverse-transpose
involution `TauCeti.GLSymplectic.cartanInvolution`, conjugation by `J`. -/
theorem symplectic_cartanInvolution_apply (g : GLSymplecticFin n ℝ) :
    (symplectic n).cartanInvolution g =
      (GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm
        (GLSymplectic.cartanInvolution (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)) := by
  rw [symplectic_def, ofSubgroup_cartanInvolution]
  refine Subtype.ext (Units.ext ?_)
  simp [Subgroup.coe_restrictStarInv_apply, star_eq_conjTranspose]

/-! ### The realified complex general linear group -/

/-- The Cartan decomposition of the model of the realified `GL(n, ℂ)` has the reindexed
coordinates of the direct Cartan decomposition `Matrix.GeneralLinearGroup.realifyCartanHomeomorph`.
-/
private theorem realifiedGL_cartanHomeomorph_symm (g : realifyRangeFin n) :
    ((((realifiedGL n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
        reindex finSumFinEquiv finSumFinEquiv (((realifyCartanHomeomorph (Fin n)).symm
          (realifyRangeFinMulEquiv n g)).1 : Matrix (Fin n) (Fin n) ℂ).realify ∧
      ((realifiedGL n).cartanHomeomorph.symm g).2.val =
        reindex finSumFinEquiv finSumFinEquiv ((((realifyCartanHomeomorph (Fin n)).symm
          (realifyRangeFinMulEquiv n g)).2 :
            selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  set q := (realifyCartanHomeomorph (Fin n)).symm (realifyRangeFinMulEquiv n g) with hq
  -- `g` is the reindexed product `realify U * exp X` of the direct decomposition
  have hg : ((g : GL (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv ((q.1 : Matrix (Fin n) (Fin n) ℂ).realify *
        NormedSpace.exp ((q.2 : selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
    rw [← val_realifyCartanHomeomorph_apply, hq, Homeomorph.apply_symm_apply,
      coe_realifyRangeFinMulEquiv, Equiv.coe_reindexGL]
    simp [Matrix.reindex_apply]
  -- the reindexed realified unitary factor is orthogonal and lies in `C_ℝ`
  have hU : realify (Fin n) ℂ (Unitary.toUnits q.1) ∈ unitarySubgroup (GL (Fin n ⊕ Fin n) ℝ) :=
    unitaryGroupEquivSymplecticInfOrthogonal_apply q.1 ▸
      (unitaryGroupEquivSymplecticInfOrthogonal q.1).property.2
  have hkH : finSumFinEquiv.reindexGL ℝ (realify (Fin n) ℂ (Unitary.toUnits q.1)) ∈
      realifyRangeFin n :=
    realifyRangeFin_def n ▸ Subgroup.mem_map_of_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  have hk : finSumFinEquiv.reindexGL ℝ (realify (Fin n) ℂ (Unitary.toUnits q.1)) ∈
      unitarySubgroup (GL (Fin (n + n)) ℝ) :=
    Equiv.map_reindexGL_unitarySubgroup finSumFinEquiv ℝ ▸ Subgroup.mem_map_of_mem _ hU
  -- the reindexed symmetric factor lies in `𝔭_H`
  have hY : reindex finSumFinEquiv finSumFinEquiv
      ((q.2 : selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ (realifyRangeFin n).hermitianLieSubmodule :=
    mem_hermitianLieSubmodule_realifyRangeFin_iff.2
      ⟨(isHermitian_reindex_iff _).2 (isHermitian_iff_isSelfAdjoint.2 q.2.val.property), by
        rw [JFin_eq_submatrix, ← Matrix.reindex_apply, commute_reindex_J_iff, ← Matrix.reindex_symm,
          Equiv.symm_apply_apply]
        exact q.2.property⟩
  have h : (realifiedGL n).cartanHomeomorph.symm g = _ :=
    ofSubgroup_cartanHomeomorph_symm_eq _ _ _ hkH hk hY (by
      rw [hg, exp_reindex]
      simp [Matrix.reindex_apply, submatrix_mul_equiv])
  rw [h]
  exact ⟨by simp [Matrix.reindex_apply], rfl⟩

/-- **The compact polar coordinate of the model of the realified `GL(n, ℂ)`**: the `K`-coordinate
of `g` is the reindexed realification of the unitary coordinate of the direct Cartan decomposition
`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, that is, of the orthogonal polar factor of
`g` (`Matrix.GeneralLinearGroup.realify_realifyCartanHomeomorph_symm_apply_fst`). -/
theorem coe_realifiedGL_cartanHomeomorph_symm_apply_fst (g : realifyRangeFin n) :
    ((((realifiedGL n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv (((realifyCartanHomeomorph (Fin n)).symm
        (realifyRangeFinMulEquiv n g)).1 : Matrix (Fin n) (Fin n) ℂ).realify :=
  (realifiedGL_cartanHomeomorph_symm g).1

/-- **The symmetric polar coordinate of the model of the realified `GL(n, ℂ)`**: the
`𝔭_H`-coordinate of `g` is the reindexed symmetric coordinate of the direct Cartan decomposition
`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, that is, the logarithm of the positive polar
factor `√(gᵀ g)` (`Matrix.GeneralLinearGroup.coe_realifyCartanHomeomorph_symm_apply_snd`). -/
theorem coe_realifiedGL_cartanHomeomorph_symm_apply_snd (g : realifyRangeFin n) :
    ((realifiedGL n).cartanHomeomorph.symm g).2.val =
      reindex finSumFinEquiv finSumFinEquiv ((((realifyCartanHomeomorph (Fin n)).symm
        (realifyRangeFinMulEquiv n g)).2 :
          selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  (realifiedGL_cartanHomeomorph_symm g).2

/-- **The Cartan automorphism of the model of the realified `GL(n, ℂ)`** is the realification of
the Cartan involution `A ↦ (A*)⁻¹` of `GL(n, ℂ)`. -/
theorem realifiedGL_cartanInvolution_realifyRangeFinMulEquiv_symm (A : GL (Fin n) ℂ) :
    (realifiedGL n).cartanInvolution ((realifyRangeFinMulEquiv n).symm ⟨realify (Fin n) ℂ A,
        MonoidHom.mem_range.2 ⟨A, rfl⟩⟩) =
      (realifyRangeFinMulEquiv n).symm ⟨realify (Fin n) ℂ (star A)⁻¹,
        MonoidHom.mem_range.2 ⟨_, rfl⟩⟩ := by
  rw [realifiedGL_def, ofSubgroup_cartanInvolution]
  refine Subtype.ext (Units.ext ?_)
  simp [Subgroup.coe_restrictStarInv_apply, star_eq_conjTranspose, ← realify_conjTranspose]

end FiniteCartanMatrixModel

end TauCeti
