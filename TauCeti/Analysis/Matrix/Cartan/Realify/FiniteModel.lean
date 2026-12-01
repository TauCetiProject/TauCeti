/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Symplectic
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The matrix models of `Sp(2n, ℝ)` and `C_ℝ` and their direct Cartan decompositions

The real symplectic group `Sp(2n, ℝ)` and the realification `C_ℝ` of `GL(n, ℂ)` are closed,
transpose-stable and connected subgroups of `GL(2n, ℝ)`, so each is its own global matrix-cover
model, with covering homomorphism the identity: `TauCeti.FiniteCartanMatrixModel.symplectic n` on
`TauCeti.GLSymplecticFin n ℝ` and `TauCeti.FiniteCartanMatrixModel.realifiedGL n` on
`TauCeti.realifyRangeFin n`, both indexed by `Fin (n + n)`. The generic theory of models then
gives each a Cartan decomposition `K × 𝔭_H ≃ₜ H`, `(k, X) ↦ k * exp X`, a Cartan automorphism and
the maximal compact subgroup `K = H ∩ O(2n)`.

Both groups also have direct Cartan decompositions on the index type `Fin n ⊕ Fin n`,
`(U, X) ↦ realify U * exp X` with `U` in the unitary group `U(n)`
(`TauCeti.GLSymplectic.cartanHomeomorph`, `Matrix.GeneralLinearGroup.realifyCartanHomeomorph`),
and `Sp(2n, ℝ)` has a direct maximal compact subgroup, proved maximal by trace growth
(`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`), and a direct Cartan involution,
conjugation by `J` (`TauCeti.GLSymplectic.cartanInvolution`). This file shows that the generic
constructions are the direct ones, transported along the reindexing isomorphisms
`TauCeti.GLSymplecticFin.mulEquivGLSymplectic` and `TauCeti.realifyRangeFinMulEquiv`:

* **The maximal compact subgroup.** The compact subgroup of each model is the image of the
  orthogonal elements of `Sp(2n, ℝ)`, respectively `C_ℝ`, which form the realified `U(n)`.
* **The Cartan decomposition.** For `A = realify U * exp X` in the direct decomposition, the
  compact factor of the reindexed `A` in the model is the reindexed `realify U`, its orthogonal
  polar factor, and the lifted exponential of its symmetric factor is the reindexed `exp X`, its
  positive polar factor.
* **The Cartan automorphism.** The Cartan automorphism of each model is the inverse transpose, and
  for `Sp(2n, ℝ)` it is the reindexed conjugation by `J`.

The reindexed symmetric factor lies in the symmetric part of the Lie algebra of the model by
`Subgroup.reindex_mem_hermitianLieSubmodule_map_reindexGL`: reindexing carries the Hermitian part
of the Lie algebra of a closed subgroup of `GL n 𝕜` into that of the reindexed subgroup.

## Main results

* `TauCeti.FiniteCartanMatrixModel.compactSubgroup_symplectic`,
  `TauCeti.FiniteCartanMatrixModel.compactSubgroup_realifiedGL`: the compact subgroup of each
  model is the reindexed subgroup of orthogonal elements.
* In the namespace `TauCeti.FiniteCartanMatrixModel`,
  `coe_symplectic_cartanHomeomorph_symm_mulEquivGLSymplectic_symm_fst`,
  `symplectic_coverExp_cartanHomeomorph_symm_mulEquivGLSymplectic_symm_snd` and their analogues
  for `TauCeti.FiniteCartanMatrixModel.realifiedGL`: the two factors of the Cartan decomposition of
  each model are the reindexed factors of the direct one.
* `TauCeti.FiniteCartanMatrixModel.coe_symplectic_cartanInvolution`,
  `TauCeti.FiniteCartanMatrixModel.coe_realifiedGL_cartanInvolution`: the Cartan automorphism of
  each model is the inverse transpose.
* `TauCeti.FiniteCartanMatrixModel.symplectic_cartanInvolution_mulEquivGLSymplectic_symm`: for
  `Sp(2n, ℝ)` it is the reindexed conjugation by `J`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17, and Chapter VI, Section 2.
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

variable (n : ℕ)

/-! ### The model of `Sp(2n, ℝ)` -/

/-- An element of the model of `Sp(2n, ℝ)` lies in its compact subgroup exactly when it is
orthogonal. -/
@[simp]
theorem mem_compactSubgroup_symplectic_iff {g : GLSymplecticFin n ℝ} :
    g ∈ (symplectic n).compactSubgroup ↔
      (g : GL (Fin (n + n)) ℝ) ∈ unitarySubgroup (GL (Fin (n + n)) ℝ) := by
  rw [symplectic_def]
  exact mem_compactSubgroup_iff _

/-- **The compact subgroup of the model of `Sp(2n, ℝ)` is the direct maximal compact subgroup**:
under `TauCeti.GLSymplecticFin.mulEquivGLSymplectic`, it is the subgroup of orthogonal symplectic
matrices, the maximal compact subgroup of
`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`. -/
theorem compactSubgroup_symplectic :
    (symplectic n).compactSubgroup =
      ((unitarySubgroup (GL (Fin n ⊕ Fin n) ℝ)).subgroupOf (GLSymplectic (Fin n) ℝ)).map
        (GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm := by
  ext g
  rw [mem_compactSubgroup_symplectic_iff, Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap,
    MonoidHom.coe_ofClass, MulEquiv.symm_symm, Subgroup.mem_subgroupOf,
    GLSymplecticFin.coe_mulEquivGLSymplectic,
    ← Equiv.map_reindexGL_unitarySubgroup finSumFinEquiv ℝ,
    Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_ofClass,
    Equiv.reindexGL_symm]

/-- The Cartan automorphism of the model of `Sp(2n, ℝ)` is the inverse transpose. -/
@[simp]
theorem coe_symplectic_cartanInvolution (g : GLSymplecticFin n ℝ) :
    ((symplectic n).cartanInvolution g : GL (Fin (n + n)) ℝ) =
      (star (g : GL (Fin (n + n)) ℝ))⁻¹ := by
  rw [symplectic_def]
  exact (congrArg Subtype.val (map_cartanInvolution (ofSubgroup _ _ _ _) g)).trans
    (Subgroup.coe_restrictStarInv_apply _ _)

/-- **The Cartan automorphism of the model of `Sp(2n, ℝ)` is conjugation by `J`**: under
`TauCeti.GLSymplecticFin.mulEquivGLSymplectic` it is the inner involution
`TauCeti.GLSymplectic.cartanInvolution`. -/
theorem symplectic_cartanInvolution_mulEquivGLSymplectic_symm (A : GLSymplectic (Fin n) ℝ) :
    (symplectic n).cartanInvolution ((GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm A) =
      (GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm (GLSymplectic.cartanInvolution A) := by
  refine Subtype.ext ?_
  rw [coe_symplectic_cartanInvolution, GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply,
    GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply, GLSymplectic.coe_cartanInvolution,
    Equiv.star_reindexGL, ← map_inv]
  congr 1
  ext : 1
  simp [← star_inv, Matrix.star_eq_conjTranspose]

/-- The direct Cartan decomposition `A = realify U * exp X` of `A ∈ Sp(2n, ℝ)`
(`TauCeti.GLSymplectic.cartanHomeomorph`), reindexed to `Fin (n + n)`: the reindexed `realify U`
is orthogonal, the reindexed `X` lies in the Hermitian part of the Lie algebra of
`TauCeti.GLSymplecticFin n ℝ`, and their product is the reindexed `A`. -/
private theorem symplectic_factorization (A : GLSymplectic (Fin n) ℝ) :
    (((GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm
        (GLSymplectic.ofUnitary ((GLSymplectic.cartanHomeomorph (Fin n)).symm A).1) :
          GLSymplecticFin n ℝ) : GL (Fin (n + n)) ℝ) ∈ unitarySubgroup (GL (Fin (n + n)) ℝ) ∧
    reindex finSumFinEquiv finSumFinEquiv
        (((GLSymplectic.cartanHomeomorph (Fin n)).symm A).2 :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈
      (GLSymplecticFin n ℝ).hermitianLieSubmodule ∧
    ((((GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm A : GLSymplecticFin n ℝ) :
        GL (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      ((((GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm
          (GLSymplectic.ofUnitary ((GLSymplectic.cartanHomeomorph (Fin n)).symm A).1) :
            GLSymplecticFin n ℝ) : GL (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) *
        NormedSpace.exp (reindex finSumFinEquiv finSumFinEquiv
          (((GLSymplectic.cartanHomeomorph (Fin n)).symm A).2 :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  set p := (GLSymplectic.cartanHomeomorph (Fin n)).symm A
  refine ⟨?_, ?_, ?_⟩
  · rw [GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply,
      ← Equiv.map_reindexGL_unitarySubgroup finSumFinEquiv ℝ, GLSymplectic.ofUnitary_apply,
      Subgroup.coe_inclusion]
    exact Subgroup.mem_map_of_mem _
      (Subgroup.mem_inf.1 (unitaryGroupEquivSymplecticInfOrthogonal p.1).property).2
  · exact GLSymplecticFin_eq_map_reindexGL n ℝ ▸
      Subgroup.reindex_mem_hermitianLieSubmodule_map_reindexGL (isClosed_GLSymplectic (Fin n) ℝ)
        (GLSymplectic.mem_hermitianLieSubmodule_iff.2
          ⟨isHermitian_iff_isSelfAdjoint.2 p.2.val.property, p.2.property⟩)
  · have hA : ((A : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
        (p.1 : Matrix (Fin n) (Fin n) ℂ).realify *
          NormedSpace.exp (p.2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
      rw [← GLSymplectic.val_cartanHomeomorph_apply, Homeomorph.apply_symm_apply]
    rw [GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply,
      GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply, Equiv.coe_reindexGL,
      Equiv.coe_reindexGL, hA, GLSymplectic.coe_ofUnitary, exp_reindex, reindex_apply,
      submatrix_mul_equiv]

/-- **The compact factor of the Cartan decomposition of the model of `Sp(2n, ℝ)`**: under
`TauCeti.GLSymplecticFin.mulEquivGLSymplectic`, it is the realification of the unitary factor of
the direct Cartan decomposition `TauCeti.GLSymplectic.cartanHomeomorph`, the orthogonal polar
factor. -/
theorem coe_symplectic_cartanHomeomorph_symm_mulEquivGLSymplectic_symm_fst
    (A : GLSymplectic (Fin n) ℝ) :
    (((symplectic n).cartanHomeomorph.symm
        ((GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm A)).1 : GLSymplecticFin n ℝ) =
      (GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm
        (GLSymplectic.ofUnitary ((GLSymplectic.cartanHomeomorph (Fin n)).symm A).1) := by
  obtain ⟨hu, hX, hA⟩ := symplectic_factorization n A
  rw [symplectic_def, ofSubgroup_cartanHomeomorph_symm_eq _ _ _ hu hX hA]

/-- **The symmetric factor of the Cartan decomposition of the model of `Sp(2n, ℝ)`**: its lifted
exponential is, under `TauCeti.GLSymplecticFin.mulEquivGLSymplectic`, the exponential of the
symmetric factor of the direct Cartan decomposition `TauCeti.GLSymplectic.cartanHomeomorph`, the
positive polar factor. -/
theorem symplectic_coverExp_cartanHomeomorph_symm_mulEquivGLSymplectic_symm_snd
    (A : GLSymplectic (Fin n) ℝ) :
    (symplectic n).coverExp ((symplectic n).cartanHomeomorph.symm
        ((GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm A)).2 =
      (GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm
        (GLSymplectic.cartanHomeomorph (Fin n)
          (1, ((GLSymplectic.cartanHomeomorph (Fin n)).symm A).2)) := by
  obtain ⟨hu, hX, hA⟩ := symplectic_factorization n A
  rw [symplectic_def, ofSubgroup_cartanHomeomorph_symm_eq _ _ _ hu hX hA]
  refine Subtype.ext (Units.ext ((val_ofSubgroup_coverExp _ _ _ hX).trans ?_))
  rw [GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply, Equiv.coe_reindexGL,
    GLSymplectic.val_cartanHomeomorph_apply, exp_reindex, reindex_apply]
  simp

/-! ### The model of the realified `GL(n, ℂ)` -/

/-- An element of the model of the realified `GL(n, ℂ)` lies in its compact subgroup exactly when
it is orthogonal. -/
@[simp]
theorem mem_compactSubgroup_realifiedGL_iff {g : realifyRangeFin n} :
    g ∈ (realifiedGL n).compactSubgroup ↔
      (g : GL (Fin (n + n)) ℝ) ∈ unitarySubgroup (GL (Fin (n + n)) ℝ) := by
  rw [realifiedGL_def]
  exact mem_compactSubgroup_iff _

/-- **The compact subgroup of the model of the realified `GL(n, ℂ)`**: under
`TauCeti.realifyRangeFinMulEquiv`, it is the subgroup of orthogonal elements of the realified
`GL(n, ℂ)`, the realified `U(n)`. -/
theorem compactSubgroup_realifiedGL :
    (realifiedGL n).compactSubgroup =
      ((unitarySubgroup (GL (Fin n ⊕ Fin n) ℝ)).subgroupOf (realify (Fin n) ℂ).range).map
        (realifyRangeFinMulEquiv n).symm := by
  ext g
  rw [mem_compactSubgroup_realifiedGL_iff, Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap,
    MonoidHom.coe_ofClass, MulEquiv.symm_symm, Subgroup.mem_subgroupOf,
    coe_realifyRangeFinMulEquiv, ← Equiv.map_reindexGL_unitarySubgroup finSumFinEquiv ℝ,
    Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_ofClass,
    Equiv.reindexGL_symm]

/-- The Cartan automorphism of the model of the realified `GL(n, ℂ)` is the inverse transpose. -/
@[simp]
theorem coe_realifiedGL_cartanInvolution (g : realifyRangeFin n) :
    ((realifiedGL n).cartanInvolution g : GL (Fin (n + n)) ℝ) =
      (star (g : GL (Fin (n + n)) ℝ))⁻¹ := by
  rw [realifiedGL_def]
  exact (congrArg Subtype.val (map_cartanInvolution (ofSubgroup _ _ _ _) g)).trans
    (Subgroup.coe_restrictStarInv_apply _ _)

/-- The direct Cartan decomposition `A = realify U * exp X` of `A` in the realified `GL(n, ℂ)`
(`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`), reindexed to `Fin (n + n)`: the reindexed
`realify U` is orthogonal, the reindexed `X` lies in the Hermitian part of the Lie algebra of
`TauCeti.realifyRangeFin n`, and their product is the reindexed `A`. -/
private theorem realifiedGL_factorization (A : (realify (Fin n) ℂ).range) :
    (((realifyRangeFinMulEquiv n).symm
        ⟨realify (Fin n) ℂ (Unitary.toUnits ((realifyCartanHomeomorph (Fin n)).symm A).1),
          MonoidHom.mem_range.2 ⟨_, rfl⟩⟩ : realifyRangeFin n) : GL (Fin (n + n)) ℝ) ∈
        unitarySubgroup (GL (Fin (n + n)) ℝ) ∧
    reindex finSumFinEquiv finSumFinEquiv
        (((realifyCartanHomeomorph (Fin n)).symm A).2 :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈
      (realifyRangeFin n).hermitianLieSubmodule ∧
    ((((realifyRangeFinMulEquiv n).symm A : realifyRangeFin n) : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      ((((realifyRangeFinMulEquiv n).symm
          ⟨realify (Fin n) ℂ (Unitary.toUnits ((realifyCartanHomeomorph (Fin n)).symm A).1),
            MonoidHom.mem_range.2 ⟨_, rfl⟩⟩ : realifyRangeFin n) : GL (Fin (n + n)) ℝ) :
          Matrix (Fin (n + n)) (Fin (n + n)) ℝ) *
        NormedSpace.exp (reindex finSumFinEquiv finSumFinEquiv
          (((realifyCartanHomeomorph (Fin n)).symm A).2 :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  set p := (realifyCartanHomeomorph (Fin n)).symm A
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_realifyRangeFinMulEquiv_symm_apply,
      ← Equiv.map_reindexGL_unitarySubgroup finSumFinEquiv ℝ]
    have hU : realify (Fin n) ℂ (Unitary.toUnits p.1) ∈
        unitarySubgroup (GL (Fin n ⊕ Fin n) ℝ) ⊓ (realify (Fin n) ℂ).range :=
      (unitarySubgroup_inf_range_realify (n := Fin n) (𝕜 := ℂ)).symm ▸ Subgroup.mem_map_of_mem _
        (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (by simp))
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_inf.1 hU).1
  · exact (realifyRangeFin_def n).symm ▸
      Subgroup.reindex_mem_hermitianLieSubmodule_map_reindexGL (isClosed_range_realify (Fin n) ℂ)
        (mem_hermitianLieSubmodule_range_realify_iff.2
          ⟨isHermitian_iff_isSelfAdjoint.2 p.2.val.property, p.2.property⟩)
  · have hA : ((A : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
        (p.1 : Matrix (Fin n) (Fin n) ℂ).realify *
          NormedSpace.exp (p.2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
      rw [← val_realifyCartanHomeomorph_apply, Homeomorph.apply_symm_apply]
    rw [coe_realifyRangeFinMulEquiv_symm_apply, coe_realifyRangeFinMulEquiv_symm_apply,
      Equiv.coe_reindexGL, Equiv.coe_reindexGL, hA, coe_realify, Unitary.val_toUnits_apply,
      exp_reindex, reindex_apply, submatrix_mul_equiv]

/-- **The compact factor of the Cartan decomposition of the model of the realified `GL(n, ℂ)`**:
under `TauCeti.realifyRangeFinMulEquiv`, it is the realification of the unitary factor of the
direct Cartan decomposition `Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, the orthogonal
polar factor. -/
theorem coe_realifiedGL_cartanHomeomorph_symm_realifyRangeFinMulEquiv_symm_fst
    (A : (realify (Fin n) ℂ).range) :
    (((realifiedGL n).cartanHomeomorph.symm ((realifyRangeFinMulEquiv n).symm A)).1 :
        realifyRangeFin n) =
      (realifyRangeFinMulEquiv n).symm
        ⟨realify (Fin n) ℂ (Unitary.toUnits ((realifyCartanHomeomorph (Fin n)).symm A).1),
          MonoidHom.mem_range.2 ⟨_, rfl⟩⟩ := by
  obtain ⟨hu, hX, hA⟩ := realifiedGL_factorization n A
  rw [realifiedGL_def, ofSubgroup_cartanHomeomorph_symm_eq _ _ _ hu hX hA]

/-- **The symmetric factor of the Cartan decomposition of the model of the realified
`GL(n, ℂ)`**: its lifted exponential is, under `TauCeti.realifyRangeFinMulEquiv`, the exponential
of the symmetric factor of the direct Cartan decomposition
`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, the positive polar factor. -/
theorem realifiedGL_coverExp_cartanHomeomorph_symm_realifyRangeFinMulEquiv_symm_snd
    (A : (realify (Fin n) ℂ).range) :
    (realifiedGL n).coverExp
        ((realifiedGL n).cartanHomeomorph.symm ((realifyRangeFinMulEquiv n).symm A)).2 =
      (realifyRangeFinMulEquiv n).symm
        (realifyCartanHomeomorph (Fin n) (1, ((realifyCartanHomeomorph (Fin n)).symm A).2)) := by
  obtain ⟨hu, hX, hA⟩ := realifiedGL_factorization n A
  rw [realifiedGL_def, ofSubgroup_cartanHomeomorph_symm_eq _ _ _ hu hX hA]
  refine Subtype.ext (Units.ext ((val_ofSubgroup_coverExp _ _ _ hX).trans ?_))
  rw [coe_realifyRangeFinMulEquiv_symm_apply, Equiv.coe_reindexGL,
    val_realifyCartanHomeomorph_apply, exp_reindex, reindex_apply]
  simp

end TauCeti.FiniteCartanMatrixModel
