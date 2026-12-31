/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Archimedean points as a closed matrix group

At an infinite place, use the isometric embedding of the completion into
the complex numbers. A closed immersion into a general linear group gives
a closed embedding of the local points into the invertible complex matrices.
Identifying the group with this closed subgroup lets us use its Lie group structure
at both real and complex places. It also shows that every compact subgroup of the local points is
contained in a maximal compact one.
-/

public section

noncomputable section

open NumberField Matrix Topology
open scoped MatrixGroups

namespace TauCeti.GeneralLinear.ClosedImmersion

open InfinitePlace.Completion

section Bialgebra

variable {K H : Type*} [Field K] [Semiring H] [Bialgebra K H]
  (e : ClosedImmersion K H) (w : InfinitePlace K)

/-- The matrix of a local point, using the chosen embedding of the completion. -/
def complexMatrix :
    WithConv (H →ₐ[K] w.Completion) →* GL (Fin e.dim) ℂ :=
  (GeneralLinearGroup.map (extensionEmbedding w)).comp (e.onPoints w.Completion)

/-- The complex matrix is obtained by applying the chosen embedding to the entries
of the matrix over the completion. -/
theorem complexMatrix_eq_map_onPoints (x : WithConv (H →ₐ[K] w.Completion)) :
    e.complexMatrix w x =
      GeneralLinearGroup.map (extensionEmbedding w) (e.onPoints w.Completion x) :=
  (rfl)

@[simp]
theorem complexMatrix_apply (x : WithConv (H →ₐ[K] w.Completion)) (i j : Fin e.dim) :
    (e.complexMatrix w x).val i j = extensionEmbedding w ((e.onPoints w.Completion x).val i j) :=
  (rfl)

/-- The local points have their given topology as a closed subgroup of GLₙ(ℂ). -/
theorem isClosedEmbedding_complexMatrix : IsClosedEmbedding (e.complexMatrix w) :=
  (isometry_extensionEmbedding w).isClosedEmbedding.generalLinearGroup_map.comp
    (e.isClosedEmbedding_onPoints w.Completion)

end Bialgebra

variable {K H : Type*} [Field K] [Semiring H] [HopfAlgebra K H]
  (e : ClosedImmersion K H) (w : InfinitePlace K)

/-- The topological group isomorphism with the closed image. -/
def complexMatrixEquivRange :
    WithConv (H →ₐ[K] w.Completion) ≃ₜ* (e.complexMatrix w).range :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨e.complexMatrix w, (e.isClosedEmbedding_complexMatrix w).continuous⟩
    (e.isClosedEmbedding_complexMatrix w).isEmbedding

@[simp]
theorem coe_complexMatrixEquivRange_apply (x : WithConv (H →ₐ[K] w.Completion)) :
    (e.complexMatrixEquivRange w x : GL (Fin e.dim) ℂ) = e.complexMatrix w x := by
  rw [complexMatrixEquivRange, ContinuousMonoidHom.equivRangeOfIsEmbedding_apply]
  rfl

@[simp]
theorem complexMatrix_complexMatrixEquivRange_symm_apply (x : (e.complexMatrix w).range) :
    e.complexMatrix w ((e.complexMatrixEquivRange w).symm x) = x.val := by
  rw [← e.coe_complexMatrixEquivRange_apply, ContinuousMulEquiv.apply_symm_apply]

end TauCeti.GeneralLinear.ClosedImmersion

namespace TauCeti.AdelicPoints

/-- **Every compact subgroup of `G(K_w)` is contained in a maximal compact subgroup**, for an affine
group `G = Spec H` of finite type over `K` and an infinite place `w`. -/
theorem exists_le_maximal_isCompact_infiniteLocalPoints {K : Type*} [Field K] {H : Type*}
    [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H] (w : InfinitePlace K)
    {P : Subgroup (WithConv (H →ₐ[K] w.Completion))}
    (hP : IsCompact (P : Set (WithConv (H →ₐ[K] w.Completion)))) :
    ∃ L, P ≤ L ∧ Maximal (fun L : Subgroup (WithConv (H →ₐ[K] w.Completion)) ↦
      IsCompact (L : Set (WithConv (H →ₐ[K] w.Completion)))) L := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion K H))
  exact MonoidHom.exists_le_maximal_isCompact _ (e.isClosedEmbedding_complexMatrix w).isProperMap hP

end TauCeti.AdelicPoints
