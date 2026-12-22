/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor

/-!
# The Lie algebra isomorphism of an isomorphism of Lie groups

An isomorphism `e : G ≃ₜ* G'` of topological groups between finite-dimensional real Lie groups is
smooth in both directions, so its Lie map is an isomorphism of Lie algebras, with inverse the Lie
map of `e.symm`.

## Main definitions and results

* `ContinuousMulEquiv.lieEquiv`: the isomorphism `Lie(G) ≃ₗ⁅ℝ⁆ Lie(G')` induced by `e`.
* `ContinuousMulEquiv.map_lieExp`: `e (exp X) = exp (de X)`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContinuousMulEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [LieGroup I ∞ G] [LieGroup I' ∞ G']

variable (I I') in
/-- The isomorphism of Lie algebras induced by an isomorphism of topological groups between
finite-dimensional real Lie groups. -/
def lieEquiv (e : G ≃ₜ* G') : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I' G' where
  __ := ContinuousMonoidHom.lieMap (I := I) (I' := I') (ContinuousMonoidHom.ofClass e)
  invFun := ContinuousMonoidHom.lieMap (I := I') (I' := I) (ContinuousMonoidHom.ofClass e.symm)
  left_inv X := by
    have h : (ContinuousMonoidHom.ofClass e.symm).comp (ContinuousMonoidHom.ofClass e) =
        ContinuousMonoidHom.id G :=
      ContinuousMonoidHom.ext fun g ↦ e.symm_apply_apply g
    have := LieHom.congr_fun (ContinuousMonoidHom.lieMap_comp (I := I) (I' := I') (I'' := I)
      (ContinuousMonoidHom.ofClass e) (ContinuousMonoidHom.ofClass e.symm)) X
    rw [h, ContinuousMonoidHom.lieMap_id] at this
    exact this.symm
  right_inv X := by
    have h : (ContinuousMonoidHom.ofClass e).comp (ContinuousMonoidHom.ofClass e.symm) =
        ContinuousMonoidHom.id G' :=
      ContinuousMonoidHom.ext fun g ↦ e.apply_symm_apply g
    have := LieHom.congr_fun (ContinuousMonoidHom.lieMap_comp (I := I') (I' := I) (I'' := I')
      (ContinuousMonoidHom.ofClass e.symm) (ContinuousMonoidHom.ofClass e)) X
    rw [h, ContinuousMonoidHom.lieMap_id] at this
    exact this.symm

/-- The Lie algebra isomorphism of `e` is its Lie map. -/
theorem lieEquiv_apply (e : G ≃ₜ* G') (X : LeftInvariantDerivation I G) :
    e.lieEquiv I I' X =
      ContinuousMonoidHom.lieMap (I := I) (I' := I') (ContinuousMonoidHom.ofClass e) X :=
  (rfl)

/-- The inverse of the Lie algebra isomorphism of `e` is that of `e.symm`. -/
@[simp]
theorem lieEquiv_symm (e : G ≃ₜ* G') : (e.lieEquiv I I').symm = e.symm.lieEquiv I' I :=
  LieEquiv.ext fun _ ↦ rfl

/-- An isomorphism of Lie groups intertwines the exponentials through its Lie algebra
isomorphism. -/
theorem map_lieExp [T2Space G] [BoundarylessManifold I G] [T2Space G']
    [BoundarylessManifold I' G'] (e : G ≃ₜ* G') (X : LeftInvariantDerivation I G) :
    e (lieExp X) = lieExp (e.lieEquiv I I' X) :=
  ContinuousMonoidHom.map_lieExp (I := I) (I' := I') (ContinuousMonoidHom.ofClass e) X

end ContinuousMulEquiv
