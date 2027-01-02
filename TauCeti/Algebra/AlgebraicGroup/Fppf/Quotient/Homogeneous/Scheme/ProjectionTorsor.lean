/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Torsor
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.InvariantAction
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.InvariantMorphism

/-!
# The projection onto a represented homogeneous quotient is a torsor

Let `G` be an affine group scheme over a commutative ring `R`, let `N` be a closed subgroup, and
let `X` be a scheme over `R` representing the fppf quotient sheaf `G/N`. The projection `G ⟶ X`
generates an fppf covering sieve
(`CommHopfAlgCat.generate_singleton_representedQuotientProjection_left_mem_fppfTopology`), and
makes `G` a torsor over `X` under the base change of `N`
(`CommHopfAlgCat.isTorsor_representedQuotientProjection`) for every topology finer than or equal to
the fppf topology, such as the fpqc topology. A point `n` of `N` acts on the left by `g ↦ g * n⁻¹`
(`CommHopfAlgCat.representedQuotientTorsorModObj`). For any other topology, `G` is a torsor exactly
when the projection generates a covering sieve
(`CommHopfAlgCat.isTorsor_representedQuotientProjection_iff`).

No flatness or finiteness of `N` is assumed. By descent of properties along the torsor, the
projection is always affine, and it is flat, locally of finite presentation or smooth when `N` is
so over `R`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, §§5.5 and 5.7, for
  the isomorphism `G × N ≅ G ×_{G/N} G` and for flatness and affineness of the projection.
* J. S. Milne, *Algebraic Groups* (2022), Definition 2.66 and Example 2.68 for torsors, and
  Proposition 2.69 for the properties a torsor inherits from its group.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)
  {X : Over (Spec (CommRingCat.of R))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

/-- The left action of `N` on `G` over the ground ring by right translation, `n • g = g * n⁻¹`. -/
@[instance_reducible]
private def translationAction :
    ModObj (quotientSpec H I).X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) :=
  -- `G` is a group object as `(hopfSpec _).obj (op H)`, whose underlying object is `Spec H` over
  -- `Spec R` by definition.
  letI := TauCeti.ModObj.rightRegular ((hopfSpec (CommRingCat.of R)).obj (op H)).X
  Mod.scalarRestriction (quotientSpecι H I).hom.hom ((hopfSpec (CommRingCat.of R)).obj (op H)).X

private theorem translationAction_smul :
    letI := translationAction H I
    γ[(quotientSpec H I).X,(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] =
      snd _ _ * (fst _ _ ≫ (Spec.map
        (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R)))⁻¹ := by
  rw [← quotientSpecι_hom_hom]
  exact TauCeti.ModObj.scalarRestriction_rightRegular_smul (quotientSpecι H I).hom.hom

private theorem translationAction_smul_apply {T : Over (Spec (CommRingCat.of R))}
    (n : T ⟶ (quotientSpec H I).X)
    (g : T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) :
    letI := translationAction H I
    n • g = g * (n ≫ (Spec.map
      (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
      (Spec (CommRingCat.of R)))⁻¹ := by
  let := translationAction H I
  let := TauCeti.ModObj.rightRegular ((hopfSpec (CommRingCat.of R)).obj (op H)).X
  rw [← quotientSpecι_hom_hom]
  exact TauCeti.ModObj.smul_scalarRestriction_rightRegular (quotientSpecι H I).hom.hom n g

/-- The kernel pair of the quotient projection is `N × G`, with maps `(n, g) ↦ g * n⁻¹` and
`(n, g) ↦ g`. -/
private theorem isPullback_translationAction :
    letI := translationAction H I
    IsPullback
      γ[(quotientSpec H I).X,(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))]
      (snd _ _) (representedQuotientProjection H I e) (representedQuotientProjection H I e) := by
  rw [translationAction_smul]
  exact (isPullback_mul_inv_iff_isKernelPair_rightTranslationAlong _ _).2
    (isPullback_representedQuotientTorsor H I e)

/-- Let `X` represent the fppf quotient `G/N`. The base change of `N` to `X` acts on `G` over `X`
from the left by right translation, `n • g = g * n⁻¹`
(`CommHopfAlgCat.representedQuotientTorsorModObj_smul_left`). -/
@[instance_reducible]
def representedQuotientTorsorModObj :
    ModObj ((Over.pullback X.hom).mapGrp.obj (quotientSpec H I)).X
      (Over.mk (representedQuotientProjection H I e).left) :=
  letI := translationAction H I
  Over.modObjMkLeft (representedQuotientProjection H I e) (isPullback_translationAction H I e).w

/-- On test points over `X`, the action of the subgroup takes `(n, g)` to `g * n⁻¹`, with both
points viewed in `G` over the ground ring. -/
@[simp]
theorem representedQuotientTorsorModObj_smul_left {T : Over X.left}
    (n : T ⟶ ((Over.pullback X.hom).mapGrp.obj (quotientSpec H I)).X)
    (g : T ⟶ Over.mk (representedQuotientProjection H I e).left) :
    letI := representedQuotientTorsorModObj H I e
    (n • g).left =
      (((Over.map X.hom).map g ≫ (Over.mapMkIso (representedQuotientProjection H I e).left
          (Over.w (representedQuotientProjection H I e))).hom) *
        (((Over.mapPullbackAdj X.hom).homEquiv T (quotientSpec H I).X).symm n ≫
          (Spec.map (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of R)))⁻¹).left := by
  let := translationAction H I
  -- `representedQuotientTorsorModObj H I e` is `Over.modObjMkLeft` by definition. Here `n` is a
  -- point of `((Over.pullback X.hom).mapGrp.obj (quotientSpec H I)).X`, and
  -- `modObjMkLeft_smul_left` is about points of `(Over.pullback X.hom).obj (quotientSpec H I).X`.
  -- The two agree by definition (`Functor.mapGrp_obj_X`), but not syntactically, so `rw` does not
  -- find the action.
  refine (Over.modObjMkLeft_smul_left _ (isPullback_translationAction H I e).w n g).trans ?_
  exact congrArg Over.Hom.left (translationAction_smul_apply H I _ _)

/-- Let `X` represent the fppf quotient `G/N`. For any topology `J`, `G` over `X` is a torsor under
the base change of `N` if and only if the projection generates a `J`-covering sieve. -/
theorem isTorsor_representedQuotientProjection_iff {J : GrothendieckTopology Scheme.{u}} :
    letI := representedQuotientTorsorModObj H I e
    (J.over X.left).IsTorsor ((Over.pullback X.hom).mapGrp.obj (quotientSpec H I))
        (Over.mk (representedQuotientProjection H I e).left) ↔
      Sieve.generate (Presieve.singleton (representedQuotientProjection H I e).left) ∈ J X.left :=
  letI := translationAction H I
  (J.isTorsor_modObjMkLeft_iff _ _).trans (and_iff_right (isPullback_translationAction H I e))

/-- **`G` is a torsor over `G/N`.** If `X` represents the fppf quotient `G/N`, then `G` over `X` is
a torsor under the base change of `N` for every topology `J` containing the fppf topology. Take
`le_rfl` for the fppf topology and `Scheme.fppfTopology_le_fpqcTopology` for the fpqc topology. -/
theorem isTorsor_representedQuotientProjection {J : GrothendieckTopology Scheme.{u}}
    (hJ : Scheme.fppfTopology ≤ J) :
    letI := representedQuotientTorsorModObj H I e
    (J.over X.left).IsTorsor ((Over.pullback X.hom).mapGrp.obj (quotientSpec H I))
      (Over.mk (representedQuotientProjection H I e).left) :=
  (isTorsor_representedQuotientProjection_iff H I e).2
    (hJ _ (generate_singleton_representedQuotientProjection_left_mem_fppfTopology H I e))

/-- The projection onto a represented quotient of an affine group scheme by a closed subgroup is
affine. -/
instance isAffineHom_representedQuotientProjection_left :
    IsAffineHom (representedQuotientProjection H I e).left :=
  letI := representedQuotientTorsorModObj H I e
  GroupScheme.isAffineHom_of_isTorsor Scheme.fppfTopology_le_fpqcTopology
    (isTorsor_representedQuotientProjection H I e le_rfl)

/-- The projection onto the represented quotient by a flat closed subgroup is flat. -/
instance flat_representedQuotientProjection_left [Flat (quotientSpec H I).X.hom] :
    Flat (representedQuotientProjection H I e).left :=
  letI := representedQuotientTorsorModObj H I e
  GroupScheme.flat_of_isTorsor Scheme.fppfTopology_le_fpqcTopology
    (isTorsor_representedQuotientProjection H I e le_rfl)

/-- The projection onto the represented quotient by a closed subgroup locally of finite presentation
is locally of finite presentation. -/
instance locallyOfFinitePresentation_representedQuotientProjection_left
    [LocallyOfFinitePresentation (quotientSpec H I).X.hom] :
    LocallyOfFinitePresentation (representedQuotientProjection H I e).left :=
  letI := representedQuotientTorsorModObj H I e
  GroupScheme.locallyOfFinitePresentation_of_isTorsor Scheme.fppfTopology_le_fpqcTopology
    (isTorsor_representedQuotientProjection H I e le_rfl)

/-- The projection onto the represented quotient by a smooth closed subgroup is smooth. -/
instance smooth_representedQuotientProjection_left [Smooth (quotientSpec H I).X.hom] :
    Smooth (representedQuotientProjection H I e).left :=
  letI := representedQuotientTorsorModObj H I e
  GroupScheme.smooth_of_isTorsor Scheme.fppfTopology_le_fpqcTopology
    (isTorsor_representedQuotientProjection H I e le_rfl)

end

end CommHopfAlgCat
