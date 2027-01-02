/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Pushforward
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.Sites.Big.TorsorPushforward
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify

/-!
# Torsors under the Weil restriction of a group scheme along a finite étale morphism

Let `f : Y ⟶ X` be a finite étale morphism of schemes and `G'` a group scheme affine over `Y`. A
group scheme `G` over `X` is the Weil restriction of `G'` along `f` if its sheaf of points is the
direct image of that of `G'`, that is, if `G(T) ≅ G'(T ×_X Y)` naturally in `T`. If `G` is also
affine over `X`, this file shows that the fppf `G'`-torsors over `Y` are equivalent to the fppf
`G`-torsors over `X`. A `G'`-torsor `P'` corresponds to the `G`-torsor `P` with
`P(T) ≅ P'(T ×_X Y)`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.weilRestrictionTorsorEquivalence`: the equivalence of categories.
* `AlgebraicGeometry.Scheme.Hom.weilRestrictionTorsorEquivalenceCompToTorsorFunctorIso`: on sheaves
  of points, it is the direct image along `f`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Etale f] {G : Grp (Over X)}
  {G' : Grp (Over Y)} [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]
  (α : (f.bigPushforward Scheme.fppfTopology GrpCat.{u}).obj
    ((Scheme.fppfTopology.over Y).uliftYonedaGrp.{u}.obj G') ≅
      (Scheme.fppfTopology.over X).uliftYonedaGrp.{u}.obj G)

/-- **Torsors under a Weil restriction.** Let `f : Y ⟶ X` be finite étale, let `G'` be a group
scheme affine over `Y`, and let the group scheme `G`, affine over `X`, be the Weil restriction of
`G'` along `f`, through the isomorphism `α` from the direct image of the sheaf of points of `G'` to
the sheaf of points of `G`. Then the fppf `G'`-torsors over `Y` are equivalent to the fppf
`G`-torsors over `X`. -/
noncomputable def weilRestrictionTorsorEquivalence :
    ((Scheme.fppfTopology.over Y).torsorProperty G').FullSubcategory ≌
      ((Scheme.fppfTopology.over X).torsorProperty G).FullSubcategory :=
  ((((Scheme.fppfTopology.over Y).toTorsorFunctor.{u} G').asEquivalence.trans
    (f.torsorPushforwardEquivalence Scheme.fppfTopology _)).trans (Sheaf.Torsor.congr α)).trans
      ((Scheme.fppfTopology.over X).toTorsorFunctor.{u} G).asEquivalence.symm

/-- The torsor of points of the `G`-torsor attached to a `G'`-torsor `P'` is the direct image of the
torsor of points of `P'`, on which `G` acts through `α`. -/
noncomputable def weilRestrictionTorsorEquivalenceCompToTorsorFunctorIso :
    (f.weilRestrictionTorsorEquivalence α).functor ⋙
        (Scheme.fppfTopology.over X).toTorsorFunctor.{u} G ≅
      (Scheme.fppfTopology.over Y).toTorsorFunctor.{u} G' ⋙
        f.torsorPushforward Scheme.fppfTopology _ ⋙ Sheaf.Torsor.ofIsoFunctor α :=
  -- The body of `torsorPushforwardEquivalence` is not exposed, so its functor is rewritten by
  -- `torsorPushforwardEquivalence_functor` rather than unfolded.
  have h : (f.weilRestrictionTorsorEquivalence α).functor =
      ((Scheme.fppfTopology.over Y).toTorsorFunctor.{u} G' ⋙
        f.torsorPushforward Scheme.fppfTopology _ ⋙ Sheaf.Torsor.ofIsoFunctor α) ⋙
          ((Scheme.fppfTopology.over X).toTorsorFunctor.{u} G).asEquivalence.inverse := by
    simp only [weilRestrictionTorsorEquivalence, Equivalence.trans_functor, Functor.assoc,
      torsorPushforwardEquivalence_functor, Sheaf.Torsor.congr_functor, Equivalence.symm_functor,
      Functor.asEquivalence_functor]
  Functor.isoWhiskerRight (eqToIso h) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((Scheme.fppfTopology.over X).toTorsorFunctor.{u} G).asEquivalence.counitIso ≪≫
        Functor.rightUnitor _

end AlgebraicGeometry.Scheme.Hom
