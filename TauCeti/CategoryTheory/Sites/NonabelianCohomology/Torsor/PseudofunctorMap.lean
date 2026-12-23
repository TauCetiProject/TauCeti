/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Map
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison

/-!
# The map of stacks of torsors induced by a homomorphism of sheaves of groups

Let `(C, J)` be a site and, for a sheaf of groups `G` on it, `torsorPseudofunctor G` the
pseudofunctor `U ↦ Torsor (G.over U)` of torsors on the slice sites. A homomorphism `φ : B ⟶ D` of
sheaves of groups gives the strong transformation `CategoryTheory.Sheaf.torsorPseudofunctorMap φ`
from `torsorPseudofunctor B` to `torsorPseudofunctor D`. Its component over `U` is the extension of
the structure group `Torsor.mapFunctor` along the restriction of `φ` to the slice site over `U`, and
its naturality isomorphisms are the comparisons `Torsor.mapRestrictCanonicalIso` of extension of the
structure group with restriction. Its component over `U` is an equivalence when the restriction of
`φ` to the slice site over `U` is an isomorphism.

The 2-fibre product of this strong transformation with the section
`CategoryTheory.Sheaf.Torsor.toTorsorPseudofunctor P` given by a `D`-torsor `P` is the stack of
lifts of `P` along `φ`
(`TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Pseudofunctor`).

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre III, §1.3 (extension of the structure group
  of torsors) and Chapitre IV, §2.5 (the gerbe of liftings).
-/

public noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D)

namespace Torsor

variable {U V W : C}
  [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify (J.over V) (Type w)] [(J.over V).WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify (J.over W) (Type w)] [(J.over W).WEqualsLocallyBijective (Type w)]

/-- Extension of the structure group along the restrictions of `φ : B ⟶ D` to the slice sites
commutes with the restriction of torsors along `a : V ⟶ U`, by the comparisons
`Torsor.mapRestrictCanonicalIso`. -/
def overMapPullbackCompMapFunctorIso (a : V ⟶ U) :
    overMapPullback a ⋙ mapFunctor ((J.overPullback GrpCat.{w} V).map φ) ≅
      mapFunctor ((J.overPullback GrpCat.{w} U).map φ) ⋙ overMapPullback a :=
  NatIso.ofComponents
    (fun Q ↦ Q.mapRestrictCanonicalIso (Over.map a) ((J.overPullback GrpCat.{w} U).map φ))
    (fun f ↦ mapRestrictCanonicalIso_hom_naturality _ _ _ f)

/-- The components of `overMapPullbackCompMapFunctorIso` are the comparisons
`Torsor.mapRestrictCanonicalIso`. -/
@[simp]
lemma overMapPullbackCompMapFunctorIso_hom_app (a : V ⟶ U) (Q : Torsor (B.over U)) :
    (overMapPullbackCompMapFunctorIso φ a).hom.app Q =
      (Q.mapRestrictCanonicalIso (Over.map a) ((J.overPullback GrpCat.{w} U).map φ)).hom :=
  (rfl)

/-- The components of the inverse of `overMapPullbackCompMapFunctorIso` are the inverses of the
comparisons `Torsor.mapRestrictCanonicalIso`. -/
@[simp]
lemma overMapPullbackCompMapFunctorIso_inv_app (a : V ⟶ U) (Q : Torsor (B.over U)) :
    (overMapPullbackCompMapFunctorIso φ a).inv.app Q =
      (Q.mapRestrictCanonicalIso (Over.map a) ((J.overPullback GrpCat.{w} U).map φ)).inv :=
  (rfl)

/-- The comparison `overMapPullbackCompMapFunctorIso` along an identity is compatible with the
unit isomorphisms `Torsor.overMapPullbackId`. -/
lemma overMapPullbackCompMapFunctorIso_hom_app_comp_overMapPullbackId
    (Q : Torsor (B.over U)) :
    (overMapPullbackCompMapFunctorIso φ (𝟙 U)).hom.app Q ≫
        (overMapPullbackId D U).hom.app ((mapFunctor ((J.overPullback GrpCat.{w} U).map φ)).obj Q) =
      (mapFunctor ((J.overPullback GrpCat.{w} U).map φ)).map
        ((overMapPullbackId B U).hom.app Q) := by
  -- Both sides are determined by their composites with the universal map of the restriction of
  -- `Q`, which are the restriction of the universal map of `Q` followed by the unit isomorphism of
  -- sheaves on the slices.
  apply map_hom_ext
  refine Eq.trans ?_ (toMap_mapFunctor_map _ _).symm
  refine (toMap_mapRestrictCanonicalIso_hom_assoc (Over.map (𝟙 U)) Q _ _).trans ?_
  rw [overMapPullbackId_hom_app_hom, overMapPullbackId_hom_app_hom]
  exact (J.overMapPullbackId (Type w) U).hom.naturality _

/-- The comparisons `overMapPullbackCompMapFunctorIso` along `a`, `b` and `b ≫ a` are compatible
with the composition isomorphisms `Torsor.overMapPullbackCompSymm`. -/
lemma overMapPullbackCompMapFunctorIso_hom_app_comp_overMapPullbackCompSymm
    (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) (Q : Torsor (B.over U)) :
    (overMapPullbackCompMapFunctorIso φ ab).hom.app Q ≫
        (overMapPullbackCompSymm D a b ab h).hom.app
          ((mapFunctor ((J.overPullback GrpCat.{w} U).map φ)).obj Q) =
      (mapFunctor ((J.overPullback GrpCat.{w} W).map φ)).map
          ((overMapPullbackCompSymm B a b ab h).hom.app Q) ≫
        (overMapPullbackCompMapFunctorIso φ b).hom.app ((overMapPullback a).obj Q) ≫
          (overMapPullback b).map ((overMapPullbackCompMapFunctorIso φ a).hom.app Q) := by
  -- Both sides are determined by their composites with the universal map of the restriction of
  -- `Q` along `ab`. On the left this is the restriction of the universal map of `Q` along `ab`
  -- followed by the composition isomorphism of sheaves on the slices. On the right, the
  -- generator formulas of the three comparisons turn it into the composition isomorphism followed
  -- by the iterated restriction of the universal map of `Q`. The two agree by naturality of the
  -- composition isomorphism. The torsors involved are only definitionally equal (restricted and
  -- extended torsors in two orders), so the generator formulas are applied by unification.
  apply map_hom_ext
  refine (toMap_mapRestrictCanonicalIso_hom_assoc (Over.map ab) Q _ _).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (toMap_mapFunctor_map _ _)).trans (Category.assoc _ _ _))).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (toMap_mapRestrictCanonicalIso_hom_assoc (Over.map b) ((overMapPullback a).obj Q) _ _)).symm
  rw [overMapPullback_map_hom]
  refine Eq.trans ?_ (congrArg (((overMapPullbackCompSymm B a b ab h).hom.app Q).hom ≫ ·)
    ((Functor.map_comp (J.overMapPullback (Type w) b) _ _).symm.trans
      (congrArg (J.overMapPullback (Type w) b).map
        (toMap_mapRestrictCanonicalIso_hom (Over.map a) Q _)))).symm
  rw [overMapPullbackCompSymm_hom_app_hom, overMapPullbackCompSymm_hom_app_hom]
  exact ((J.pseudofunctorOver (Type w)).mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc
    (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.naturality _

end Torsor

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- **The map of stacks of torsors induced by a homomorphism** `φ : B ⟶ D` of sheaves of groups:
the strong transformation from `torsorPseudofunctor B` to `torsorPseudofunctor D` whose component
over `U` is the extension of the structure group along the restriction of `φ` to the slice site
over `U`, and whose naturality isomorphisms are the comparisons `Torsor.mapRestrictCanonicalIso` of
extension of the structure group with restriction. -/
-- The body is exposed so that the components and naturality isomorphisms are, by definition,
-- extension of the structure group and the comparisons, which the objects of the 2-fibre products
-- of this transformation use.
@[expose] def torsorPseudofunctorMap :
    Pseudofunctor.StrongTrans (torsorPseudofunctor B) (torsorPseudofunctor D) where
  app U := (Torsor.mapFunctor ((J.overPullback GrpCat.{w} U.as.unop).map φ)).toCatHom
  naturality f := Cat.Hom.isoMk (Torsor.overMapPullbackCompMapFunctorIso φ f.as.unop)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    (torsorPseudofunctor B) (torsorPseudofunctor D)
    (fun U ↦ (Torsor.mapFunctor ((J.overPullback GrpCat.{w} U.as.unop).map φ)).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (Torsor.overMapPullbackCompMapFunctorIso φ f.as.unop)) η
  naturality_id _ := Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
    _ _ _ fun Q ↦
      (Torsor.overMapPullbackCompMapFunctorIso_hom_app_comp_overMapPullbackId φ Q)
  naturality_comp f g := Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun Q ↦
    Torsor.overMapPullbackCompMapFunctorIso_hom_app_comp_overMapPullbackCompSymm φ f.as.unop
      g.as.unop _ _ Q

/-- The component over `U` of the map of stacks of torsors induced by `φ` is the extension of the
structure group along the restriction of `φ` to the slice site over `U`. -/
@[simp]
lemma torsorPseudofunctorMap_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorPseudofunctorMap φ).app U).toFunctor =
      Torsor.mapFunctor ((J.overPullback GrpCat.{w} U.as.unop).map φ) :=
  (rfl)

/-- The naturality isomorphisms of the map of stacks of torsors induced by `φ` are the comparisons
of extension of the structure group with restriction. -/
@[simp]
lemma torsorPseudofunctorMap_naturality_hom_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (Q : Torsor (B.over U.as.unop)) :
    ((torsorPseudofunctorMap φ).naturality f).hom.toNatTrans.app Q =
      (Q.mapRestrictCanonicalIso (Over.map f.as.unop)
        ((J.overPullback GrpCat.{w} U.as.unop).map φ)).hom :=
  (rfl)

/-- The inverses of the naturality isomorphisms of the map of stacks of torsors induced by `φ` are
the inverses of the comparisons of extension of the structure group with restriction. -/
@[simp]
lemma torsorPseudofunctorMap_naturality_inv_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (Q : Torsor (B.over U.as.unop)) :
    ((torsorPseudofunctorMap φ).naturality f).inv.toNatTrans.app Q =
      (Q.mapRestrictCanonicalIso (Over.map f.as.unop)
        ((J.overPullback GrpCat.{w} U.as.unop).map φ)).inv :=
  (rfl)

/-- The component over `U` of the map of stacks of torsors induced by `φ` is an equivalence when the
restriction of `φ` to the slice site over `U` is an isomorphism. -/
instance isEquivalence_torsorPseudofunctorMap_app (U : LocallyDiscrete Cᵒᵖ)
    [IsIso ((J.overPullback GrpCat.{w} U.as.unop).map φ)] :
    ((torsorPseudofunctorMap φ).app U).toFunctor.IsEquivalence :=
  inferInstanceAs (Torsor.mapFunctor ((J.overPullback GrpCat.{w} U.as.unop).map φ)).IsEquivalence

end CategoryTheory.Sheaf
