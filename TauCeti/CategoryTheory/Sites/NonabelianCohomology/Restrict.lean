/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Pullback
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# Restriction of classes of torsors along a functor of sites

Let `u : C ⥤ D` be a continuous functor between sites `(C, J)` and `(D, K)` that preserves locally
nonempty sheaves (`CategoryTheory.Functor.PreservesLocallyNonempty`), for instance a continuous and
cocontinuous one, and let `G` be a sheaf of groups on `D`. The restriction of `G`-torsors to
`u_* G`-torsors, `CategoryTheory.Sheaf.Torsor.restrict J u`, is defined in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict`. This file studies the map
`NonabelianH1.restrict J u : H¹(G) → H¹(u_* G)` that it induces on classes of torsors.

When `u` is moreover representably flat, so that it defines a morphism of sites, and presheaves of
sets on `D` have sheafifications (`HasWeakSheafify`), characterised by local bijectivity
(`WEqualsLocallyBijective`), restriction is inverse to the pullback of torsors along the identity of
`u_* G` (`CategoryTheory.Sheaf.NonabelianH1.pullback`): the class of a torsor is determined by its
restriction (`NonabelianH1.restrictEquiv J u G : H¹(G) ≃ H¹(u_* G)`). In fact restriction is an
equivalence of categories from `G`-torsors to `u_* G`-torsors
(`Torsor.isEquivalence_restrictFunctor_of_representablyFlat`). This applies to the inclusion
of a dense subsite whose inclusion functor is representably flat (for instance, one that preserves
finite limits, such as `TauCeti.FiniteEtaleScheme.toEtale`), to an equivalence of sites, and to base
change along a finite étale morphism of schemes on the big sites of a topology at least as fine as
the étale topology, where `u_* G` is the Weil restriction of `G`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.restrictPullbackIso`: a `u_* G`-torsor is isomorphic to the
  restriction of its pullback along the identity of `u_* G`.
* `CategoryTheory.Sheaf.Torsor.pullbackRestrictIso`: a `G`-torsor is isomorphic to the pullback of
  its restriction along the identity of `u_* G`.
* `CategoryTheory.Sheaf.Torsor.isEquivalence_restrictFunctor_of_representablyFlat`: for `u` moreover
  representably flat, and under the conditions on sheafification above, restriction is an
  equivalence from `G`-torsors to `u_* G`-torsors.
* `CategoryTheory.Sheaf.NonabelianH1.restrict J u`: the induced map `H¹(G) → H¹(u_* G)`.
* `CategoryTheory.Sheaf.NonabelianH1.restrict_one`: restriction preserves the trivial class.
* `CategoryTheory.Sheaf.NonabelianH1.restrict_overMap_id` and
  `CategoryTheory.Sheaf.NonabelianH1.restrict_overMap_restrict_overMap`: on slices, restriction
  along an identity is the identity, and restriction along `a` and then along `b` is restriction
  along `b ≫ a`.
* `CategoryTheory.Sheaf.NonabelianH1.restrictEquiv J u G`: under the same conditions, the bijection
  `H¹(G) ≃ H¹(u_* G)`, inverse to `NonabelianH1.pullback (𝟙 (u_* G))`.

## References

* [The Stacks project, Section 21.4 (03AG)](https://stacks.math.columbia.edu/tag/03AG), for
  torsors under a sheaf of groups and their classes.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K]
  [Functor.PreservesLocallyNonempty.{w} u J K] {G : Sheaf K GrpCat.{w}}

namespace Torsor

variable [RepresentablyFlat u] [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]

/-- A torsor under `u_* G` is isomorphic to the restriction of its pullback along the
identity of `u_* G`, by the equivariant pullback map. -/
def restrictPullbackIso
    (P : Torsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) :
    P ≅ (P.pullback (𝟙 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G))).restrict J u :=
  asIso (⟨P.toPullback _, fun _ g p ↦ P.toPullback_smul _ g p⟩ :
    P ⟶ (P.pullback (𝟙 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G))).restrict J u)

/-- The forward comparison is the equivariant pullback map on the underlying sheaves. -/
@[simp]
lemma restrictPullbackIso_hom_hom
    (P : Torsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) :
    (restrictPullbackIso J u P).hom.hom = P.toPullback (𝟙 _) := by
  unfold restrictPullbackIso
  rw [asIso_hom]

/-- A `G`-torsor `Q` is isomorphic to the pullback of its restriction along the identity of
`u_* G`, by the morphism induced by the identity of `u_* Q`. -/
def pullbackRestrictIso (Q : Torsor G) :
    (Q.restrict J u).pullback (𝟙 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) ≅ Q :=
  -- The group `u_* G` acts on the sections of `u_* Q` by the action on those of `Q`, by definition.
  asIso (pullbackLift (𝟙 _) fun _ _ _ ↦ rfl)

/-- The restriction of `pullbackRestrictIso J u Q` is inverse to the universal equivariant map from
`u_* Q` to the restriction of its pullback. -/
@[reassoc (attr := simp)]
lemma toPullback_pullbackRestrictIso_hom (Q : Torsor G) :
    (Q.restrict J u).toPullback (𝟙 _) ≫
      (u.sheafPushforwardContinuous (Type w) J K).map (pullbackRestrictIso J u Q).hom.hom =
        𝟙 _ := by
  rw [pullbackRestrictIso, asIso_hom]
  exact toPullback_pullbackLift _ _

/-- **Torsors under a restricted sheaf of groups.** Let `u` be a continuous and representably flat
functor that preserves locally nonempty sheaves, such as base change along a finite étale morphism
of schemes on the big sites of a topology at least as fine as the étale topology. Suppose that
presheaves of sets on the target site have sheafifications, and that the morphisms which become
isomorphisms after sheafification are the locally bijective ones. Then restriction along `u` is an
equivalence between the torsors under `G` and the torsors under `u_* G`. A quasi-inverse is the
pullback of torsors along the identity of `u_* G`, by `restrictPullbackIso` and
`pullbackRestrictIso`. -/
instance isEquivalence_restrictFunctor_of_representablyFlat :
    (restrictFunctor J u G).IsEquivalence where
  faithful := ⟨fun {Q R f g} h ↦ by
    rw [← cancel_epi (pullbackRestrictIso J u Q).hom]
    refine pullback_hom_ext ?_
    have h' : (u.sheafPushforwardContinuous (Type w) J K).map f.hom =
        (u.sheafPushforwardContinuous (Type w) J K).map g.hom := by
      simpa only [restrictFunctor_map, restrictMap_hom] using! congrArg Hom.hom h
    rw [comp_hom, comp_hom, Functor.map_comp, Functor.map_comp, h']⟩
  full := ⟨fun {Q R} (ψ : Q.restrict J u ⟶ R.restrict J u) ↦ by
    let f := (pullbackRestrictIso J u Q).inv ≫
      pullbackLift (φ := 𝟙 _) ψ.hom fun U g p ↦ ψ.map_smul U g p
    have hf : (pullbackRestrictIso J u Q).hom ≫ f = pullbackLift ψ.hom _ :=
      Iso.hom_inv_id_assoc _ _
    refine ⟨f, hom_ext ?_⟩
    have h := toPullback_pullbackLift (φ := 𝟙 _) ψ.hom fun U g p ↦ ψ.map_smul U g p
    rw [← hf, comp_hom, Functor.map_comp, toPullback_pullbackRestrictIso_hom_assoc] at h
    rw [restrictFunctor_map, restrictMap_hom]
    exact h⟩
  essSurj := ⟨fun P ↦ ⟨_, ⟨(restrictPullbackIso J u P).symm⟩⟩⟩

end Torsor

namespace NonabelianH1

/-- The map `H¹(G) → H¹(u_* G)` sending the class of a `G`-torsor to the class of its restriction
along a continuous functor `u` that preserves locally nonempty sheaves. -/
def restrict :
    NonabelianH1 G → NonabelianH1 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) :=
  lift (fun Q ↦ mk (Q.restrict J u)) fun _ _ f ↦ mk_eq_mk_of_hom (Torsor.restrictMap J u f)

@[simp]
lemma restrict_mk (Q : Torsor G) : restrict J u (mk Q) = mk (Q.restrict J u) :=
  lift_mk _ _ Q

/-- Restricting the trivial torsor gives the trivial class. -/
@[simp]
lemma restrict_one : restrict J u (1 : NonabelianH1 G) = 1 := by
  rw [one_def, restrict_mk, one_def]
  exact mk_eq_mk_of_hom (Torsor.restrictTrivialIso J u G).hom

/-- Restricting a class on the slice over `U` along the identity of `U` does not change it. -/
@[simp]
lemma restrict_overMap_id (G : Sheaf J GrpCat.{w}) (U : C) (x : NonabelianH1 (G.over U)) :
    restrict (J.over U) (Over.map (𝟙 U)) x = x := by
  induction x using NonabelianH1.ind with
  | h Q =>
    -- The restriction of `G.over U` along `Over.map (𝟙 U)` is `G.over U` by definition.
    exact (restrict_mk (J.over U) (Over.map (𝟙 U)) Q).trans
      (mk_eq_mk_of_hom ((Torsor.overMapPullbackId G U).hom.app Q))

/-- Restricting a class on the slice over `U` along `a : V ⟶ U` and then along `b : W ⟶ V` is
restricting it along `b ≫ a`. -/
lemma restrict_overMap_restrict_overMap (G : Sheaf J GrpCat.{w}) {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (x : NonabelianH1 (G.over U)) :
    restrict (J.over W) (Over.map b) (G := G.over V) (restrict (J.over V) (Over.map a) x) =
      restrict (J.over W) (Over.map (b ≫ a)) x := by
  induction x using NonabelianH1.ind with
  | h Q =>
    -- The restriction of `G.over U` along `Over.map a` is `G.over V` by definition.
    exact (congrArg _ (restrict_mk (J.over V) (Over.map a) Q)).trans <|
      (restrict_mk (J.over W) (Over.map b) _).trans <|
      (mk_eq_mk_of_hom ((Torsor.overMapPullbackCompSymm G a b (b ≫ a) rfl).inv.app Q)).trans
        (restrict_mk (J.over W) (Over.map (b ≫ a)) Q).symm

variable [RepresentablyFlat u] [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]

/-- Pulling back the restriction of a `G`-torsor `Q` along the identity of `u_* G` gives back the
class of `Q`: the identity of `u_* Q` is equivariant. -/
lemma pullback_restrict (x : NonabelianH1 G) :
    pullback (𝟙 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) (restrict J u x) = x := by
  induction x using NonabelianH1.ind with
  | h Q =>
    rw [restrict_mk]
    exact pullback_mk_eq_mk (𝟙 _) fun _ _ _ ↦ rfl

/-- Restricting the pullback of a `u_* G`-torsor `P` along the identity of `u_* G` gives back the
class of `P`, through the equivariant morphism `P ⟶ u_* (P.pullback (𝟙 _))`. -/
lemma restrict_pullback
    (x : NonabelianH1 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) :
    restrict J u (pullback (𝟙 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) x) = x := by
  induction x using NonabelianH1.ind with
  | h P =>
    rw [pullback_mk, restrict_mk]
    exact (mk_eq_mk_of_hom (Torsor.restrictPullbackIso J u P).hom).symm

variable (G) in
/-- For a continuous and representably flat functor `u` that preserves locally nonempty sheaves,
restriction of torsors is a bijection `H¹(G) ≃ H¹(u_* G)`, with inverse the pullback along the
identity of `u_* G`. As for the pullback of torsors, presheaves of sets on the target site are
assumed to have sheafifications, characterised by local bijectivity. -/
def restrictEquiv :
    NonabelianH1 G ≃ NonabelianH1 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) where
  toFun := restrict J u
  invFun := pullback (𝟙 _)
  left_inv := pullback_restrict J u
  right_inv := restrict_pullback J u

@[simp]
lemma restrictEquiv_apply (x : NonabelianH1 G) : restrictEquiv J u G x = restrict J u x :=
  (rfl)

@[simp]
lemma restrictEquiv_symm_apply
    (x : NonabelianH1 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) :
    (restrictEquiv J u G).symm x = pullback (𝟙 _) x :=
  (rfl)

end NonabelianH1

end CategoryTheory.Sheaf
