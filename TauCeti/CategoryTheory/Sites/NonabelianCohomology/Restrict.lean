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
# Restriction of classes of torsors along a cocontinuous functor

Let `u : C ⥤ D` be a functor between sites `(C, J)` and `(D, K)` that is continuous and
cocontinuous, and let `G` be a sheaf of groups on `D`. The restriction of `G`-torsors to
`u_* G`-torsors, `CategoryTheory.Sheaf.Torsor.restrict J u`, is defined in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict`. This file studies the map
`NonabelianH1.restrict J u : H¹(G) → H¹(u_* G)` that it induces on classes of torsors.

When `u` is moreover representably flat, so that it defines a morphism of sites, restriction is
inverse to the pullback of torsors along the identity of `u_* G`
(`CategoryTheory.Sheaf.NonabelianH1.pullback`): the class of a torsor is determined by its
restriction (`NonabelianH1.restrictEquiv J u G : H¹(G) ≃ H¹(u_* G)`). This applies to the inclusion
of a dense subsite whose inclusion functor is representably flat (for instance, one that preserves
finite limits, such as `TauCeti.FiniteEtaleScheme.toEtale`), and to an equivalence of sites.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.restrictPullbackIso`: a `u_* G`-torsor is isomorphic to the
  restriction of its pullback along the identity of `u_* G`.
* `CategoryTheory.Sheaf.NonabelianH1.restrict J u`: the induced map `H¹(G) → H¹(u_* G)`.
* `CategoryTheory.Sheaf.NonabelianH1.restrict_one`: restriction preserves the trivial class.
* `CategoryTheory.Sheaf.NonabelianH1.restrict_overMap_id` and
  `CategoryTheory.Sheaf.NonabelianH1.restrict_overMap_restrict_overMap`: on slices, restriction
  along an identity is the identity, and restriction along `a` and then along `b` is restriction
  along `b ≫ a`.
* `CategoryTheory.Sheaf.NonabelianH1.restrictEquiv J u G`: for `u` moreover representably flat, the
  bijection `H¹(G) ≃ H¹(u_* G)`, inverse to `NonabelianH1.pullback (𝟙 (u_* G))`.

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
  (u : C ⥤ D) [u.IsContinuous J K] [u.IsCocontinuous J K] {G : Sheaf K GrpCat.{w}}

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

end Torsor

namespace NonabelianH1

/-- The map `H¹(G) → H¹(u_* G)` sending the class of a `G`-torsor to the class of its restriction
along a continuous and cocontinuous functor `u`. -/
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
/-- For a continuous, cocontinuous and representably flat functor `u`, restriction of torsors is a
bijection `H¹(G) ≃ H¹(u_* G)`, with inverse the pullback along the identity of `u_* G`. -/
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
