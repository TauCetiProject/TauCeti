/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms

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

* `CategoryTheory.Sheaf.Torsor.restrictTrivialIso J u G`: the restriction of the trivial torsor is
  trivial, by the identity on sections (`restrictTrivialIso_hom_hom_app`).
* `CategoryTheory.Sheaf.Torsor.restrictMap_translationHom`: the restriction of a translation is the
  translation by the restricted section.
* `CategoryTheory.Sheaf.NonabelianH1.restrict J u`: the induced map `H¹(G) → H¹(u_* G)`.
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

/-- The restriction of a sheaf of commutative groups has commutative groups of sections. -/
instance isMulCommutative_sheafPushforwardContinuous_obj
    [∀ U, IsMulCommutative (G.obj.obj U)] (U : Cᵒᵖ) :
    IsMulCommutative (((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G).obj.obj U) :=
  inferInstanceAs (IsMulCommutative (G.obj.obj (u.op.obj U)))

namespace Torsor

variable (G) in
/-- The restriction of the trivial torsor is the trivial torsor of the restricted sheaf of
groups.

Both torsors have, by definition, the sheaf underlying the restriction of `G` with the action of
`G` on itself by left multiplication, so the identity of that sheaf is equivariant by `rfl`. Use
`restrictTrivialIso_hom_hom_app` and `restrictTrivialIso_inv_hom_hom_app` rather than unfolding
it. -/
def restrictTrivialIso : (trivial G).restrict J u ≅
    trivial ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) :=
  asIso ⟨𝟙 _, fun _ _ _ ↦ rfl⟩

/-- On sections, the trivialization of the restricted trivial torsor is the identity. -/
lemma restrictTrivialIso_hom_hom_app (U : Cᵒᵖ) (g : G.obj.obj (u.op.obj U)) :
    (restrictTrivialIso J u G).hom.hom.hom.app U g = g :=
  (rfl)

/-- On sections, the inverse of the trivialization of the restricted trivial torsor is the
identity. -/
lemma restrictTrivialIso_inv_hom_hom_app (U : Cᵒᵖ) (g : G.obj.obj (u.op.obj U)) :
    (restrictTrivialIso J u G).inv.hom.hom.app U g = g :=
  -- The forward isomorphism is the identity on sections, so this is `hom_inv_id` at `g`.
  congrArg (fun k ↦ k.hom.hom.app U g) (restrictTrivialIso J u G).hom_inv_id

section Translation

variable [∀ U, IsMulCommutative (G.obj.obj U)]

/-- The restriction of the translation by a compatible global section is the translation by the
restricted section. -/
@[simp]
lemma restrictMap_translationHom (Q : Torsor G) (s : (G.obj ⋙ forget GrpCat).sections) :
    Torsor.restrictMap J u (Q.translationHom s) =
      (Q.restrict J u).translationHom (GrpCat.sectionsPrecomp u.op s) := by
  ext U p
  rw [restrictMap_hom]
  -- Both sides act on `p` by the value of `s` at `u.op.obj U`. The two translations live on
  -- different (definitionally equal) sheaves, so `simp` cannot rewrite under the restriction.
  refine (Q.translationHom_hom_app s (u.op.obj U) p).trans (Eq.trans ?_
    ((Q.restrict J u).translationHom_hom_app (GrpCat.sectionsPrecomp u.op s) U p).symm)
  exact congrArg (fun g : G.obj.obj (u.op.obj U) ↦ (Q.mulAction (u.op.obj U)).smul g p)
    (GrpCat.sectionsPrecomp_apply u.op s U).symm

end Translation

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
    exact (mk_eq_mk_of_hom ⟨P.toPullback _, fun U g p ↦ P.toPullback_smul _ g p⟩).symm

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
