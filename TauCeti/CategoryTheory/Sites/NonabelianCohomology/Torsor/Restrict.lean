/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CoversTop
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Restriction of torsors along a cocontinuous functor

A continuous and cocontinuous functor of sites restricts torsors and their morphisms
(`CategoryTheory.Sheaf.Torsor.restrictFunctor`).
Local nonemptiness is preserved by cocontinuity, and the action is the original action
on the sections over the image object.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K] [u.IsCocontinuous J K] {G : Sheaf K GrpCat.{w}}

namespace Torsor

/-- The restriction `u_* Q` of a `G`-torsor `Q` along a continuous and cocontinuous functor `u`,
a torsor under `u_* G`: over `U` its sections are those of `Q` over `u(U)`, with the action of
`G(u(U))`. It is locally nonempty because `u` is cocontinuous.

The body is exposed because the sheaf of `u_* Q` is, by definition, the pushforward of the sheaf of
`Q`: the statement of `restrictMap_hom` and the action in `restrict_smul` rely on it. Use
`restrict_sheaf` and `restrict_smul` rather than unfolding it. -/
@[expose]
def restrict (Q : Torsor G) : Torsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) where
  sheaf := (u.sheafPushforwardContinuous (Type w) J K).obj Q.sheaf
  mulAction U := Q.mulAction (u.op.obj U)
  map_smul _ _ f g p := Q.map_smul (u.op.map f) g p
  coversTop := Q.coversTop.of_isCocontinuous u Q.sheaf.obj
  bijective U := Q.bijective (u.op.obj U)

@[simp]
lemma restrict_sheaf (Q : Torsor G) :
    (Q.restrict J u).sheaf = (u.sheafPushforwardContinuous (Type w) J K).obj Q.sheaf :=
  rfl

/-- The action of `u_* G` on `u_* Q` over `U` is the action of `G` on `Q` over `u(U)`. -/
@[simp]
lemma restrict_smul (Q : Torsor G) {U : Cᵒᵖ}
    (g : ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G).obj.obj U)
    (p : (Q.restrict J u).sheaf.obj.obj U) :
    g • p = (show G.obj.obj (u.op.obj U) from g) • (show Q.sheaf.obj.obj (u.op.obj U) from p) :=
  (rfl)

/-- The restriction of a morphism of `G`-torsors. -/
def restrictMap {Q R : Torsor G} (f : Q ⟶ R) : Q.restrict J u ⟶ R.restrict J u where
  hom := (u.sheafPushforwardContinuous (Type w) J K).map f.hom
  map_smul U g p := f.map_smul (u.op.obj U) g p

@[simp]
lemma restrictMap_hom {Q R : Torsor G} (f : Q ⟶ R) :
    (Torsor.restrictMap J u f).hom = (u.sheafPushforwardContinuous (Type w) J K).map f.hom :=
  (rfl)

/-- Restriction of morphisms of torsors preserves identities. -/
@[simp]
lemma restrictMap_id (Q : Torsor G) : restrictMap J u (𝟙 Q) = 𝟙 (Q.restrict J u) :=
  hom_ext ((u.sheafPushforwardContinuous (Type w) J K).map_id Q.sheaf)

/-- Restriction of morphisms of torsors preserves composition. -/
@[simp]
lemma restrictMap_comp {P Q R : Torsor G} (f : P ⟶ Q) (g : Q ⟶ R) :
    restrictMap J u (f ≫ g) = restrictMap J u f ≫ restrictMap J u g :=
  hom_ext ((u.sheafPushforwardContinuous (Type w) J K).map_comp f.hom g.hom)

variable (G) in
/-- The restriction of torsors `Torsor.restrict` along a continuous and cocontinuous functor `u`,
as a functor from `G`-torsors to torsors under the restriction `u_* G`. -/
@[expose, simps]
def restrictFunctor : Torsor G ⥤ Torsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) where
  obj Q := Q.restrict J u
  map f := restrictMap J u f

end Torsor

end CategoryTheory.Sheaf
