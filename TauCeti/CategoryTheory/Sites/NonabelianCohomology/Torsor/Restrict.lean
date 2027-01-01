/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.LocallyNonempty
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms

/-!
# Restriction of torsors along a functor of sites

A continuous functor of sites that preserves locally nonempty sheaves
(`CategoryTheory.Functor.PreservesLocallyNonempty`), for instance a continuous and cocontinuous
one, restricts torsors and their morphisms (`CategoryTheory.Sheaf.Torsor.restrictFunctor`).
The action is the original action on the sections over the image object.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.restrictTrivialIso J u G`: the restriction of the trivial torsor is
  trivial, by the identity on sections (`restrictTrivialIso_hom_hom_app`).
* `CategoryTheory.Sheaf.Torsor.restrictMap_translationHom`: the restriction of a translation is the
  translation by the restricted section.
* `CategoryTheory.Sheaf.Torsor.restrictMap_restrictMap`: restricting a morphism along `v` and then
  along `u` is restricting it along `u ⋙ v`.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K] {G : Sheaf K GrpCat.{w}}

/-- The restriction of a sheaf of commutative groups has commutative groups of sections. -/
instance isMulCommutative_sheafPushforwardContinuous_obj
    [∀ U, IsMulCommutative (G.obj.obj U)] (U : Cᵒᵖ) :
    IsMulCommutative (((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G).obj.obj U) :=
  inferInstanceAs (IsMulCommutative (G.obj.obj (u.op.obj U)))

namespace Torsor

variable [Functor.PreservesLocallyNonempty.{w} u J K]

/-- The restriction `u_* Q` of a `G`-torsor `Q` along a continuous functor `u` that preserves
locally nonempty sheaves, a torsor under `u_* G`: over `U` its sections are those of `Q` over
`u(U)`, with the action of `G(u(U))`.

The body is exposed because the sheaf of `u_* Q` is, by definition, the pushforward of the sheaf of
`Q`: the statement of `restrictMap_hom` and the action in `restrict_smul` rely on it. Use
`restrict_sheaf` and `restrict_smul` rather than unfolding it. -/
@[expose]
def restrict (Q : Torsor G) : Torsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) where
  sheaf := (u.sheafPushforwardContinuous (Type w) J K).obj Q.sheaf
  mulAction U := Q.mulAction (u.op.obj U)
  map_smul _ _ f g p := Q.map_smul (u.op.map f) g p
  coversTop := Functor.PreservesLocallyNonempty.coversTop (u := u) Q.sheaf Q.coversTop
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

/-- The ratio of restricted sections is their ratio over the image object. -/
@[simp]
lemma restrict_sdiv (Q : Torsor G) {U : Cᵒᵖ} (p q : (Q.restrict J u).sheaf.obj.obj U) :
    (Q.restrict J u).sdiv p q = Q.sdiv (U := u.op.obj U) p q := by
  symm
  apply (Q.restrict J u).eq_sdiv_of_smul_eq
  exact (Q.restrict_smul J u (Q.sdiv (U := u.op.obj U) p q) q).trans
    (Q.sdiv_smul p q)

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

/-- On sections over `U`, which are the sections over `u(U)`, the restriction of a morphism of
torsors is the morphism itself. It is not a `simp` lemma: `simp` rewrites its left-hand side by
`restrictMap_hom` first. -/
lemma restrictMap_hom_hom_app {Q R : Torsor G} (f : Q ⟶ R) (U : Cᵒᵖ)
    (q : Q.sheaf.obj.obj (u.op.obj U)) :
    (restrictMap J u f).hom.hom.app U q = f.hom.hom.app (u.op.obj U) q :=
  (rfl)

/-- Restricting a morphism of torsors along `v` and then along `u` is restricting it along `u ⋙ v`.
The source and target agree because `(Q.restrict K v).restrict J u` is `Q.restrict J (u ⋙ v)` by
definition. -/
lemma restrictMap_restrictMap {E : Type u₃} [Category.{v₃} E] (K : GrothendieckTopology D)
    {L : GrothendieckTopology E} (v : D ⥤ E) [u.IsContinuous J K] [v.IsContinuous K L]
    [Functor.PreservesLocallyNonempty.{w} u J K] [Functor.PreservesLocallyNonempty.{w} v K L]
    {G : Sheaf L GrpCat.{w}} {Q R : Torsor G} (f : Q ⟶ R) :
    letI := Functor.isContinuous_comp u v J K L
    letI := Functor.PreservesLocallyNonempty.comp.{w} u v J K L
    restrictMap J u (restrictMap K v f) = restrictMap J (u ⋙ v) f :=
  (rfl)

/-- Restricting a morphism of torsors along the identity functor does not change it. The source and
target agree because `Q.restrict J (𝟭 C)` is `Q` by definition. -/
lemma restrictMap_id_functor {G : Sheaf J GrpCat.{w}} {Q R : Torsor G} (f : Q ⟶ R) :
    restrictMap J (𝟭 C) f = f :=
  (rfl)

variable (G) in
/-- The restriction of torsors `Torsor.restrict` along a continuous functor `u` that preserves
locally nonempty sheaves, as a functor from `G`-torsors to torsors under the restriction
`u_* G`. -/
@[expose, simps]
def restrictFunctor : Torsor G ⥤ Torsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) where
  obj Q := Q.restrict J u
  map f := restrictMap J u f

variable (G) in
/-- The restriction of the trivial torsor is the trivial torsor of the restricted sheaf of
groups.

Its forward and inverse maps are the identity on sections, as stated by
`restrictTrivialIso_hom_hom_app` and `restrictTrivialIso_inv_hom_hom_app`. -/
def restrictTrivialIso : (trivial G).restrict J u ≅
    trivial ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) :=
  -- Both torsors have definitionally the same underlying sheaf and left multiplication action,
  -- so the identity is equivariant by `rfl`.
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

end CategoryTheory.Sheaf
