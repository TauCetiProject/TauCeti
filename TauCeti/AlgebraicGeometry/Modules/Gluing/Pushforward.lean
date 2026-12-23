/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Gluing

/-!
# Morphisms from the pushforward of a glued module to a glued module

Let `D'` and `D` be gluing data of modules on diagrams `F'` and `F` of schemes with the same index
category, and `h : colimit F' ⟶ colimit F` a morphism. Morphisms
`h_* (ι'ⱼ)_* M'ⱼ ⟶ (ιⱼ)_* Mⱼ` compatible with the transition morphisms
(`TauCeti.ModulesGlueData.PushforwardCompatible`) glue to a morphism from the pushforward along `h`
of the glued module of `D'` to the glued module of `D`
(`TauCeti.ModulesGlueData.mapPushforward`).

## Implementation notes

Compatibility is a structure rather than an equation repeated in each statement. The kernel then
compares two compatibility statements through their data. In the equation itself the data occur
under `Functor.map` and `≫`, which the kernel unfolds first, and for the gluing data of relative
`Proj` this is expensive even if the two sides differ only in proofs of instance arguments.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.ModulesGlueData

universe u

noncomputable section

variable {J : Type u} [SmallCategory J] {F' F : J ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F'.map f)] [(F' ⋙ Scheme.forget).IsLocallyDirected]
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
  [Quiver.IsThin J]

/-- Morphisms `h_* (ι'ⱼ)_* M'ⱼ ⟶ (ιⱼ)_* Mⱼ` between the modules of two gluing data, for
`h : colimit F' ⟶ colimit F`, are **compatible** if they commute with the transition morphisms. -/
structure PushforwardCompatible (D' : ModulesGlueData F') (D : ModulesGlueData F)
    (h : colimit F' ⟶ colimit F)
    (φ : ∀ j, (Scheme.Modules.pushforward h).obj
      ((Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j)) ⟶
        (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j)) : Prop where
  /-- The morphisms commute with the transition morphisms. -/
  comp_transition {i j : J} (f : i ⟶ j) :
    φ j ≫ D.transition f = (Scheme.Modules.pushforward h).map (D'.transition f) ≫ φ i

variable {D' : ModulesGlueData F'} {D : ModulesGlueData F} {h : colimit F' ⟶ colimit F}
  {φ : ∀ j, (Scheme.Modules.pushforward h).obj
    ((Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j)) ⟶
      (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j)}

/-- The projections of the glued module of `D'` followed by compatible morphisms are compatible
with the transition morphisms of `D`. -/
theorem PushforwardCompatible.map_π_comp_comp_transition (hφ : PushforwardCompatible D' D h φ)
    {i j : J} (f : i ⟶ j) :
    ((Scheme.Modules.pushforward h).map (D'.π j) ≫ φ j) ≫ D.transition f =
      (Scheme.Modules.pushforward h).map (D'.π i) ≫ φ i := by
  rw [Category.assoc, hφ.comp_transition f, ← Category.assoc, ← Functor.map_comp, π_transition]

/-- The morphism from the pushforward along `h : colimit F' ⟶ colimit F` of the glued module of `D'`
to the glued module of `D` induced by compatible morphisms `h_* (ι'ⱼ)_* M'ⱼ ⟶ (ιⱼ)_* Mⱼ`. -/
def mapPushforward (hφ : PushforwardCompatible D' D h φ) :
    (Scheme.Modules.pushforward h).obj D'.glued ⟶ D.glued :=
  D.lift (fun j ↦ (Scheme.Modules.pushforward h).map (D'.π j) ≫ φ j)
    hφ.map_π_comp_comp_transition

/-- The morphism of glued modules induced by compatible morphisms, followed by the projection to
`(ιⱼ)_* Mⱼ`, is the projection of the source followed by the morphism at `j`. -/
@[reassoc (attr := simp)]
theorem mapPushforward_π (hφ : PushforwardCompatible D' D h φ) (j : J) :
    mapPushforward hφ ≫ D.π j = (Scheme.Modules.pushforward h).map (D'.π j) ≫ φ j :=
  D.lift_π _ hφ.map_π_comp_comp_transition j

end

end TauCeti.ModulesGlueData
