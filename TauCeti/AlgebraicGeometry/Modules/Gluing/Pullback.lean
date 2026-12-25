/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Gluing

/-!
# Morphisms from the pullback of a glued module to a glued module

Let `D'` and `D` be gluing data of modules on diagrams `F'` and `F` of schemes with the same index
category, and `h : colimit F' ⟶ colimit F` a morphism. Let `φⱼ : (ιⱼ)_* Mⱼ ⟶ h_* (ι'ⱼ)_* M'ⱼ` be
morphisms compatible with the transition morphisms (`TauCeti.ModulesGlueData.PullbackCompatible`).
The composites `D.π j ≫ φⱼ : D.glued ⟶ h_* (ι'ⱼ)_* M'ⱼ` with the projections of the glued module of
`D` have transposes `h^* D.glued ⟶ (ι'ⱼ)_* M'ⱼ` (`TauCeti.ModulesGlueData.mapPullbackComponent`),
which glue to a morphism from the pullback along `h` of the glued module of `D` to the glued module
of `D'` (`TauCeti.ModulesGlueData.mapPullback`).

## Implementation notes

Compatibility is a structure, and the transposes are a definition, rather than expressions repeated
in each statement. The kernel then compares two occurrences through their data. In the expressions
themselves the data occur under `Functor.map`, `≫` and the adjunction, which the kernel unfolds
first, and for the gluing data of relative `Proj` this is expensive even if the two sides differ
only in proofs of instance arguments.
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

/-- Morphisms `(ιⱼ)_* Mⱼ ⟶ h_* (ι'ⱼ)_* M'ⱼ` between the modules of two gluing data, for
`h : colimit F' ⟶ colimit F`, are **compatible** if they commute with the transition morphisms. -/
structure PullbackCompatible (D' : ModulesGlueData F') (D : ModulesGlueData F)
    (h : colimit F' ⟶ colimit F)
    (φ : ∀ j, (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j) ⟶
      (Scheme.Modules.pushforward h).obj
        ((Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j))) : Prop where
  /-- The morphisms commute with the transition morphisms. -/
  comp_transition {i j : J} (f : i ⟶ j) :
    φ j ≫ (Scheme.Modules.pushforward h).map (D'.transition f) = D.transition f ≫ φ i

/-- The transpose `h^* D.glued ⟶ (ι'ⱼ)_* M'ⱼ` of the projection of the glued module of `D` to
`(ιⱼ)_* Mⱼ` followed by a morphism `(ιⱼ)_* Mⱼ ⟶ h_* (ι'ⱼ)_* M'ⱼ`. -/
def mapPullbackComponent (D' : ModulesGlueData F') (D : ModulesGlueData F)
    (h : colimit F' ⟶ colimit F)
    (φ : ∀ j, (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j) ⟶
      (Scheme.Modules.pushforward h).obj
        ((Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j))) (j : J) :
    (Scheme.Modules.pullback h).obj D.glued ⟶
      (Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm (D.π j ≫ φ j)

/-- The transpose of `mapPullbackComponent` is the projection of the glued module of `D` followed by
the given morphism. -/
@[simp]
theorem homEquiv_mapPullbackComponent (D' : ModulesGlueData F') (D : ModulesGlueData F)
    (h : colimit F' ⟶ colimit F)
    (φ : ∀ j, (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j) ⟶
      (Scheme.Modules.pushforward h).obj
        ((Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j))) (j : J) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _
      (mapPullbackComponent D' D h φ j) = D.π j ≫ φ j :=
  Equiv.apply_symm_apply _ _

variable {D' : ModulesGlueData F'} {D : ModulesGlueData F} {h : colimit F' ⟶ colimit F}
  {φ : ∀ j, (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j) ⟶
    (Scheme.Modules.pushforward h).obj
      ((Scheme.Modules.pushforward (colimit.ι F' j)).obj (D'.obj j))}

/-- For compatible morphisms `φ j`, the transposes of the composites `D.π j ≫ φ j` are compatible
with the transition morphisms of `D'`. -/
theorem PullbackCompatible.mapPullbackComponent_comp_transition (hφ : PullbackCompatible D' D h φ)
    {i j : J} (f : i ⟶ j) :
    mapPullbackComponent D' D h φ j ≫ D'.transition f = mapPullbackComponent D' D h φ i := by
  rw [mapPullbackComponent, mapPullbackComponent, ← Adjunction.homEquiv_naturality_right_symm,
    Category.assoc, hφ.comp_transition f, π_transition_assoc]

/-- The morphism from the pullback along `h : colimit F' ⟶ colimit F` of the glued module of `D` to
the glued module of `D'` induced by compatible morphisms `(ιⱼ)_* Mⱼ ⟶ h_* (ι'ⱼ)_* M'ⱼ`. -/
def mapPullback (hφ : PullbackCompatible D' D h φ) :
    (Scheme.Modules.pullback h).obj D.glued ⟶ D'.glued :=
  D'.lift (mapPullbackComponent D' D h φ) hφ.mapPullbackComponent_comp_transition

/-- The morphism of glued modules induced by compatible morphisms, followed by the projection to
`(ι'ⱼ)_* M'ⱼ`, is the transpose of the composite `D.π j ≫ φ j`. -/
@[reassoc (attr := simp)]
theorem mapPullback_π (hφ : PullbackCompatible D' D h φ) (j : J) :
    mapPullback hφ ≫ D'.π j = mapPullbackComponent D' D h φ j :=
  D'.lift_π _ hφ.mapPullbackComponent_comp_transition j

/-- The transpose `D.glued ⟶ h_* D'.glued` of the morphism of glued modules induced by compatible
morphisms, followed by the projection to `h_* (ι'ⱼ)_* M'ⱼ`, is the projection of the source followed
by the morphism at `j`. -/
@[reassoc (attr := simp)]
theorem homEquiv_mapPullback_π (hφ : PullbackCompatible D' D h φ) (j : J) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (mapPullback hφ) ≫
      (Scheme.Modules.pushforward h).map (D'.π j) = D.π j ≫ φ j := by
  rw [← Adjunction.homEquiv_naturality_right, mapPullback_π, homEquiv_mapPullbackComponent]

end

end TauCeti.ModulesGlueData
