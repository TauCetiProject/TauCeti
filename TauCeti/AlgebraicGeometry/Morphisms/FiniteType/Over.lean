/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# The category of finite-type schemes over a base

A finite-type scheme over a base is a scheme with a quasi-compact morphism to the base that is
locally of finite type. The category inherits all morphisms over the base.

A morphism over the base between schemes over it is locally of finite type when its source is
(`AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_of_isOver`). Conversely, the source of a locally
finite-type morphism over the base is locally of finite type over the base when the target is
(`AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_over_of_isOver`), and a locally finite-type
morphism to a scheme locally of finite type over the base gives its source such a structure
(`AlgebraicGeometry.Scheme.Hom.induced_over`). For the structure on a fibre product `X ×_Y V`
induced from `X`, the projection to `V` is a morphism over the base
(`AlgebraicGeometry.Scheme.Hom.isOver_pullback_snd`). Open subschemes of a scheme locally of finite
type over the base are so as well (`AlgebraicGeometry.Scheme.Opens.locallyOfFiniteType_over`), and
the restrictions of a morphism over the base to open subschemes are morphisms over the base
(`AlgebraicGeometry.Scheme.Hom.isOver_resLE`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti

open AlgebraicGeometry

/-- Locally finite-type, quasi-compact morphisms remain so after base change. This instance
lets the morphism-property pullback functor act on the finite-type over-category. -/
-- The generic intersection instance needs explicit property arguments at this boundary.
instance : MorphismProperty.IsStableUnderBaseChange
    (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
  .inf (P := @LocallyOfFiniteType) (Q := @QuasiCompact)

/-- Composites of locally finite-type, quasi-compact morphisms remain locally of finite type
and quasi-compact. -/
instance : MorphismProperty.IsStableUnderComposition
    (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
  .inf (P := @LocallyOfFiniteType) (Q := @QuasiCompact)

end TauCeti

namespace AlgebraicGeometry.Scheme

/-- The full subcategory of schemes over the base whose structure morphisms are of finite type. -/
protected abbrev FiniteType (S : Scheme.{u}) :=
  (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}).Over ⊤ S

instance {S : Scheme.{u}} (X : S.FiniteType) : LocallyOfFiniteType X.hom := X.prop.1

instance {S : Scheme.{u}} (X : S.FiniteType) : QuasiCompact X.hom := X.prop.2

/-- Regard a locally finite-type, quasi-compact structure morphism as a finite-type scheme
over its target. -/
abbrev FiniteType.mk {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [QuasiCompact f] : S.FiniteType :=
  MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩

/-- A morphism `f : X ⟶ Y` over `S` is locally of finite type when `X` is locally of finite type
over `S`. -/
lemma Hom.locallyOfFiniteType_of_isOver {X Y : Scheme.{u}} (S : Scheme.{u}) [X.Over S]
    [Y.Over S] (f : X ⟶ Y) [f.IsOver S] [LocallyOfFiniteType (X ↘ S)] :
    LocallyOfFiniteType f := by
  have : LocallyOfFiniteType (f ≫ Y ↘ S) := by
    rw [comp_over]
    infer_instance
  exact locallyOfFiniteType_of_comp f (Y ↘ S)

/-- If `f : X ⟶ Y` is a morphism over `S` locally of finite type and `Y` is locally of finite type
over `S`, then so is `X`. -/
lemma Hom.locallyOfFiniteType_over_of_isOver {X Y : Scheme.{u}} (S : Scheme.{u}) [X.Over S]
    [Y.Over S] (f : X ⟶ Y) [f.IsOver S] [LocallyOfFiniteType f] [LocallyOfFiniteType (Y ↘ S)] :
    LocallyOfFiniteType (X ↘ S) := by
  rw [← comp_over f S]
  infer_instance

/-- Let `f : X ⟶ Y` and `g : V ⟶ Y` be morphisms over `S`, and let `X ×_Y V` be a scheme over `S`
such that the first projection is a morphism over `S`. Then so is the second projection. -/
lemma Hom.isOver_pullback_snd {X Y V : Scheme.{u}} (S : Scheme.{u}) [X.Over S] [Y.Over S]
    [V.Over S] (f : X ⟶ Y) [f.IsOver S] (g : V ⟶ Y) [g.IsOver S]
    [(Limits.pullback f g).Over S] [(Limits.pullback.fst f g).IsOver S] :
    (Limits.pullback.snd f g).IsOver S :=
  ⟨by rw [← comp_over g S, ← Limits.pullback.condition_assoc, comp_over f S,
    comp_over (Limits.pullback.fst f g) S]⟩

/-- An open subscheme of a scheme locally of finite type over `S` is locally of finite type over
`S`. -/
instance Opens.locallyOfFiniteType_over {X : Scheme.{u}} (S : Scheme.{u}) [X.Over S]
    [LocallyOfFiniteType (X ↘ S)] (U : X.Opens) : LocallyOfFiniteType (U.toScheme ↘ S) :=
  U.ι.locallyOfFiniteType_over_of_isOver S

/-- The restriction of a morphism over `S` to open subschemes of the source and the target is a
morphism over `S`. -/
instance Hom.isOver_resLE {X Y : Scheme.{u}} (S : Scheme.{u}) [X.Over S] [Y.Over S] (f : X ⟶ Y)
    [f.IsOver S] (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) : (f.resLE U V h).IsOver S :=
  ⟨by rw [← comp_over U.ι S, resLE_comp_ι_assoc, comp_over f S, comp_over V.ι S]⟩

/-- To prove a statement independent of a structure of `X` over `S`, one may give `X` the
structure induced by a locally finite-type morphism `f : X ⟶ Y`. If `Y` is locally of finite type
over `S`, so is `X` with this structure, and `f` is a morphism over `S`. -/
lemma Hom.induced_over {X Y : Scheme.{u}} (S : Scheme.{u}) [Y.Over S]
    [LocallyOfFiniteType (Y ↘ S)] (f : X ⟶ Y) [LocallyOfFiniteType f] {P : Prop}
    (h : ∀ [X.Over S] [f.IsOver S] [LocallyOfFiniteType (X ↘ S)], P) : P :=
  letI : X.Over S := ⟨f ≫ Y ↘ S⟩
  haveI : f.IsOver S := ⟨rfl⟩
  haveI : LocallyOfFiniteType (X ↘ S) := f.locallyOfFiniteType_over_of_isOver S
  h

end AlgebraicGeometry.Scheme
