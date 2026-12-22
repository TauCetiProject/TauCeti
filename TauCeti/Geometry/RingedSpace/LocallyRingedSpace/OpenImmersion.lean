/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion

/-!
# Open immersions of locally ringed spaces: the image, and lifts over a base

An open immersion `j : X ⟶ Y` of locally ringed spaces identifies `X` with an open subspace of `Y`.
We define this open subset, `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.opensRange j`,
bundled as a term of `TopologicalSpace.Opens Y`, so that constructions on open subspaces can be
applied to it. It is the analogue for locally ringed spaces of Mathlib's
`AlgebraicGeometry.Scheme.Hom.opensRange`.

A morphism into `Y` whose image lies in that of an open immersion factors through it, by Mathlib's
`AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift`. When the two morphisms lie over a base,
so does the factorization: `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.liftOver` is this
lift as a morphism of the over category.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

namespace LocallyRingedSpace

namespace IsOpenImmersion

universe u

variable {X Y : LocallyRingedSpace.{u}} (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j]

/-- The image of an open immersion of locally ringed spaces, as an open subset of the target. -/
def opensRange : Opens Y :=
  ⟨Set.range j.base, (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).isOpen_range⟩

/-- The underlying set of `opensRange j` is the range of `j` on points. -/
@[simp]
theorem coe_opensRange : (opensRange j : Set Y) = Set.range j.base :=
  (rfl)

variable {j} in
/-- A point lies in `opensRange j` exactly when it is the image under `j` of a point. -/
@[simp]
theorem mem_opensRange {y : Y} : y ∈ opensRange j ↔ ∃ x, j.base x = y :=
  Iff.rfl

section Over

variable {B : LocallyRingedSpace.{u}} {X Y Z : Over B} (f : X ⟶ Z)
  [LocallyRingedSpace.IsOpenImmersion f.left] (g : Y ⟶ Z)
  (H : Set.range g.left.base ⊆ Set.range f.left.base)

/-- The factorization of a morphism `g` over `B` through an open immersion `f` over `B` whose image
contains that of `g`, as a morphism over `B`. -/
noncomputable def liftOver : Y ⟶ X :=
  Over.homMk (lift f.left g.left H) (by rw [← Over.w f, lift_fac_assoc, Over.w])

/-- The morphism of locally ringed spaces underlying `liftOver f g H` is the lift of `g` through
`f`. -/
@[simp]
theorem liftOver_left : (liftOver f g H).left = lift f.left g.left H :=
  (rfl)

/-- The lift of `g` through `f`, followed by `f`, is `g`. -/
@[reassoc (attr := simp)]
theorem liftOver_fac : liftOver f g H ≫ f = g :=
  Over.OverMorphism.ext (lift_fac f.left g.left H)

/-- A factorization of `g` through `f` over `B` is the lift. -/
theorem liftOver_uniq (l : Y ⟶ X) (hl : l ≫ f = g) : l = liftOver f g H :=
  Over.OverMorphism.ext <| lift_uniq f.left g.left H l.left <| by rw [← Over.comp_left, hl]

end Over

end IsOpenImmersion

end LocallyRingedSpace

end AlgebraicGeometry
