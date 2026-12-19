/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Limit cones from a retraction of one leg

Let `c` be a cone over a diagram `F`, and let `g : F.obj i ⟶ c.pt` be a retraction of the leg at
`i` that inverts every leg up to transition maps: for each `j` there are `a : k ⟶ i` and
`b : k ⟶ j` with `F.map a ≫ g ≫ c.π.app j = F.map b`. Then `c` is an *absolute* limit cone:
every functor `G` sends it to a limit cone (`CategoryTheory.Limits.IsLimit.mapConeOfRetraction`),
and in particular `c` itself is a limit cone (`CategoryTheory.Limits.IsLimit.ofRetraction`). The
lift of a cone `s` over `F ⋙ G` is `s.π.app i ≫ G.map g`.
-/

public section

namespace CategoryTheory.Limits.IsLimit

universe v' v u' u w w'

variable {I : Type w} [Category.{w'} I] {C : Type u} [Category.{v} C] {F : I ⥤ C}
  {D : Type u'} [Category.{v'} D]

/-- A cone `c` whose leg at a stage `i` has a retraction `g` inverting all legs up to transition
maps stays a limit cone under every functor `G`: the lift of a cone `s` is `s.π.app i ≫ G.map g`.
-/
def mapConeOfRetraction (G : C ⥤ D) (c : Cone F) {i : I} (g : F.obj i ⟶ c.pt)
    (hg : c.π.app i ≫ g = 𝟙 c.pt)
    (h : ∀ j, ∃ (k : I) (a : k ⟶ i) (b : k ⟶ j), F.map a ≫ g ≫ c.π.app j = F.map b) :
    IsLimit (G.mapCone c) where
  lift s := s.π.app i ≫ G.map g
  fac s j := by
    obtain ⟨k, a, b, hab⟩ := h j
    -- Both sides are `s.π.app k` followed by the image of `F.map b`.
    rw [← s.w b, Functor.comp_map, ← hab]
    simp [← s.w a]
  uniq s m hm := by
    simp [← hm i, ← G.map_comp, hg]

/-- A cone `c` whose leg at a stage `i` has a retraction `g` inverting all legs up to transition
maps is a limit cone. -/
noncomputable def ofRetraction (c : Cone F) {i : I} (g : F.obj i ⟶ c.pt)
    (hg : c.π.app i ≫ g = 𝟙 c.pt)
    (h : ∀ j, ∃ (k : I) (a : k ⟶ i) (b : k ⟶ j), F.map a ≫ g ≫ c.π.app j = F.map b) :
    IsLimit c :=
  isLimitOfReflects (𝟭 C) (mapConeOfRetraction (𝟭 C) c g hg h)

end CategoryTheory.Limits.IsLimit
