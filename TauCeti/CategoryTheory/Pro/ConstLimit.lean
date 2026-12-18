/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Hom
public import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Limits of pro-constant cofiltered systems

Let `c` be a cone over a small cofiltered diagram `F`, and suppose the comparison
`lift (const.mapCone c) : const.obj c.pt ⟶ mk F` from the constant pro-object on its vertex is an
isomorphism. Then `c` is a limit cone, and it is an *absolute* limit: every functor `G`, into any
category, sends it to a limit cone (`TauCeti.Pro.isLimitMapConeOfIsIsoLiftMapCone`), so every
functor preserves the limit of `F` (`TauCeti.Pro.preservesLimit_of_isIso_lift_mapCone`). The
reason is that the inverse of the comparison is represented by a single map `g : F.obj i ⟶ c.pt`
(`TauCeti.Pro.isIso_lift_mapCone_iff`), and the lift of a cone `s` is `s.π.app i ≫ g`.

For instance, take for `G` the direct sum of copies of an object indexed by a set `J`. For a
pro-constant cofiltered system of abelian groups, the limit of the levelwise direct sums
`⊕_J F.obj i` is the direct sum `⊕_J c.pt` of copies of the limit, whatever the cardinality of
`J`, although inverse limits do not commute with infinite direct sums in general. A single stage
inverts every copy at once.

For any functor `G` to types, the system `F ⋙ G` is Mittag-Leffler, and its eventual range at a
stage `j` is the image of the leg `G.map (c.π.app j)`
(`TauCeti.Pro.eventualRange_comp_eq_range_map_π`,
`TauCeti.Pro.isMittagLeffler_comp_of_isIso_lift_mapCone`). For towers of modules this makes
`lim¹` vanish (`TauCeti.ModuleTower.subsingleton_limOne_of_isIso_lift_mapCone`). Together with the
limit statement, it identifies the limit and `lim¹` that appear in the Milnor sequence of a
pro-constant tower.

## Main results

* `TauCeti.Pro.isLimitMapConeOfIsIsoLiftMapCone`, `TauCeti.Pro.isLimitOfIsIsoLiftMapCone`: the
  cone, and its image under every functor, is a limit cone.
* `TauCeti.Pro.preservesLimit_of_isIso_lift_mapCone`: every functor preserves the limit.
* `TauCeti.Pro.eventualRange_comp_eq_range_map_π`,
  `TauCeti.Pro.isMittagLeffler_comp_of_isIso_lift_mapCone`: the eventual ranges are the images of
  the legs, and the system is Mittag-Leffler.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, Lemma III.1.8 and the proof of Theorem III.1.7.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

namespace TauCeti.Pro

universe w v' v u u'

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I] [IsCofiltered I]
  {F : I ⥤ C} {D : Type u'} [Category.{v'} D]

/-- A cone `c` whose leg at a stage `i` has a retraction `g` inverting all legs up to transition
maps stays a limit cone under every functor `G`: the lift of a cone `s` is `s.π.app i ≫ G.map g`.
-/
private def isLimitMapConeOfRetraction (G : C ⥤ D) (c : Cone F) {i : I} (g : F.obj i ⟶ c.pt)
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

/-- **Pro-constant limits are absolute.** If the comparison from the constant pro-object on the
vertex of a cone `c` over a cofiltered diagram `F` is an isomorphism, then every functor `G`, into
a category with morphisms in any universe, sends `c` to a limit cone of `F ⋙ G`. -/
def isLimitMapConeOfIsIsoLiftMapCone (c : Cone F) [IsIso (lift (const.mapCone c))] (G : C ⥤ D) :
    IsLimit (G.mapCone c) :=
  have h := (isIso_lift_mapCone_iff c).1 inferInstance
  isLimitMapConeOfRetraction G c h.choose_spec.choose h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2

/-- **A pro-constant cone is a limit cone.** If the comparison from the constant pro-object on the
vertex of a cone `c` over a cofiltered diagram `F` is an isomorphism, then `c` is a limit cone. -/
def isLimitOfIsIsoLiftMapCone (c : Cone F) [IsIso (lift (const.mapCone c))] : IsLimit c :=
  (isLimitMapConeOfIsIsoLiftMapCone c (𝟭 C)).ofIsoLimit (Cone.ext (Iso.refl _))

/-- If the comparison from the constant pro-object on the vertex of a cone `c` over a cofiltered
diagram `F` is an isomorphism, then every functor preserves the limit of `F`. -/
theorem preservesLimit_of_isIso_lift_mapCone (c : Cone F) [IsIso (lift (const.mapCone c))]
    (G : C ⥤ D) : PreservesLimit F G :=
  preservesLimit_of_preserves_limit_cone (isLimitOfIsIsoLiftMapCone c)
    (isLimitMapConeOfIsIsoLiftMapCone c G)

section Types

variable (G : C ⥤ Type w)

/-- For a pro-constant cone, some transition map into each stage has image inside the image of
the leg. -/
private theorem exists_range_map_subset_range_map_π (c : Cone F)
    [IsIso (lift (const.mapCone c))] (j : I) :
    ∃ (k : I) (b : k ⟶ j), range ((F ⋙ G).map b) ⊆ range (G.map (c.π.app j)) := by
  obtain ⟨i, g, -, h⟩ := (isIso_lift_mapCone_iff c).1 inferInstance
  obtain ⟨k, a, b, hab⟩ := h j
  refine ⟨k, b, ?_⟩
  -- The transition `F.map b` factors through the leg at `j`.
  rintro _ ⟨y, rfl⟩
  exact ⟨G.map (F.map a ≫ g) y, by simp only [Functor.comp_map, ← hab, Functor.map_comp_apply]⟩

/-- If the comparison from the constant pro-object on the vertex of a cone `c` over a cofiltered
diagram `F` is an isomorphism, then for every functor `G` to types the eventual range of `F ⋙ G`
at `j` is the image of the leg `G.map (c.π.app j)`: the images of the transition maps into
`G.obj (F.obj j)` stabilize at the image of the vertex. -/
theorem eventualRange_comp_eq_range_map_π (c : Cone F) [IsIso (lift (const.mapCone c))]
    (j : I) : (F ⋙ G).eventualRange j = range (G.map (c.π.app j)) := by
  obtain ⟨k, b, hb⟩ := exists_range_map_subset_range_map_π G c j
  refine subset_antisymm (fun x hx ↦ hb ((F ⋙ G).mem_eventualRange_iff.1 hx b)) ?_
  -- The leg at `j` factors through every transition map into `F.obj j`.
  rintro _ ⟨y, rfl⟩
  refine (F ⋙ G).mem_eventualRange_iff.2 fun k' f ↦ ⟨G.map (c.π.app k') y, ?_⟩
  rw [Functor.comp_map, ← Functor.map_comp_apply, c.w f]

/-- If the comparison from the constant pro-object on the vertex of a cone `c` over a cofiltered
diagram `F` is an isomorphism, then for every functor `G` to types the system `F ⋙ G` is
Mittag-Leffler. -/
theorem isMittagLeffler_comp_of_isIso_lift_mapCone (c : Cone F)
    [IsIso (lift (const.mapCone c))] : (F ⋙ G).IsMittagLeffler := by
  refine (F ⋙ G).isMittagLeffler_iff_eventualRange.2 fun j ↦ ?_
  obtain ⟨k, b, hb⟩ := exists_range_map_subset_range_map_π G c j
  rw [← eventualRange_comp_eq_range_map_π G c j] at hb
  exact ⟨k, b, subset_antisymm (fun x hx ↦ (F ⋙ G).mem_eventualRange_iff.1 hx b) hb⟩

end Types

end TauCeti.Pro
