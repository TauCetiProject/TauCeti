/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc
import TauCeti.CategoryTheory.Limits.Final

/-!
# Restriction of a filtered 2-colimit along a final functor

Let `F` be a pseudofunctor from a filtered category `J` to `Cat` and let `u : J' ⥤ J` be a functor
from a filtered category. The stage functors of `F` form a pseudo-cocone on the restriction of `F`
along `u`, and so there is a functor from the 2-colimit of the restriction to the 2-colimit of `F`.
This file proves that it is an equivalence if `u` is final: the 2-colimit can be computed on a tail
of the indexing category.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.restrictionCocone`: the pseudo-cocone of the stage
  functors on the restriction of `F` along `u`.
* `TauCeti.CategoryTheory.FilteredTwoColimit.equivOfFinal`: the equivalence for a final `u`.
-/

public section

universe v₁ u₁ v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}) {J' : Type u₁} [Category.{v₁} J'] (u : J' ⥤ J)

/-- The pseudo-cocone on the restriction of `F` along `u` that consists of the stage functors of
`F`. It is exposed because the types of the values of the induced functor mention its functors. -/
@[expose, simps]
noncomputable def restrictionCocone :
    Cocone (u.toPseudofunctor.comp F) (FilteredTwoColimit F) where
  app j := ι F (u.obj j)
  iso a := ιCompIso (u.map a)
  iso_comp_hom_app a b ab h X := by
    refine (ιCompIso_comp_hom_app (u.map a) (u.map b) (u.map ab)
      (by rw [← u.map_comp, h]) X).trans ?_
    have h₁ : a.toLoc ≫ b.toLoc = ab.toLoc := by rw [← Quiver.Hom.comp_toLoc, h]
    rw [Pseudofunctor.compIso_hom,
      Pseudofunctor.comp_mapComp'_eq_mapComp' u.toPseudofunctor F a.toLoc b.toLoc ab.toLoc h₁]
    -- Both sides agree by definition: the restriction of `F` sends `a` to `F.map (u.map a).toLoc`,
    -- and the functors of the cocone are the stage functors of `F`.
    rfl

variable [IsFilteredOrEmpty J'] [u.Final]

/-- The functor induced by the stage functors of `F` on the 2-colimit of the restriction of `F`
along a final functor is an equivalence. -/
instance isEquivalence_desc_restrictionCocone : (desc (restrictionCocone F u)).IsEquivalence := by
  refine (isEquivalence_desc_iff _).2 ⟨fun k X Y f g h ↦ ?_, fun i j X Y g ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨l, c, hc⟩ := ι_map_eq_ι_map_iff.1 h
    obtain ⟨m, a, -, d, ha, -⟩ := Functor.Final.exists_comp_eq_map u c c
    refine ⟨m, a, ?_⟩
    have key := congrArg (fun φ ↦ pushHom φ d (u.map a) (u.map a) ha ha) hc
    -- Here and below, the restriction of `F` along `u` at a stage or arrow of `J'` is by definition
    -- `F` at its image under `u`, and the cocone consists of the stage functors of `F`.
    rw [pushHom_map (F := F) f d (u.map a) ha, pushHom_map (F := F) g d (u.map a) ha] at key
    exact key
  · obtain ⟨f, hf⟩ : ∃ f : (ι F (u.obj i)).obj X ⟶ (ι F (u.obj j)).obj Y, f = g := ⟨g, rfl⟩
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    obtain ⟨l, a', b', d, ha, hb⟩ := Functor.Final.exists_comp_eq_map u a b
    refine ⟨l, a', b', pushHom φ d (u.map a') (u.map b') ha hb, ?_⟩
    rw [← hf]
    exact (homMk_eq_ιCompIso_comp (X := ⟨u.obj i, X⟩) (Y := ⟨u.obj j, Y⟩) _ _ _).symm.trans
      (homMk_pushHom φ d _ _ ha hb)
  · obtain ⟨k, a⟩ := ((Functor.final_iff_of_isFiltered u).1 inferInstance).1 d.stage
    obtain ⟨e⟩ := a
    exact ⟨k, (F.map e.toLoc).toFunctor.obj d.obj, ⟨(ιCompIso e).app d.obj⟩⟩

/-- **Restriction to a tail.** For a final functor `u : J' ⥤ J` between filtered categories, the
2-colimit of the restriction of `F` along `u` is equivalent to the 2-colimit of `F`. It is exposed
because the types of the components of `ιCompEquivOfFinalIso` mention its values on objects. -/
@[expose]
noncomputable def equivOfFinal :
    FilteredTwoColimit (u.toPseudofunctor.comp F) ≌ FilteredTwoColimit F :=
  (desc (restrictionCocone F u)).asEquivalence

/-- The functor of `equivOfFinal` is induced by the stage functors of `F`. -/
@[simp]
theorem equivOfFinal_functor :
    (equivOfFinal F u).functor = desc (restrictionCocone F u) :=
  (rfl)

/-- On the stage `j`, the functor of `equivOfFinal` is the stage functor of `F` at `u.obj j`. -/
noncomputable def ιCompEquivOfFinalIso (j : J') :
    ι (u.toPseudofunctor.comp F) j ⋙ (equivOfFinal F u).functor ≅ ι F (u.obj j) :=
  ιCompDescIso (restrictionCocone F u) j

/-- The component of `ιCompEquivOfFinalIso` at an object is the identity. -/
@[simp]
theorem ιCompEquivOfFinalIso_hom_app (j : J') (X : F.obj (.mk (u.obj j))) :
    (ιCompEquivOfFinalIso F u j).hom.app X = 𝟙 ((ι F (u.obj j)).obj X) :=
  ιCompDescIso_hom_app (restrictionCocone F u) j X

/-- The inverse component of `ιCompEquivOfFinalIso` at an object is the identity. -/
@[simp]
theorem ιCompEquivOfFinalIso_inv_app (j : J') (X : F.obj (.mk (u.obj j))) :
    (ιCompEquivOfFinalIso F u j).inv.app X = 𝟙 ((ι F (u.obj j)).obj X) :=
  ιCompDescIso_inv_app (restrictionCocone F u) j X

end TauCeti.CategoryTheory.FilteredTwoColimit
