/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc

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

omit [IsFilteredOrEmpty J] in
/-- The coherence isomorphism of composition of the restriction of `F` along `u` is that of `F`. -/
private lemma mapComp'_restrict {i j k : J'} (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k)
    (h₁ : a.toLoc ≫ b.toLoc = ab.toLoc)
    (h₂ : (u.map a).toLoc ≫ (u.map b).toLoc = (u.map ab).toLoc) :
    (u.toPseudofunctor.comp F).mapComp' a.toLoc b.toLoc ab.toLoc h₁ =
      F.mapComp' (u.map a).toLoc (u.map b).toLoc (u.map ab).toLoc h₂ := by
  refine Iso.ext ?_
  change F.map₂ (u.toPseudofunctor.map₂ (eqToHom h₁.symm)) ≫
      F.map₂ (u.toPseudofunctor.mapComp a.toLoc b.toLoc).hom ≫
        (F.mapComp (u.map a).toLoc (u.map b).toLoc).hom =
    F.map₂ (eqToHom h₂.symm) ≫ (F.mapComp (u.map a).toLoc (u.map b).toLoc).hom
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (F.mapComp (u.map a).toLoc (u.map b).toLoc).hom)
      ((F.map₂_comp _ _).symm.trans (congrArg F.map₂ (Subsingleton.elim _ _))))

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
    have h₂ : (u.map a).toLoc ≫ (u.map b).toLoc = (u.map ab).toLoc := by
      rw [← Quiver.Hom.comp_toLoc, ← u.map_comp, h]
    rw [Pseudofunctor.compIso_hom, mapComp'_restrict F u a b ab h₁ h₂]
    rfl

variable [IsFilteredOrEmpty J'] [u.Final]

omit [IsFilteredOrEmpty J] in
/-- Two arrows from values of a final functor `u` to the same object become, after one arrow, values
of `u` on two arrows with the same target. -/
private lemma exists_comp_eq_map {i j : J'} {k : J} (a : u.obj i ⟶ k) (b : u.obj j ⟶ k) :
    ∃ (l : J') (a' : i ⟶ l) (b' : j ⟶ l) (d : k ⟶ u.obj l),
      a ≫ d = u.map a' ∧ b ≫ d = u.map b' := by
  obtain ⟨h₁, h₂⟩ := (Functor.final_iff_of_isFiltered u).1 inferInstance
  obtain ⟨m, ⟨e⟩⟩ := h₁ k
  obtain ⟨n, p, q, -⟩ := IsFilteredOrEmpty.cocone_objs i j
  obtain ⟨l, r, s, -⟩ := IsFilteredOrEmpty.cocone_objs n m
  obtain ⟨l₁, t, ht⟩ := h₂ (a ≫ e ≫ u.map s) (u.map (p ≫ r))
  obtain ⟨l₂, t', ht'⟩ := h₂ (b ≫ e ≫ u.map s ≫ u.map t) (u.map (q ≫ r ≫ t))
  refine ⟨l₂, p ≫ r ≫ t ≫ t', q ≫ r ≫ t ≫ t', e ≫ u.map s ≫ u.map t ≫ u.map t', ?_, ?_⟩
  · simpa only [Functor.map_comp, Category.assoc] using congrArg (· ≫ u.map t') ht
  · simpa only [Functor.map_comp, Category.assoc] using ht'

/-- The functor induced by the stage functors of `F` on the 2-colimit of the restriction of `F`
along a final functor is an equivalence. -/
instance isEquivalence_desc_restrictionCocone : (desc (restrictionCocone F u)).IsEquivalence := by
  refine (isEquivalence_desc_iff _).2 ⟨fun k X Y f g h ↦ ?_, fun i j X Y g ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨l, c, hc⟩ := ι_map_eq_ι_map_iff.1 h
    obtain ⟨m, a, -, d, ha, -⟩ := exists_comp_eq_map u c c
    refine ⟨m, a, ?_⟩
    have key : (F.map (c ≫ d).toLoc).toFunctor.map f = (F.map (c ≫ d).toLoc).toFunctor.map g := by
      let e := Cat.Hom.toNatIso (F.mapComp' c.toLoc d.toLoc (c ≫ d).toLoc (by simp))
      rw [← NatIso.naturality_2 e f, ← NatIso.naturality_2 e g]
      exact congrArg (fun φ ↦ e.hom.app X ≫ φ ≫ e.inv.app Y)
        (congrArg (F.map d.toLoc).toFunctor.map hc)
    rw [ha] at key
    exact key
  · obtain ⟨f, hf⟩ : ∃ f : (ι F (u.obj i)).obj X ⟶ (ι F (u.obj j)).obj Y, f = g := ⟨g, rfl⟩
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    obtain ⟨l, a', b', d, ha, hb⟩ := exists_comp_eq_map u a b
    refine ⟨l, a', b', pushHom φ d (u.map a') (u.map b') ha hb, ?_⟩
    rw [← hf]
    exact (homMk_eq_ιCompIso_comp (X := ⟨u.obj i, X⟩) (Y := ⟨u.obj j, Y⟩) _ _ _).symm.trans
      (homMk_pushHom φ d _ _ ha hb)
  · obtain ⟨k, a⟩ := ((Functor.final_iff_of_isFiltered u).1 inferInstance).1 d.stage
    obtain ⟨e⟩ := a
    exact ⟨k, (F.map e.toLoc).toFunctor.obj d.obj, ⟨(ιCompIso e).app d.obj⟩⟩

/-- **Restriction to a tail.** For a final functor `u : J' ⥤ J` between filtered categories, the
2-colimit of the restriction of `F` along `u` is equivalent to the 2-colimit of `F`. -/
noncomputable def equivOfFinal :
    FilteredTwoColimit (u.toPseudofunctor.comp F) ≌ FilteredTwoColimit F :=
  (desc (restrictionCocone F u)).asEquivalence

/-- The functor of `equivOfFinal` is induced by the stage functors of `F`. -/
@[simp]
theorem equivOfFinal_functor :
    (equivOfFinal F u).functor = desc (restrictionCocone F u) :=
  (rfl)

end TauCeti.CategoryTheory.FilteredTwoColimit
