/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.MonicGrid

/-!
# Transporting grid conditions along natural isomorphisms

If both markings respect isomorphisms, the conditions defining the commuting,
monic and cartesian grid nerves are invariant under natural isomorphisms.
Stability under base change suffices for each marking to respect isomorphisms.
-/

public section

open CategoryTheory

universe u v w w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {I : Type w} {J : Type w'} [Preorder I] [Preorder J]
    {F G : I × J ⥤ C}

private lemma map_of_iso (E : MorphismProperty C) [E.RespectsIso] (e : F ≅ G)
    {x y : I × J} {a : x ⟶ y} (ha : E (F.map a)) : E (G.map a) :=
  (E.arrow_mk_iso_iff (Arrow.isoMk (e.app x) (e.app y) (e.hom.naturality a).symm)).mp ha

variable {E₁ E₂ : MorphismProperty C} [E₁.RespectsIso] [E₂.RespectsIso]

/-- An isomorphic diagram has the same edge markings. -/
lemma IsMarkedGrid.of_iso (h : IsMarkedGrid E₁ E₂ F) (e : F ≅ G) : IsMarkedGrid E₁ E₂ G where
  fst_mem _ _ hi j := map_of_iso E₁ e (h.fst_mem hi j)
  snd_mem i _ _ hj := map_of_iso E₂ e (h.snd_mem i hj)

/-- Joint monicity of the sides of every rectangle is invariant under isomorphism. -/
lemma IsMonicGrid.of_iso (h : IsMonicGrid E₁ E₂ F) (e : F ≅ G) : IsMonicGrid E₁ E₂ G where
  toIsMarkedGrid := h.toIsMarkedGrid.of_iso e
  hom_ext i i' j j' hi hj T a b hp hq := by
    rw [← cancel_mono (e.inv.app (i, j))]
    apply h.hom_ext hi hj
    · simpa only [Category.assoc, e.inv.naturality] using hp =≫ e.inv.app (i, j')
    · simpa only [Category.assoc, e.inv.naturality] using hq =≫ e.inv.app (i', j)

/-- Transport the markings and the pullback property on all rectangles. -/
lemma IsCartesianGrid.of_iso (h : IsCartesianGrid E₁ E₂ F) (e : F ≅ G) :
    IsCartesianGrid E₁ E₂ G where
  fst_mem := (h.isMarkedGrid.of_iso e).fst_mem
  snd_mem := (h.isMarkedGrid.of_iso e).snd_mem
  isPullback _ _ _ _ hi hj := (h.isPullback hi hj).of_iso
    (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

end TauCeti
