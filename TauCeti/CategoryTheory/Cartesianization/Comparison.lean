/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Generators
public import TauCeti.CategoryTheory.Cartesianization.Projection
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Pullback comparisons for exact diagrams

In an exact diagram the two maps out of a meet are jointly monic. If the
map from the join to a common upper bound is monic, the meet also gives
the pullback over that upper bound. For finite grids the latter condition
can be tested on generators away from the two terminal edges.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.27.
-/

public section

universe u v w w'

namespace CategoryTheory.Cartesianization.IsExact

open Shape

variable {C : Type w} [Category.{w'} C]

section

variable {P : Type u} [PartialOrder P] [OrderTop P] {G : Shape P ⥤ C}
    {U V T : Shape P}

/-- Any comparison from the meet which respects both projections is monic.
This applies in particular to the comparison to a pullback over a common upper bound. -/
theorem mono_comparison (h : IsExact G) {W : C} {a : W ⟶ G.obj U} {b : W ⟶ G.obj V}
    (k : G.obj (U ⊓ V) ⟶ W)
    (ha : k ≫ a = G.map (homOfLE inf_le_left)) (hb : k ≫ b = G.map (homOfLE inf_le_right)) :
    Mono k where
  right_cancellation f g e := (h U V).hom_ext
    (by rw [← ha, ← Category.assoc, e, Category.assoc])
    (by rw [← hb, ← Category.assoc, e, Category.assoc])

/-- The pullback over a join remains a pullback over a larger upper bound
when the connecting map is monic. -/
theorem isPullback_of_mono (h : IsExact G) (hu : U ≤ T) (hv : V ≤ T)
    (hm : Mono (G.map (homOfLE (sup_le hu hv)))) :
    IsPullback (G.map (homOfLE (inf_le_left (a := U) (b := V)))) (G.map (homOfLE inf_le_right))
      (G.map (homOfLE hu)) (G.map (homOfLE hv)) := by
  simpa only [← G.map_comp, homOfLE_comp] using (h U V).comp_mono (G.map (homOfLE (sup_le hu hv)))

end

variable {P : Type u} [LinearOrder P] [OrderTop P] [Finite P]
    {R : Type v} [LinearOrder R] [OrderTop R] [Finite R]
    {G : Shape (P × R) ⥤ C} {U V T : Shape (P × R)}

/-- A map with equal projections is monic if the generators at interior points
are monic. Equal projections force both terminal edges to be unchanged. -/
theorem mono_of_π_eq (h : IsExact G) (hUV : U ≤ V) (he : π _ U = π _ V)
    (hm : ∀ x : P × R, x.1 ≠ ⊤ → x.2 ≠ ⊤ → ∀ hx : x ≠ ⊤,
      Mono (G.map (homOfLE (principal_le_strict x hx)))) :
    Mono (G.map (homOfLE hUV)) := by
  refine h.map_of_generators (MorphismProperty.monomorphisms C) hUV ?_
  rintro ⟨x, y⟩ hu hv hx
  refine hm (x, y) ?_ ?_ hx
  · change x ≠ ⊤
    rintro rfl
    exact hv (top_mem_iff_π_snd_le.mpr (he ▸ (π_le_of_mem hu).2))
  · change y ≠ ⊤
    rintro rfl
    exact hv (mem_top_iff_π_fst_le.mpr (he ▸ (π_le_of_mem hu).1))

/-- If the maps to the upper bound keep complementary coordinates fixed after
projection, the square at the meet is a pullback provided the interior generators
are monic. -/
theorem isPullback_of_inf (h : IsExact G) (hu : U ≤ T) (hv : V ≤ T)
    (hu' : (π _ U).2 = (π _ T).2) (hv' : (π _ V).1 = (π _ T).1)
    (hm : ∀ x : P × R, x.1 ≠ ⊤ → x.2 ≠ ⊤ → ∀ hx : x ≠ ⊤,
      Mono (G.map (homOfLE (principal_le_strict x hx)))) :
    IsPullback (G.map (homOfLE (inf_le_left (a := U) (b := V)))) (G.map (homOfLE inf_le_right))
      (G.map (homOfLE hu)) (G.map (homOfLE hv)) := by
  refine h.isPullback_of_mono hu hv (h.mono_of_π_eq _ ?_ hm)
  refine le_antisymm ((π _).monotone (sup_le hu hv)) ?_
  rw [π_sup]
  exact ⟨hv' ▸ (le_sup_right : (π _ V).1 ≤ (π _ U).1 ⊔ (π _ V).1),
    hu' ▸ (le_sup_left : (π _ U).2 ≤ (π _ U).2 ⊔ (π _ V).2)⟩

end CategoryTheory.Cartesianization.IsExact
