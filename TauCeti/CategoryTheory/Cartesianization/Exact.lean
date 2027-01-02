/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Basic

/-!
# Cartesianizations and exact squares

A cartesianization carries each union of two nonempty upper sets to the
pullback of their values over the intersection. Conversely, when the indexing
poset is finite, these pullback squares characterize cartesianizations.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.18.
-/

public section

universe u v w

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]
    {G : Shape P ⥤ C} {U V : Shape P} {T : C}

private lemma inf_le_principal {x : P} (h : U ⊓ V ≤ principal P x) :
    U ≤ principal P x ∨ V ≤ principal P x := by
  rw [le_principal_iff, le_principal_iff]
  exact UpperSet.mem_inf_iff.mp (le_principal_iff.mp h)

private lemma exists_glued_family (a : T ⟶ G.obj U) (b : T ⟶ G.obj V)
    (e : a ≫ G.map (homOfLE (le_sup_left (a := U) (b := V))) = b ≫ G.map (homOfLE le_sup_right)) :
    ∃ c : ∀ x : P, U ⊓ V ≤ principal P x → (T ⟶ G.obj (principal P x)),
      (∀ x (hx : U ≤ principal P x), c x (inf_le_left.trans hx) = a ≫ G.map (homOfLE hx)) ∧
      (∀ x (hx : V ≤ principal P x), c x (inf_le_right.trans hx) = b ≫ G.map (homOfLE hx)) := by
  classical
  refine ⟨fun x hx ↦ if h : U ≤ principal P x then a ≫ G.map (homOfLE h)
    else b ≫ G.map (homOfLE ((inf_le_principal hx).resolve_left h)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact dite_eq_left hx
  · dsimp only
    split
    next h =>
      simpa only [Category.assoc, ← G.map_comp, homOfLE_comp] using
        e =≫ G.map (homOfLE (sup_le h hx))
    next => rfl

/-- A cartesianization sends each exact square to a pullback square. -/
theorem IsCartesianization.isExact (h : IsCartesianization G) : IsExact G := by
  intro U V
  refine IsPullback.mk' (by rw [← G.map_comp, ← G.map_comp, homOfLE_comp, homOfLE_comp]) ?_ ?_
  · intro T f g e₁ e₂
    refine (h _).hom_ext fun x hx ↦ ?_
    rcases inf_le_principal hx with hu | hv
    · simpa only [Category.assoc, ← G.map_comp, homOfLE_comp] using e₁ =≫ G.map (homOfLE hu)
    · simpa only [Category.assoc, ← G.map_comp, homOfLE_comp] using e₂ =≫ G.map (homOfLE hv)
  · intro T a b e
    obtain ⟨c, hc₁, hc₂⟩ := exists_glued_family a b e
    obtain ⟨l, hl, -⟩ := isLimitAt_iff.mp (h (U ⊓ V)) T c (by
      intro x y hx hy hxy
      rcases inf_le_principal hx with hu | hv
      · rw [hc₁ x hu, hc₁ y (hu.trans ((principal P).monotone hxy)), Category.assoc,
          ← G.map_comp, homOfLE_comp]
      · rw [hc₂ x hv, hc₂ y (hv.trans ((principal P).monotone hxy)), Category.assoc,
          ← G.map_comp, homOfLE_comp])
    refine ⟨l, (h U).hom_ext fun x hx ↦ ?_, (h V).hom_ext fun x hx ↦ ?_⟩
    · rw [Category.assoc, ← G.map_comp, homOfLE_comp, hl, hc₁ x hx]
    · rw [Category.assoc, ← G.map_comp, homOfLE_comp, hl, hc₂ x hx]

/-- The pullback of the limiting cones for two upper sets over their intersection
is a limiting cone for their union. -/
theorem IsExact.isLimitAt_inf (h : IsExact G) (hU : IsLimitAt G U) (hV : IsLimitAt G V)
    (hUV : IsLimitAt G (U ⊔ V)) : IsLimitAt G (U ⊓ V) := by
  refine isLimitAt_iff.mpr fun T c hc ↦ ?_
  obtain ⟨a, ha, -⟩ := isLimitAt_iff.mp hU T (fun x hx ↦ c x (inf_le_left.trans hx))
    (fun _ _ _ _ hxy ↦ hc _ _ _ _ hxy)
  obtain ⟨b, hb, -⟩ := isLimitAt_iff.mp hV T (fun x hx ↦ c x (inf_le_right.trans hx))
    (fun _ _ _ _ hxy ↦ hc _ _ _ _ hxy)
  have e : a ≫ G.map (homOfLE (le_sup_left (a := U) (b := V))) =
      b ≫ G.map (homOfLE le_sup_right) := by
    refine hUV.hom_ext fun x hx ↦ ?_
    rw [Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp,
      homOfLE_comp, homOfLE_comp, ha, hb]
  let s := h U V
  refine ⟨s.lift a b e, fun x hx ↦ ?_, fun l hl ↦ ?_⟩
  · rcases inf_le_principal hx with hu | hv
    · rw [← homOfLE_comp inf_le_left hu, G.map_comp, ← Category.assoc, s.lift_fst, ha]
    · rw [← homOfLE_comp inf_le_right hv, G.map_comp, ← Category.assoc, s.lift_snd, hb]
  · apply s.hom_ext
    · rw [s.lift_fst]
      refine hU.hom_ext fun x hx ↦ ?_
      rw [Category.assoc, ← G.map_comp, homOfLE_comp, hl, ha]
    · rw [s.lift_snd]
      refine hV.hom_ext fun x hx ↦ ?_
      rw [Category.assoc, ← G.map_comp, homOfLE_comp, hl, hb]

/-- On a finite poset exact squares suffice to recognize cartesianizations. -/
theorem IsExact.isCartesianization [Finite P] (h : IsExact G) : IsCartesianization G :=
  fun U ↦ Shape.induction (isLimitAt_principal G) (fun _ _ ↦ h.isLimitAt_inf) U

theorem isCartesianization_iff_isExact [Finite P] : IsCartesianization G ↔ IsExact G :=
  ⟨IsCartesianization.isExact, IsExact.isCartesianization⟩

end CategoryTheory.Cartesianization
