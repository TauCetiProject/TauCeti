/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Generators
public import TauCeti.CategoryTheory.Cartesianization.Projection
import Mathlib.Order.Cover

/-!
# Axis markings on cartesianizations

In an exact diagram over the upper sets of a finite grid, a marking on horizontal
principal arrows extends to all arrows whose projections have constant first
coordinate. The analogous result holds for the other axis. For each removed point
we first move to a neighbour on the marked axis. The map from the strict upper
set to this neighbour is a base change of another marked arrow, so cancellation
gives the required marking of the generator.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Notation 5.25 and Lemma 5.27.
-/

universe u v w w'

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} {R : Type v} {C : Type w} [Category.{w'} C]

/-- If the second coordinate can increase, the strict upper set is the union of two
principal upper sets, with a horizontal step on each side of the associated square.
At the top of the first coordinate the two principal upper sets coincide. -/
private lemma strict_decomposition [LinearOrder P] [OrderTop P] [Finite P]
    [LinearOrder R] [OrderTop R] [Finite R] (x : P × R) (hx : x.2 ≠ ⊤) :
    ∃ y z : P × R, x ≤ y ∧ x.1 = y.1 ∧ z.1 = (z ⊔ y).1 ∧
      ∀ t, x < t ↔ z ≤ t ∨ y ≤ t := by
  obtain ⟨j, hj⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.mp hx)
  by_cases h : x.1 = ⊤
  · refine ⟨(x.1, j), (x.1, j), ⟨le_rfl, hj.le⟩, rfl, by rw [sup_idem], fun t ↦ ?_⟩
    rw [or_self, Prod.lt_iff]
    exact ⟨fun ht ↦ ht.elim (fun hi ↦ (hi.1.not_ge (h ▸ le_top)).elim)
      (fun h' ↦ ⟨h'.1, hj.ge_of_gt h'.2⟩), fun ht ↦ Or.inr ⟨ht.1, hj.lt.trans_le ht.2⟩⟩
  obtain ⟨i, hi⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.mp h)
  refine ⟨(x.1, j), (i, x.2), ⟨le_rfl, hj.le⟩, rfl, (sup_eq_left.mpr hi.le).symm, fun t ↦ ?_⟩
  rw [Prod.lt_iff]
  exact or_congr (and_congr_left' ⟨hi.ge_of_gt, hi.lt.trans_le⟩)
    (and_congr_right' ⟨hj.ge_of_gt, hj.lt.trans_le⟩)

private lemma marked_generator {S : Type u} [SemilatticeSup S] [OrderTop S]
    {G : Shape S ⥤ C} (h : IsExact G) (E : MorphismProperty C) [E.IsStableUnderBaseChange]
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))
    {x y z : S} (hx : x ≠ ⊤) (hxy : x ≤ y) (hs : ∀ t, x < t ↔ z ≤ t ∨ y ≤ t)
    (hy : E (G.map (homOfLE ((principal S).monotone hxy))))
    (hz : E (G.map (homOfLE ((principal S).monotone (show z ≤ z ⊔ y from le_sup_left))))) :
    E (G.map (homOfLE (principal_le_strict x hx))) := by
  have he : principal S z ⊓ principal S y = strict x hx :=
    Subtype.ext (SetLike.ext fun t ↦ (hs t).symm)
  have hsy : strict x hx ≤ principal S y := he ▸ inf_le_right
  have hp := h.map_of_exact_square E hsy _ he (principal_sup z y).symm hz
  apply (hcancel _ _ hp).mp
  rw [← G.map_comp, homOfLE_comp]
  exact hy

variable [LinearOrder P] [OrderTop P] [Finite P] [LinearOrder R] [OrderTop R] [Finite R]
    {G : Shape (P × R) ⥤ C} (h : IsExact G) (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] [E.IsMultiplicative]
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))

include h hcancel

/-- A marking of horizontal principal arrows extends to every arrow whose projection
has constant first coordinate. -/
public theorem IsExact.horizontal
    (hG : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.1 = y.1 →
      E (G.map (homOfLE ((principal _).monotone hxy))))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (π _ U).1 = (π _ V).1) :
    E (G.map (homOfLE hUV)) := by
  refine h.map_of_generators E hUV fun x hx hn hxt ↦ ?_
  have ha : x.2 ≠ ⊤ := by
    intro ha
    apply hn
    change (x.1, x.2) ∈ V.val
    rw [ha, mem_top_iff_π_fst_le, ← hπ]
    exact (π_le_of_mem hx).1
  obtain ⟨y, z, hy, hy', hz, hs⟩ := strict_decomposition x ha
  exact marked_generator h E hcancel hxt hy hs (hG hy hy') (hG le_sup_left hz)

/-- A marking of vertical principal arrows extends to every arrow whose projection
has constant second coordinate. -/
public theorem IsExact.vertical
    (hG : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.2 = y.2 →
      E (G.map (homOfLE ((principal _).monotone hxy))))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (π _ U).2 = (π _ V).2) :
    E (G.map (homOfLE hUV)) := by
  refine h.map_of_generators E hUV fun x hx hn hxt ↦ ?_
  have ha : x.1 ≠ ⊤ := by
    intro ha
    apply hn
    change (x.1, x.2) ∈ V.val
    rw [ha, top_mem_iff_π_snd_le, ← hπ]
    exact (π_le_of_mem hx).2
  obtain ⟨y, z, hy, hy', hz, hs⟩ := strict_decomposition x.swap ha
  have hxy : x ≤ y.swap := Prod.swap_le_swap.mpr hy
  refine marked_generator h E hcancel (z := z.swap) hxt hxy ?_ (hG hxy hy') (hG le_sup_left hz)
  intro t
  exact Prod.swap_lt_swap.symm.trans ((hs t.swap).trans
    (or_congr Prod.swap_le_swap.symm Prod.swap_le_swap.symm))

end CategoryTheory.Cartesianization
