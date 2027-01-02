/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Interpolation

/-!
# Meets of interpolated shapes

For a chain of shapes lying in all the specified boxes, the interpolation
formula separates into two monotone factors. This gives the meet equation
needed for the pullback test on rectangles.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.32.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Cartesianization.Shape

variable {P : Type u} [LinearOrder P] [OrderTop P] [OrderBot P] [Finite P]
    {I : Type v} [LinearOrder I]

/-- Every shape in the chain lies in every box specified by the two chains of points. -/
def InBox (p q : I →o P) (x : I →o Shape (P × P)) : Prop :=
  ∀ i j, principal _ (p i, ⊥) ⊓ principal _ (⊥, q i) ≤ x j ∧ π _ (x j) ≤ (p i, q i)

variable {p q : I →o P} {x : I →o Shape (P × P)}

/-- The simultaneous box condition is stable under reindexing. -/
lemma InBox.comp (h : InBox p q x) {J : Type*} [LinearOrder J] (e : J →o I) :
    InBox (p.comp e) (q.comp e) (x.comp e) :=
  fun i j ↦ h (e i) (e j)

/-- The simultaneous box condition is preserved by a monotone change of the indexing chain. -/
lemma InBox.map (h : InBox p q x) {R : Type w} [LinearOrder R] [OrderTop R] [OrderBot R]
    [Finite R] (d : P →o R) :
    InBox (d.comp p) (d.comp q) ((Shape.map (d.prodMap d)).comp x) := by
  intro i j
  obtain ⟨h₁, h₂⟩ := h i j
  constructor
  · have e := (Shape.map (d.prodMap d)).monotone h₁
    rw [Shape.map_inf, map_principal, map_principal] at e
    refine le_trans ?_ e
    exact inf_le_inf ((principal (R × R)).monotone ⟨le_rfl, bot_le⟩)
      ((principal (R × R)).monotone ⟨bot_le, le_rfl⟩)
  · change π _ (Shape.map (d.prodMap d) (x j)) ≤ _
    rw [π_map _ (fun a b ↦ Prod.ext (d.monotone.map_inf a.1 b.1) (d.monotone.map_inf a.2 b.2))]
    exact (d.prodMap d).monotone h₂

private lemma cross_le (h : InBox p q x) (i j : I) :
    (x i ⊔ principal _ (⊥, q i)) ⊓ (x j ⊔ principal _ (p j, ⊥)) ≤ x i ⊔ x j := by
  rw [inf_sup_right, inf_sup_left (principal _ (⊥, q i))]
  refine sup_le (inf_le_left.trans le_sup_left)
    (sup_le (inf_le_right.trans le_sup_right) ?_)
  rw [inf_comm]
  refine le_trans ?_ ((h (max i j) i).1.trans le_sup_left)
  exact inf_le_inf ((principal _).monotone ⟨p.monotone (le_max_right _ _), le_rfl⟩)
    ((principal _).monotone ⟨le_rfl, q.monotone (le_max_left _ _)⟩)

/-- Inside a common box, interpolation separates into two factors, one for each index. -/
lemma InBox.interpolate_eq (h : InBox p q x) (i j : I) :
    interpolate (p j) (q i) (x i) (x j) =
      (x i ⊔ principal _ (⊥, q i)) ⊓ (x j ⊔ principal _ (p j, ⊥)) := by
  rw [interpolate, sup_eq_left.mpr (h i j).2.2, sup_eq_left.mpr (h j i).2.1,
    inf_eq_left.mpr (cross_le h i j)]

/-- In a simultaneous box, interpolation sends the initial corner of a rectangle
to the meet of the two adjacent corners. -/
lemma InBox.interpolate_inf (h : InBox p q x) {i i' j j' : I} (hi : i ≤ i') (hj : j ≤ j') :
    interpolate (p j) (q i) (x i) (x j) =
      interpolate (p j') (q i) (x i) (x j') ⊓ interpolate (p j) (q i') (x i') (x j) := by
  simp only [h.interpolate_eq]
  have ha : (⊥, q i) ≤ ((⊥, q i') : P × P) := ⟨le_rfl, q.monotone hi⟩
  have hb : (p j, ⊥) ≤ ((p j', ⊥) : P × P) := ⟨p.monotone hj, le_rfl⟩
  rw [inf_inf_inf_comm, inf_eq_left.mpr (sup_le_sup (x.monotone hi) ((principal _).monotone ha)),
    inf_eq_right.mpr (sup_le_sup (x.monotone hj) ((principal _).monotone hb))]

end CategoryTheory.Cartesianization.Shape
