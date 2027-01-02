/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.UpperSetBoxes
import Mathlib.Order.Minimal

/-!
# Parameters of boxes containing a chain

The boxes containing a chain of upper sets are determined by its first and last
vertices. Their parameters are closed under binary meets, so in a finite grid
every nonempty set of such parameters has a least element.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35.
-/

@[expose] public section

open Simplicial Opposite

universe u

namespace CategoryTheory.nerve

section

variable {P : Type u} [Preorder P] [OrderTop P] [OrderBot P]
  {x x' y y' : Set.Iic (UpperSet.Ici (⊤ : P × P))}

/-- For `x ≤ y`, the parameters of the boxes containing the interval from `x` to `y`. -/
def boxParameters (x y : Set.Iic (UpperSet.Ici (⊤ : P × P))) : Set (P × P) :=
  {a | upperSetBoxLower P a ≤ x ∧ y ≤ upperSetBoxUpper P a}

/-- Shortening the interval enlarges the set of admissible parameters. -/
lemma boxParameters_mono (h : x ≤ x') (h' : y' ≤ y) :
    boxParameters x y ⊆ boxParameters x' y' :=
  fun _ ha ↦ ⟨ha.1.trans h, h'.trans ha.2⟩

-- Use the category of the product preorder for the order embedding below.
attribute [local instance high] Preorder.smallCategory

/-- The full subcomplex of the nerve of the grid spanned by the box parameters. -/
def boxParameterNerve (x y : Set.Iic (UpperSet.Ici (⊤ : P × P))) :
    (nerve (P × P)).Subcomplex :=
  SSet.Subcomplex.range
    (nerveMap (OrderEmbedding.subtype (· ∈ boxParameters x y)).monotone.functor)

/-- A parameter chain belongs to the subcomplex exactly when every parameter is admissible. -/
lemma mem_boxParameterNerve_iff {n : ℕ} (s : (nerve (P × P)) _⦋n⦌) :
    s ∈ (boxParameterNerve x y).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), s.obj i ∈ boxParameters x y := by
  refine (mem_range_nerveMap_app_iff (OrderEmbedding.subtype (· ∈ boxParameters x y)) s).trans ?_
  simp

/-- Shortening the interval induces an inclusion of the parameter nerves. -/
lemma boxParameterNerve_mono (h : x ≤ x') (h' : y' ≤ y) :
    boxParameterNerve x y ≤ boxParameterNerve x' y' := by
  rintro ⟨⟨n⟩⟩ s hs
  exact (mem_boxParameterNerve_iff s).mpr fun i ↦
    boxParameters_mono h h' ((mem_boxParameterNerve_iff s).mp hs i)

end

variable {P : Type u} [LinearOrder P] [OrderTop P] [OrderBot P]
  {x y : Set.Iic (UpperSet.Ici (⊤ : P × P))}

/-- The meet of two parameters still gives a box containing the same interval. -/
lemma inf_mem_boxParameters {a b : P × P}
    (ha : a ∈ boxParameters x y) (hb : b ∈ boxParameters x y) :
    a ⊓ b ∈ boxParameters x y := by
  obtain ⟨ha₁, ha₂⟩ := le_upperSetBoxUpper_iff.mp ha.2
  obtain ⟨hb₁, hb₂⟩ := le_upperSetBoxUpper_iff.mp hb.2
  refine ⟨((upperSetBoxLower P).monotone inf_le_left).trans ha.1,
    le_upperSetBoxUpper_iff.mpr ⟨?_, ?_⟩⟩
  · change (min a.1 b.1, ⊤) ∈ y.val
    rcases min_choice a.1 b.1 with h | h <;> rw [h] <;> assumption
  · change (⊤, min a.2 b.2) ∈ y.val
    rcases min_choice a.2 b.2 with h | h <;> rw [h] <;> assumption

/-- Whenever a box exists, there is a least parameter among all such boxes. -/
lemma exists_isLeast_boxParameters [WellFoundedLT P] (h : (boxParameters x y).Nonempty) :
    ∃ a, IsLeast (boxParameters x y) a := by
  obtain ⟨a, ha, hmin⟩ := exists_minimal_of_wellFoundedLT (· ∈ boxParameters x y) h
  exact ⟨a, ha, fun _ hb ↦ (hmin (inf_mem_boxParameters ha hb) inf_le_left).trans inf_le_right⟩

end CategoryTheory.nerve
