/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.CubicalGrid.CellCount
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Refinement of cubical grid cells

A grid is placed by giving the position of each tick along an axis. Keeping every
`r`th tick gives the coarse grid. Refining one cell keeps its fixed axes and chooses
one of `r` subintervals independently along each varying axis.
-/

public section

namespace TauCeti.CubicalGrid.Cell

variable {m n q r : ℕ}

/-- The distinct fine cells inside a coarse cell, indexed by offsets on its varying axes. -/
def refine (c : Cell m n q) (r : ℕ) : (↥c.1.val → Fin r) ↪ Cell m (n * r) q where
  toFun u := ⟨c.1, fun i ↦ finProdFinEquiv (c.2.1 i, u i),
    fun i ↦ ⟨r * (c.2.2 i).val, Nat.lt_succ_of_le (by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right r (Nat.le_of_lt_succ (c.2.2 i).isLt))⟩⟩
  inj' := by
    intro u v h
    obtain ⟨_, he⟩ := Sigma.mk.inj h
    have he' := congrArg Prod.fst (eq_of_heq he)
    exact funext fun i ↦ congrArg Prod.snd (finProdFinEquiv.injective (congrFun he' i))

/-- Refinement by a factor of `r` produces exactly `r ^ q` cells of dimension `q`. -/
theorem ncard_range_refine (c : Cell m n q) (r : ℕ) :
    (Set.range (c.refine r)).ncard = r ^ q := by
  rw [Set.ncard_range_of_injective (c.refine r).injective, Nat.card_eq_fintype_card]
  simp [(Finset.mem_powersetCard.mp c.1.property).2]

variable {α : Type*}

/-- The closed product cell with tick positions given by `f`. -/
def carrier [Preorder α] (c : Cell m n q) (f : ℕ → α) : Set (Fin m → α) :=
  {x | (∀ i, x i.val ∈ Set.Icc (f (c.2.1 i).val) (f ((c.2.1 i).val + 1))) ∧
    ∀ i, x i.val = f (c.2.2 i).val}

variable [LinearOrder α]

private theorem mem_subinterval {f : ℕ → α} (hf : Monotone f) (a : ℕ)
    (hr : 0 < r) {x : α} :
    x ∈ Set.Icc (f a) (f (r + a)) ↔
      ∃ i : Fin r, x ∈ Set.Icc (f (i.val + a)) (f (i.val + a + 1)) := by
  constructor
  · induction r, hr using Nat.le_induction with
    | base => simp [Nat.add_comm 1]
    | succ k _ ih =>
      intro h
      rcases Set.Icc_subset_Icc_union_Icc (b := f (k + a)) h with h | h
      · obtain ⟨i, hi⟩ := ih h
        exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, by simpa [Nat.succ_add] using h⟩
  · rintro ⟨i, h₁, h₂⟩
    exact ⟨(hf (by omega)).trans h₁, h₂.trans (hf (by omega))⟩

/-- A coarse cell is the union of its fine cells, including their boundaries.
For the triadic grid at level `k` refined by `j` levels, take `n = 3 ^ k`,
`r = 3 ^ j` and `f i = i / 3 ^ (k + j)` in the reals. -/
theorem carrier_eq_iUnion_refine (c : Cell m n q) {f : ℕ → α} (hf : Monotone f)
    (hr : 0 < r) :
    c.carrier (fun i ↦ f (r * i)) = ⋃ u, (c.refine r u).carrier f := by
  ext x
  rw [Set.mem_iUnion]
  simp only [carrier, Set.mem_ofPred_eq, Nat.mul_succ, Nat.add_comm (r * _) r]
  constructor
  · rintro ⟨h, hx⟩
    choose u hu using fun i ↦ (mem_subinterval hf (r * (c.2.1 i).val) hr).mp
      (h i)
    exact ⟨u, hu, hx⟩
  · rintro ⟨u, h, hx⟩
    refine ⟨fun i ↦ ?_, hx⟩
    exact (mem_subinterval hf _ hr).mpr ⟨u i, h i⟩

end TauCeti.CubicalGrid.Cell
