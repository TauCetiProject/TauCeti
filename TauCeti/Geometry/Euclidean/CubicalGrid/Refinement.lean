/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.CubicalGrid.CellCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Refining closed grid cells

Subdividing each edge into `r` equal pieces indexes the children of a cell by one
offset per varying axis. Their closed carriers cover the parent, including shared
boundaries. For the triadic grids take `n = 3 ^ k` and `r = 3 ^ j`.

For positive `r`, the covering holds for any tick positions in a linear order that are
monotone up to the last tick of the refined grid. The uniform grid of the unit cube has
its ticks at `i / n`.
-/

public section

namespace TauCeti.CubicalGrid.Cell

open Finset

variable {m n q r : ℕ}

/-- The closed cell in unit cube coordinates. Fixed vertices use division so that
the zero-edge grid realizes its sole vertex at the origin. -/
def carrier (c : Cell m n q) : Set (Fin m → ℝ) :=
  {x | (∀ i : ↥c.1.val, (c.2.1 i).val ≤ n * x i ∧ n * x i ≤ (c.2.1 i).val + (1 : ℝ)) ∧
    ∀ i : ↥(c.1.valᶜ), x i = (c.2.2 i).val / (n : ℝ)}

/-- Membership amounts to interval bounds on varying axes and equality on fixed axes. -/
@[simp] theorem mem_carrier_iff (c : Cell m n q) (x : Fin m → ℝ) :
    x ∈ c.carrier ↔
      (∀ i : ↥c.1.val, (c.2.1 i).val ≤ n * x i ∧ n * x i ≤ (c.2.1 i).val + (1 : ℝ)) ∧
      ∀ i : ↥(c.1.valᶜ), x i = (c.2.2 i).val / (n : ℝ) := by rfl

/-- Subdivide the varying edges and scale the frozen vertex indices. -/
@[expose] def child (c : Cell m n q) (a : ↥c.1.val → Fin r) : Cell m (n * r) q :=
  ⟨c.1, fun i ↦ finProdFinEquiv (c.2.1 i, a i),
    fun i ↦ ⟨(c.2.2 i).val * r, Nat.lt_succ_of_le
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (c.2.2 i).isLt))⟩⟩

/-- The coordinates of a refined cell. -/
theorem child_def (c : Cell m n q) (a : ↥c.1.val → Fin r) :
    c.child a =
    ⟨c.1, fun i ↦ finProdFinEquiv (c.2.1 i, a i),
    fun i ↦ ⟨(c.2.2 i).val * r, Nat.lt_succ_of_le
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (c.2.2 i).isLt))⟩⟩ := rfl

/-- Subdivision preserves the set of varying axes. -/
@[simp] theorem child_axes (c : Cell m n q) (a : ↥c.1.val → Fin r) :
    (c.child a).1 = c.1 := rfl

/-- The varying edge index incorporates the chosen offset. -/
@[simp] theorem child_varying (c : Cell m n q) (a : ↥c.1.val → Fin r) (i : ↥c.1.val) :
    (c.child a).2.1 i = finProdFinEquiv (c.2.1 i, a i) := rfl

/-- The fixed vertex index scales by the subdivision factor. -/
@[simp] theorem child_fixed (c : Cell m n q) (a : ↥c.1.val → Fin r) (i : ↥(c.1.valᶜ)) :
    ((c.child a).2.2 i).val = (c.2.2 i).val * r := rfl

/-- Different offsets specify different cells even when their carriers meet. -/
theorem child_injective (c : Cell m n q) : Function.Injective (c.child (r := r)) := by
  intro a b h
  have he := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)
  funext i
  exact congrArg Prod.snd (finProdFinEquiv.injective (congrFun he i))

/-- Each varying axis contributes one independent choice of offset. -/
@[simp] theorem ncard_range_child (c : Cell m n q) :
    Set.ncard (Set.range (c.child (r := r))) = r ^ q := by
  rw [Set.ncard_range_of_injective c.child_injective, Nat.card_eq_fintype_card]
  simp [(mem_powersetCard.mp c.1.property).2]

/-- A triadic refinement has exactly three to the power `j * q` distinct children. -/
theorem ncard_range_child_triadic (c : Cell m n q) (j : ℕ) :
    Set.ncard (Set.range (c.child (r := 3 ^ j))) = 3 ^ (j * q) := by
  rw [ncard_range_child, pow_mul]

section Ticks

variable {α : Type*}

/-- The closed product cell whose grid has tick positions `f` along every axis. -/
def carrierOfTicks [Preorder α] (c : Cell m n q) (f : ℕ → α) : Set (Fin m → α) :=
  {x | (∀ i : ↥c.1.val, x i ∈ Set.Icc (f (c.2.1 i).val) (f ((c.2.1 i).val + 1))) ∧
    ∀ i : ↥(c.1.valᶜ), x i = f (c.2.2 i).val}

/-- Membership amounts to lying between consecutive ticks on varying axes and at a tick on
fixed axes. -/
@[simp] theorem mem_carrierOfTicks_iff [Preorder α] (c : Cell m n q) (f : ℕ → α)
    (x : Fin m → α) :
    x ∈ c.carrierOfTicks f ↔
      (∀ i : ↥c.1.val, x i ∈ Set.Icc (f (c.2.1 i).val) (f ((c.2.1 i).val + 1))) ∧
      ∀ i : ↥(c.1.valᶜ), x i = f (c.2.2 i).val := Iff.rfl

/-- For tick positions monotone up to the last tick `n * r` of the refined grid and a positive
factor `r`, a cell of the grid keeping every `r`th tick is the union of its closed children. -/
@[simp] theorem iUnion_carrierOfTicks_child [LinearOrder α] (c : Cell m n q) {f : ℕ → α}
    (hf : MonotoneOn f (Set.Iic (n * r))) (hr : 0 < r) :
    (⋃ a : ↥c.1.val → Fin r, (c.child a).carrierOfTicks f) =
      c.carrierOfTicks fun i ↦ f (i * r) := by
  have hedge (e : Fin n) (y : α) : y ∈ Set.Icc (f (e * r)) (f ((e + 1) * r)) ↔
      ∃ a : Fin r, y ∈ Set.Icc (f (a.val + r * e)) (f (a.val + r * e + 1)) := by
    have hle (j : Fin (r + 1)) : j.val + r * e ≤ n * r := by
      calc
        j.val + r * e ≤ r + r * e := Nat.add_le_add_right j.is_le _
        _ = (e + 1) * r := by ring
        _ ≤ n * r := Nat.mul_le_mul_right r e.isLt
    have hs : Monotone fun j : Fin (r + 1) ↦ f (j.val + r * e) :=
      fun i j h ↦ hf (hle i) (hle j) (Nat.add_le_add_right h _)
    rw [Nat.succ_mul, Nat.mul_comm e.val, Nat.add_comm _ r]
    simpa [Nat.succ_add] using
      hs.mem_Icc_iff_exists_mem_Icc_castSucc_succ (x := y) hr.ne'
  ext x
  simp only [Set.mem_iUnion, mem_carrierOfTicks_iff, child, finProdFinEquiv_apply_val, hedge,
    Classical.skolem, exists_and_right]

end Ticks

/-- The carrier in the unit cube has its ticks at the multiples of `1 / n`. -/
theorem carrier_eq_carrierOfTicks (c : Cell m n q) :
    c.carrier = c.carrierOfTicks fun i ↦ (i : ℝ) / n := by
  ext x
  rw [mem_carrier_iff, mem_carrierOfTicks_iff]
  refine and_congr_left' (forall_congr' fun i ↦ ?_)
  have hn : (0 : ℝ) < n := by exact_mod_cast (c.2.1 i).pos
  rw [Set.mem_Icc, div_le_iff₀' hn, le_div_iff₀' hn, Nat.cast_add_one]

/-- The parent is the union of its closed children for any positive subdivision factor. -/
@[simp] theorem iUnion_carrier_child (c : Cell m n q) (hr : 0 < r) :
    (⋃ a : ↥c.1.val → Fin r, (c.child a).carrier) = c.carrier := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hf : Monotone fun i : ℕ ↦ (i : ℝ) / (n * r : ℕ) :=
    Nat.mono_cast.div_const (Nat.cast_nonneg _)
  simp only [carrier_eq_carrierOfTicks]
  rw [iUnion_carrierOfTicks_child c (hf.monotoneOn _) hr]
  simp only [Nat.cast_mul, mul_div_mul_right _ _ hr']

end TauCeti.CubicalGrid.Cell
