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
public import Mathlib.Order.Interval.Set.LinearOrder
import TauCeti.Data.Fin.Basic

/-!
# Refining closed grid cells

Subdividing each edge into `r` equal pieces indexes the children of a cell by one
offset per varying axis. Their closed carriers cover the parent, including shared
boundaries. For the triadic grids take `n = 3 ^ k` and `r = 3 ^ j`.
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

/-- The parent is the union of its closed children for any positive subdivision factor. -/
@[simp] theorem iUnion_carrier_child (c : Cell m n q) (hr : 0 < r) :
    (⋃ a : ↥c.1.val → Fin r, (c.child a).carrier) = c.carrier := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  ext x
  rw [Set.mem_iUnion]
  simp only [carrier, Set.mem_ofPred_eq, child, finProdFinEquiv, Equiv.coe_fn_mk,
    Nat.cast_mul, Nat.cast_add, mul_div_mul_right _ _ hr'.ne']
  constructor
  · rintro ⟨a, h, hf⟩
    refine ⟨fun i ↦ ?_, hf⟩
    obtain ⟨hl, hu⟩ := h i
    have ha : ((a i).val : ℝ) + 1 ≤ r := by exact_mod_cast (a i).isLt
    exact ⟨(mul_le_mul_iff_right₀ hr').mp (by linarith [Nat.cast_nonneg (α := ℝ) (a i).val]),
      (mul_le_mul_iff_right₀ hr').mp (by linarith)⟩
  · rintro ⟨h, hf⟩
    have hex (i : ↥c.1.val) :
        ∃ a : Fin r, r * (n * x i - (c.2.1 i).val) ∈ Set.Icc (a.val : ℝ) (a.val + 1) := by
      simpa using TauCeti.exists_mem_Icc_castSucc_succ (fun j : Fin (r + 1) ↦ (j.val : ℝ))
        hr.ne' (x := r * (n * x i - (c.2.1 i).val)) (by
          simp only [Set.mem_Icc, Fin.val_zero, Nat.cast_zero, Fin.val_last]
          exact ⟨mul_nonneg hr'.le (sub_nonneg.mpr (h i).1),
            mul_le_of_le_one_right hr'.le (by linarith [(h i).2])⟩)
    choose a ha using hex
    refine ⟨a, fun i ↦ ?_, hf⟩
    constructor <;> linarith [(ha i).1, (ha i).2]

section Ticks

variable {α : Type*}

/-- The closed product cell whose grid has tick positions `f` along every axis. -/
def carrierOfTicks [Preorder α] (c : Cell m n q) (f : ℕ → α) : Set (Fin m → α) :=
  {x | (∀ i : ↥c.1.val, x i ∈ Set.Icc (f (c.2.1 i).val) (f ((c.2.1 i).val + 1))) ∧
    ∀ i : ↥(c.1.valᶜ), x i = f (c.2.2 i).val}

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

/-- For any monotone tick positions, a cell of the grid keeping every `r`th tick is the union
of its closed children. -/
theorem iUnion_carrierOfTicks_child (c : Cell m n q) {f : ℕ → α} (hf : Monotone f)
    (hr : 0 < r) :
    (⋃ a : ↥c.1.val → Fin r, (c.child a).carrierOfTicks f) =
      c.carrierOfTicks fun i ↦ f (i * r) := by
  ext x
  rw [Set.mem_iUnion]
  simp only [carrierOfTicks, Set.mem_ofPred_eq, child, finProdFinEquiv_apply_val,
    Nat.succ_mul, Nat.mul_comm r, Nat.add_comm (_ * r) r]
  constructor
  · rintro ⟨u, h, hx⟩
    exact ⟨fun i ↦ (mem_subinterval hf _ hr).mpr ⟨u i, h i⟩, hx⟩
  · rintro ⟨h, hx⟩
    choose u hu using fun i ↦ (mem_subinterval hf ((c.2.1 i).val * r) hr).mp (h i)
    exact ⟨u, hu, hx⟩

end Ticks

end TauCeti.CubicalGrid.Cell
