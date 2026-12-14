/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.MinCost.ReducedCost

import Mathlib.Algebra.Order.Ring.Int
import TauCeti.Combinatorics.Network.MinCost.Duality

/-!
# Minimum-cost flows on two parallel arrows

Take two vertices `false` and `true` and two parallel arrows from `false` to `true`: a cheap arrow
`false` of cost `1` and an expensive arrow `true` of cost `3`, both with bounds `0` and `1`. One
unit is sent from `false` to `true`, so the prescribed excess is `-1` at `false` and `1` at
`true`.

* The assignment `expensive`, carrying the unit on the expensive arrow, costs `3`. Its residual
  network has the cycle `cycle` made of the forward copy of the cheap arrow and the reverse copy
  of the expensive one, of residual cost `1 - 3 = -2`, so by the negative-cycle criterion it does
  not have minimum cost.
* The assignment `cheap`, carrying the unit on the cheap arrow, costs `1`. The potential with
  value `0` at `false` and `1` at `true` has dual value `1`, so `cheap` has minimum cost. By the
  negative-cycle criterion every residual cycle of `cheap` along arrows of positive residual
  capacity has nonnegative cost, while `cycle` still has cost `-2`: both of its arrows have
  residual capacity zero for `cheap`, so the positivity condition of the criterion is needed.
* By reduced-cost optimality, `potential` is a potential for the residual costs on the residual
  network of `cheap`: the forward copy of the expensive arrow gives `1 ≤ 0 + 3` and the reverse
  copy of the cheap arrow gives `0 ≤ 1 - 1`. The residual network of `expensive` has no potential.
* With `t = p true - p false`, the dual value of `p` is `t + min 0 (1 - t) + min 0 (3 - t)`. It
  equals `1`, the least cost, exactly when `1 ≤ t ≤ 3`, as strong duality predicts, and is smaller
  otherwise.
* Feasibility is needed for strong duality: with excess `0` at `false` and `1` at `true` there is
  no feasible assignment, and the dual values are unbounded above.
-/

public section

namespace TauCeti.Examples.MinCostParallelArrows

open Finset

/-! ## The network -/

/-- Two parallel arrows from `false` to `true`, indexed by `Bool`, and no other arrows. -/
abbrev Hom : Bool → Bool → Type
  | false, true => Bool
  | _, _ => Empty

instance : ∀ x y, Fintype (Hom x y)
  | false, true => inferInstanceAs (Fintype Bool)
  | false, false => inferInstanceAs (Fintype Empty)
  | true, false => inferInstanceAs (Fintype Empty)
  | true, true => inferInstanceAs (Fintype Empty)

/-- An assignment on this network is determined by its values on the two arrows. -/
def mk (a b : ℤ) : Assignment Hom ℤ
  | false, true, e => if e then b else a
  | false, false, e => nomatch e
  | true, false, e => nomatch e
  | true, true, e => nomatch e

@[simp] theorem mk_false (a b : ℤ) : mk a b (x := false) (y := true) false = a := (rfl)
@[simp] theorem mk_true (a b : ℤ) : mk a b (x := false) (y := true) true = b := (rfl)

/-- The costs: `1` on the cheap arrow and `3` on the expensive arrow. -/
abbrev cost : Assignment Hom ℤ := mk 1 3

/-- The lower bounds, zero on both arrows. -/
abbrev lower : Assignment Hom ℤ := mk 0 0

/-- The upper bounds, one on both arrows. -/
abbrev upper : Assignment Hom ℤ := mk 1 1

/-- One unit to send from `false` to `true`. -/
def demand : Bool → ℤ
  | false => -1
  | true => 1

/-- The cost of an assignment is the cost-weighted sum of its values on the two arrows. -/
theorem flowCost_mk (c₀ c₁ a b : ℤ) : flowCost (mk c₀ c₁) (mk a b) = c₀ * a + c₁ * b := by
  simp only [flowCost_def, Fintype.sum_bool]
  simp [mk, add_comm]

/-- The excess of an assignment is the total carried from `false` to `true`, with a sign. -/
theorem excessAt_mk_eq_demand_iff (a b : ℤ) : excessAt (mk a b) = demand ↔ a + b = 1 := by
  constructor
  · intro h
    have := congrFun h true
    simp only [excessAt_def, Fintype.sum_bool] at this
    simpa [mk, demand, add_comm] using this
  · intro h
    funext v
    cases v <;> simp only [excessAt_def, Fintype.sum_bool] <;> simp [mk, demand] <;> omega

/-- An assignment with values between `0` and `1` on both arrows respects the bounds. -/
theorem mk_mem_Icc {a b : ℤ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    mk a b ∈ Set.Icc lower upper := by
  constructor <;> intro x y e <;> cases x <;> cases y <;> cases e <;> simp [ha, hb]

/-- The unit sent along `b`, as a feasible assignment. -/
def unitFlow (b : Bool) : ExcessFlow lower upper demand :=
  ⟨if b then mk 0 1 else mk 1 0, by cases b <;> exact mk_mem_Icc (by simp) (by simp),
    by cases b <;> simp [excessAt_mk_eq_demand_iff]⟩

/-- The unit sent along the expensive arrow. -/
abbrev expensive : ExcessFlow lower upper demand := unitFlow true

/-- The unit sent along the cheap arrow. -/
abbrev cheap : ExcessFlow lower upper demand := unitFlow false

/-- The residual cycle through the forward copy of the cheap arrow and the reverse copy of the
expensive arrow. -/
def cycle : ArrowWalk (ResidualHom Hom) false false :=
  ((ArrowWalk.nil false).cons (Sum.inl false : ResidualHom Hom false true)).cons
    (Sum.inr true : ResidualHom Hom true false)

theorem isCycle_cycle : cycle.IsCycle := by
  simp [ArrowWalk.isCycle_def, cycle]

/-- The residual cost of `cycle` is `1 - 3 = -2`. -/
theorem walkWeight_cycle : walkWeight (residualCost cost) cycle = -2 := by
  simp [cycle]

/-! ## Optimality -/

/-- The assignment on the expensive arrow does not have minimum cost: its residual cycle `cycle`
runs along arrows of positive residual capacity and has negative cost. -/
theorem not_isMinCost_expensive : ¬IsMinCost cost expensive := by
  rw [isMinCost_iff_forall_isCycle]
  intro h
  have hpos : ∀ a ∈ cycle.arrows, 0 < residualCapacity lower upper expensive.val a.2.2 := by
    simp [cycle, ArrowWalk.arrows_cons, unitFlow]
  have := h cycle isCycle_cycle hpos
  rw [walkWeight_cycle] at this
  omega

/-- The potential with value `0` at `false` and `1` at `true`. -/
def potential : Bool → ℤ
  | false => 0
  | true => 1

/-- The assignment on the cheap arrow has minimum cost: its cost `1` is the dual value of
`potential`. -/
theorem isMinCost_cheap : IsMinCost cost cheap := by
  refine isMinCost_of_flowCost_le_dualValue (p := potential) (le_of_eq ?_)
  simp only [dualValue_def, Fintype.sum_bool]
  simp [unitFlow, flowCost_mk, potential, demand]

/-- Both arrows of `cycle` have residual capacity zero for `cheap`. So the positivity condition
of the negative-cycle criterion is needed: `cheap` has minimum cost (`isMinCost_cheap`), yet
`cycle` has negative cost (`walkWeight_cycle`). -/
theorem residualCapacity_cheap_eq_zero_of_mem_arrows_cycle :
    ∀ a ∈ cycle.arrows, residualCapacity lower upper cheap.val a.2.2 = 0 := by
  simp [cycle, ArrowWalk.arrows_cons, unitFlow]

/-- `potential` is a potential for the residual costs on the residual network of `cheap`. -/
theorem isPotential_potential_cheap :
    IsPotential (Q := PositiveHom (residualCapacity lower upper cheap.val))
      (fun _ _ a ↦ residualCost cost a.val) potential := by
  rw [isPotential_def]
  rintro u v ⟨a, ha⟩
  cases u <;> cases v <;> rcases a with e | e <;> cases e <;> simp [unitFlow, potential] at ha ⊢

/-- The residual network of `expensive` has no potential for the residual costs. -/
theorem not_exists_isPotential_expensive :
    ¬∃ p, IsPotential (Q := PositiveHom (residualCapacity lower upper expensive.val))
      (fun _ _ a ↦ residualCost cost a.val) p :=
  fun h ↦ not_isMinCost_expensive ((isMinCost_iff_exists_isPotential cost expensive).2 h)

/-! ## Duality -/

/-- With `t = p true - p false`, the dual value of `p` is `t + min 0 (1 - t) + min 0 (3 - t)`. -/
theorem dualValue_eq (p : Bool → ℤ) : dualValue lower upper cost demand p =
    (p true - p false) + min 0 (1 - (p true - p false)) + min 0 (3 - (p true - p false)) := by
  simp only [dualValue_def, Fintype.sum_bool, demand, reweight_apply, mk_false, mk_true, mul_zero,
    mul_one, Fintype.sum_empty, add_zero, zero_add]
  rw [show (1 : ℤ) + p false - p true = 1 - (p true - p false) by omega,
    show (3 : ℤ) + p false - p true = 3 - (p true - p false) by omega]
  omega

/-- The dual value of `p` is the least cost `1` exactly when `1 ≤ p true - p false ≤ 3`. -/
theorem dualValue_eq_one_iff (p : Bool → ℤ) :
    dualValue lower upper cost demand p = 1 ↔ 1 ≤ p true - p false ∧ p true - p false ≤ 3 := by
  rw [dualValue_eq, min_def, min_def]
  split_ifs <;> omega

/-- The excess `0` at `false` and `1` at `true`: one unit arrives at `true` but none leaves
`false`. -/
def unbalanced : Bool → ℤ
  | false => 0
  | true => 1

/-- No assignment has excess `unbalanced`, since the excesses of every assignment sum to zero. -/
theorem isEmpty_excessFlow_unbalanced : IsEmpty (ExcessFlow lower upper unbalanced) :=
  ⟨fun f ↦ by simpa [f.property.2, unbalanced] using sum_excessAt f.val⟩

/-- Without a feasible assignment strong duality fails: the dual values for the excess
`unbalanced` are unbounded above, the constant function `t` having dual value `t`. -/
theorem not_bddAbove_dualValue_unbalanced :
    ¬BddAbove (Set.range (dualValue lower upper cost unbalanced)) := by
  rintro ⟨M, hM⟩
  have h := hM ⟨fun _ ↦ M + 1, rfl⟩
  simp only [dualValue_def, Fintype.sum_bool] at h
  simp [unbalanced] at h

end TauCeti.Examples.MinCostParallelArrows
