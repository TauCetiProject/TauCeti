/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The extended distance on the extended reals

The extended distance `eRealDist a b` on `EReal`, with values in `ℝ≥0∞`, is `|a - b|` on real
arguments, `0` on equal arguments and `⊤` when the arguments differ and one of them is `⊥` or `⊤`.
It is symmetric, vanishes exactly on equal arguments and satisfies the triangle inequality, so it
is an extended metric on `EReal` in which `⊥` and `⊤` are isolated points. It is the
coordinatewise distance from which the distances between points of persistence diagrams are built.

## Main definitions

* `TauCeti.eRealDist a b`: the extended distance on `EReal`.

## Main results

* `TauCeti.eRealDist_comm`: the extended distance is symmetric.
* `TauCeti.eRealDist_eq_zero`: the extended distance vanishes exactly on equal arguments.
* `TauCeti.eRealDist_eq_top_iff`: the extended distance is infinite exactly between distinct
  arguments one of which is infinite.
* `TauCeti.eRealDist_triangle`: the triangle inequality.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

/-- The extended distance on `EReal`: `0` on equal arguments, `⊤` when the arguments differ and
one of them is `⊥` or `⊤`, and `|a - b|` on real arguments. -/
def eRealDist (a b : EReal) : ℝ≥0∞ :=
  if a = b then 0
  else if a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥ then ⊤ else ENNReal.ofReal |a.toReal - b.toReal|

/-- Every extended real is at distance `0` from itself. -/
@[simp]
theorem eRealDist_self (a : EReal) : eRealDist a a = 0 := by
  simp [eRealDist]

/-- On real arguments the extended distance is `|x - y|`. -/
@[simp]
theorem eRealDist_coe_coe (x y : ℝ) : eRealDist x y = ENNReal.ofReal |x - y| := by
  by_cases h : x = y
  · simp [h]
  · simp [eRealDist, h]

/-- `⊤` is at infinite distance from every real. -/
@[simp]
theorem eRealDist_top_coe (x : ℝ) : eRealDist ⊤ x = ⊤ := by
  simp [eRealDist]

/-- Every real is at infinite distance from `⊤`. -/
@[simp]
theorem eRealDist_coe_top (x : ℝ) : eRealDist x ⊤ = ⊤ := by
  simp [eRealDist]

/-- `⊥` is at infinite distance from every real. -/
@[simp]
theorem eRealDist_bot_coe (x : ℝ) : eRealDist ⊥ x = ⊤ := by
  simp [eRealDist]

/-- Every real is at infinite distance from `⊥`. -/
@[simp]
theorem eRealDist_coe_bot (x : ℝ) : eRealDist x ⊥ = ⊤ := by
  simp [eRealDist]

/-- `⊤` and `⊥` are at infinite distance. -/
@[simp]
theorem eRealDist_top_bot : eRealDist ⊤ ⊥ = ⊤ := by
  simp [eRealDist]

/-- `⊥` and `⊤` are at infinite distance. -/
@[simp]
theorem eRealDist_bot_top : eRealDist ⊥ ⊤ = ⊤ := by
  simp [eRealDist]

/-- The extended distance on `EReal` is infinite exactly between distinct arguments one of which
is infinite. -/
theorem eRealDist_eq_top_iff {a b : EReal} :
    eRealDist a b = ⊤ ↔ a ≠ b ∧ (a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥) := by
  unfold eRealDist
  split_ifs <;> simp_all

/-- The extended distance on `EReal` is symmetric. -/
theorem eRealDist_comm (a b : EReal) : eRealDist a b = eRealDist b a := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [abs_sub_comm]

/-- The extended distance on `EReal` vanishes exactly on equal arguments. -/
@[simp]
theorem eRealDist_eq_zero {a b : EReal} : eRealDist a b = 0 ↔ a = b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [sub_eq_zero]

/-- **Triangle inequality** for the extended distance on `EReal`. -/
theorem eRealDist_triangle (a b c : EReal) : eRealDist a c ≤ eRealDist a b + eRealDist b c := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> induction c using EReal.rec
  case coe.coe.coe x y z =>
    simpa only [eRealDist_coe_coe, edist_dist, Real.dist_eq] using edist_triangle x y z
  all_goals simp

end TauCeti
