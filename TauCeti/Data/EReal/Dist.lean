/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak

/-!
# Values of the extended distance on the extended reals

Mathlib makes `EReal` a weak extended metric space (`instWeakEMetricSpaceEReal`), so `edist` on
`EReal`, with values in `ℝ≥0∞`, is symmetric, vanishes exactly on equal arguments and satisfies
the triangle inequality (`edist_comm`, `edist_eq_zero`, `edist_triangle`). This file computes its
values: it is `|x - y|` on real arguments and `⊤` when the arguments differ and one of them is
`⊥` or `⊤`, so `⊥` and `⊤` are isolated points. It is the coordinatewise distance from which the
distances between points of persistence diagrams are built.

## Main results

* `EReal.edist_coe_coe`: on real arguments the extended distance is `|x - y|`.
* `EReal.edist_eq_top_iff`: the extended distance is infinite exactly between distinct
  arguments one of which is infinite.
-/

public section

noncomputable section

open scoped ENNReal

namespace EReal

/-- On real arguments the extended distance on `EReal` is `|x - y|`. -/
@[simp]
theorem edist_coe_coe (x y : ℝ) : edist (x : EReal) y = ENNReal.ofReal |x - y| := by
  rw [← Real.dist_eq, ← edist_dist]
  rfl

/-- `⊤` is at infinite distance from every real. -/
@[simp]
theorem edist_top_coe (x : ℝ) : edist (⊤ : EReal) x = ⊤ :=
  rfl

/-- Every real is at infinite distance from `⊤`. -/
@[simp]
theorem edist_coe_top (x : ℝ) : edist (x : EReal) ⊤ = ⊤ :=
  rfl

/-- `⊥` is at infinite distance from every real. -/
@[simp]
theorem edist_bot_coe (x : ℝ) : edist (⊥ : EReal) x = ⊤ :=
  rfl

/-- Every real is at infinite distance from `⊥`. -/
@[simp]
theorem edist_coe_bot (x : ℝ) : edist (x : EReal) ⊥ = ⊤ :=
  rfl

/-- `⊤` and `⊥` are at infinite distance. -/
@[simp]
theorem edist_top_bot : edist (⊤ : EReal) ⊥ = ⊤ :=
  rfl

/-- `⊥` and `⊤` are at infinite distance. -/
@[simp]
theorem edist_bot_top : edist (⊥ : EReal) ⊤ = ⊤ :=
  rfl

/-- The extended distance on `EReal` is infinite exactly between distinct arguments one of which
is infinite. -/
theorem edist_eq_top_iff {a b : EReal} :
    edist a b = ⊤ ↔ a ≠ b ∧ (a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥) := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp

end EReal
