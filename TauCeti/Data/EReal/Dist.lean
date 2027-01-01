/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# Values of the extended distance on the extended reals

Mathlib makes `EReal` a weak extended metric space (`instWeakEMetricSpaceEReal`), so `edist` on
`EReal`, with values in `ℝ≥0∞`, is symmetric, vanishes exactly on equal arguments and satisfies
the triangle inequality (`edist_comm`, `edist_eq_zero`, `edist_triangle`). This file computes its
values: it is `|x - y|` on real arguments and `⊤` when the arguments differ and one of them is
`⊥` or `⊤`. So `⊥` and `⊤` are isolated for this distance: a ball of finite radius around one of
them contains no other point. They are not isolated in the order topology of `EReal`, where every
neighbourhood of `⊥` or `⊤` contains real numbers. It is the coordinatewise distance from which the
distances between points of persistence diagrams are built.

## Main results

* `EReal.edist_coe_coe`: on real arguments the extended distance is `|x - y|`.
* `EReal.edist_eq_top_iff`: the extended distance is infinite exactly between distinct
  arguments one of which is infinite.
* `EReal.lt_coe_add_of_edist_lt`, `EReal.coe_sub_lt_of_edist_lt`: a point within `ε` of a point
  below (above) a real `s` lies strictly below `s + ε` (above `s - ε`).
* `EReal.edist_sub_coe_le`: subtracting `δ ≥ 0` moves an extended real by at most `δ`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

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

/-- If `a ≤ s` for a real `s` and `b` is within `ε` of `a`, then `b < s + ε`. -/
theorem lt_coe_add_of_edist_lt {a b : EReal} {s : ℝ} {ε : ℝ≥0} (h : edist a b < ε)
    (ha : a ≤ s) : b < ((s + ε : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | coe y => simp at h
    | top => simp at h
  | coe x =>
    induction b using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | coe y =>
      rw [edist_coe_coe, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at h
      have := EReal.coe_le_coe_iff.1 ha
      exact EReal.coe_lt_coe_iff.2 (by linarith [neg_abs_le (x - y)])
    | top => simp at h
  | top => exact absurd ha (by simp)

/-- If `s ≤ a` for a real `s` and `b` is within `ε` of `a`, then `s - ε < b`. -/
theorem coe_sub_lt_of_edist_lt {a b : EReal} {s : ℝ} {ε : ℝ≥0} (h : edist a b < ε)
    (ha : (s : EReal) ≤ a) : ((s - ε : ℝ) : EReal) < b := by
  by_contra hb
  push Not at hb
  have := lt_coe_add_of_edist_lt (edist_comm a b ▸ h) hb
  rw [_root_.sub_add_cancel] at this
  exact this.not_ge ha

/-- Subtracting `δ ≥ 0` moves an extended real by at most `δ`; it fixes `⊥` and `⊤`. -/
theorem edist_sub_coe_le (e : EReal) (δ : ℝ≥0) : edist (e - ((δ : ℝ) : EReal)) e ≤ δ := by
  induction e using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | top => simp
  | coe e => simp [← EReal.coe_sub, ENNReal.ofReal_coe_nnreal]

end EReal
