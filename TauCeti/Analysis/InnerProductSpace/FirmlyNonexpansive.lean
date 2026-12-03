/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Linarith

/-!
# Firm nonexpansiveness

For use with resolvents, `firmlyNonexpansiveOn_iff_norm_sub_sq_le_inner` bounds the squared
output distance, and `firmlyNonexpansiveOn_iff_inner_sub_sub_nonneg` expresses monotonicity of
the relation with pairs `(T x, x - T x)`. The residual map has the same property by
`firmlyNonexpansiveOn_sub_iff`, and `firmlyNonexpansiveOn_iff_lipschitzOnWith_reflection`
characterizes it by nonexpansiveness of the reflection.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- A map `T` is firmly nonexpansive on `s` if the squared distances between its values
and between the corresponding residuals sum to at most the squared input distance.
See Bauschke–Combettes, Definition 4.1(i). -/
def FirmlyNonexpansiveOn {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Unpack firm nonexpansiveness on `s` as the squared-distance inequality for
each pair of points in `s`. -/
theorem firmlyNonexpansiveOn_iff_norm_sub_sq_add_le {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {s : Set E} :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Firm nonexpansiveness is preserved under restriction of the domain. -/
theorem FirmlyNonexpansiveOn.mono {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {s t : Set E} (h : FirmlyNonexpansiveOn T s) (hst : t ⊆ s) :
    FirmlyNonexpansiveOn T t :=
  fun x hx y hy ↦ h x (hst hx) y (hst hy)

/-- The residual map is firmly nonexpansive exactly when the original map is. -/
@[simp] theorem firmlyNonexpansiveOn_sub_iff {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn (fun x ↦ x - T x) s ↔ FirmlyNonexpansiveOn T s := by
  simp only [firmlyNonexpansiveOn_iff_norm_sub_sq_add_le, sub_sub_cancel, add_comm]

/-- Every firmly nonexpansive map is nonexpansive on the same set. -/
theorem FirmlyNonexpansiveOn.lipschitzOnWith_one {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {s : Set E} (h : FirmlyNonexpansiveOn T s) : LipschitzOnWith 1 T s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h x hx y hy))

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Firm nonexpansiveness on `s` is equivalent to bounding the squared output
distance by the inner product of the input and output differences.
See Bauschke–Combettes, Proposition 4.4. -/
theorem firmlyNonexpansiveOn_iff_norm_sub_sq_le_inner (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫_ℝ := by
  rw [firmlyNonexpansiveOn_iff_norm_sub_sq_add_le]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) :=
    sub_sub_sub_comm _ _ _ _
  rw [hres, norm_sub_sq_real (x - y) (T x - T y)]
  constructor <;> intro h <;> linarith only [h]

/-- Firm nonexpansiveness on `s` is equivalent to monotonicity of the relation
`(T x, x - T x)` for `x ∈ s`: output and residual differences have nonnegative
inner product. See Bauschke–Combettes, Proposition 4.4. -/
theorem firmlyNonexpansiveOn_iff_inner_sub_sub_nonneg (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪T x - T y, (x - T x) - (y - T y)⟫_ℝ := by
  rw [firmlyNonexpansiveOn_iff_norm_sub_sq_le_inner]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) :=
    sub_sub_sub_comm _ _ _ _
  rw [hres, inner_sub_right (T x - T y) (x - y) (T x - T y), real_inner_self_eq_norm_sq,
    real_inner_comm (x - y) (T x - T y), sub_nonneg]

/-- Firm nonexpansiveness bounds the squared output distance for each pair in the set. -/
theorem FirmlyNonexpansiveOn.norm_sub_sq_le_inner {T : E → E} {s : Set E}
    (h : FirmlyNonexpansiveOn T s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖T x - T y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫_ℝ :=
  (firmlyNonexpansiveOn_iff_norm_sub_sq_le_inner T s).mp h x hx y hy

/-- Firm nonexpansiveness gives a nonnegative pairing of output and residual differences. -/
theorem FirmlyNonexpansiveOn.inner_sub_sub_nonneg {T : E → E} {s : Set E}
    (h : FirmlyNonexpansiveOn T s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ ⟪T x - T y, (x - T x) - (y - T y)⟫_ℝ :=
  (firmlyNonexpansiveOn_iff_inner_sub_sub_nonneg T s).mp h x hx y hy

/-- A map is firmly nonexpansive on a set exactly when its reflection is nonexpansive there.
See Bauschke–Combettes, Proposition 4.4. -/
theorem firmlyNonexpansiveOn_iff_lipschitzOnWith_reflection (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔ LipschitzOnWith 1 (fun x ↦ (2 : ℝ) • T x - x) s := by
  rw [firmlyNonexpansiveOn_iff_inner_sub_sub_nonneg, lipschitzOnWith_iff_dist_le_mul]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsum : (T x - T y) + ((x - T x) - (y - T y)) = x - y := by abel
  have hdiff : (2 : ℝ) • T x - x - ((2 : ℝ) • T y - y) =
      (T x - T y) - ((x - T x) - (y - T y)) := by
    simp only [two_smul]
    abel
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hdiff, ← hsum,
    norm_sub_sq_real, norm_add_sq_real]
  constructor <;> intro h <;> linarith only [h]

end TauCeti
