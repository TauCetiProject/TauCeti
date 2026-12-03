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

For use with resolvents, `FirmlyNonexpansiveOn.innerProduct_iff` characterizes
`FirmlyNonexpansiveOn` by a bound on the squared output distance.
`FirmlyNonexpansiveOn.complement_innerProduct_iff` expresses the same property as
monotonicity of the relation with pairs `(T x, x - T x)`.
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
@[simp] theorem FirmlyNonexpansiveOn_def {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {s : Set E} :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

namespace FirmlyNonexpansiveOn

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Firm nonexpansiveness on `s` is equivalent to bounding the squared output
distance by the inner product of the input and output differences.
See Bauschke–Combettes, Proposition 4.4. -/
theorem innerProduct_iff (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫_ℝ := by
  rw [FirmlyNonexpansiveOn_def]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) :=
    sub_sub_sub_comm _ _ _ _
  rw [hres, norm_sub_sq_real (x - y) (T x - T y)]
  constructor <;> intro h <;> linarith only [h]

/-- Firm nonexpansiveness on `s` is equivalent to monotonicity of the relation
`(T x, x - T x)` for `x ∈ s`: output and residual differences have nonnegative
inner product. See Bauschke–Combettes, Proposition 4.4. -/
theorem complement_innerProduct_iff (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪T x - T y, (x - T x) - (y - T y)⟫_ℝ := by
  rw [innerProduct_iff]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) :=
    sub_sub_sub_comm _ _ _ _
  rw [hres, inner_sub_right (T x - T y) (x - y) (T x - T y), real_inner_self_eq_norm_sq,
    real_inner_comm (x - y) (T x - T y), sub_nonneg]

end FirmlyNonexpansiveOn

end TauCeti
