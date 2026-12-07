/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Firm nonexpansiveness on seminormed groups

`FirmlyNonexpansiveOn` uses only the squared distances between inputs, outputs, and residuals.
It is preserved by domain restriction (`FirmlyNonexpansiveOn.mono`) and by passing to the
residual map (`FirmlyNonexpansiveOn_sub_iff`), and implies nonexpansiveness
(`FirmlyNonexpansiveOn.lipschitzOnWith_one`).
-/

public section

namespace TauCeti

/-- A map `T` is firmly nonexpansive on `s` if the squared distances between its values
and between the corresponding residuals sum to at most the squared input distance.
See Bauschke–Combettes, Definition 4.1(i). -/
def FirmlyNonexpansiveOn {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Unpack firm nonexpansiveness on `s` as the squared-distance inequality for
each pair of points in `s`. -/
theorem FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le {E : Type*} [SeminormedAddCommGroup E]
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
@[simp] theorem FirmlyNonexpansiveOn_sub_iff {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn (fun x ↦ x - T x) s ↔ FirmlyNonexpansiveOn T s := by
  rw [FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le, FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le]
  simp only [sub_sub_cancel, add_comm]

/-- Every firmly nonexpansive map is nonexpansive on the same set. -/
theorem FirmlyNonexpansiveOn.lipschitzOnWith_one {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {s : Set E} (h : FirmlyNonexpansiveOn T s) : LipschitzOnWith 1 T s := by
  refine LipschitzOnWith.mk_one fun x hx y hy ↦ ?_
  simp only [dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h x hx y hy))

end TauCeti
