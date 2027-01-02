/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Truncation inequalities in unbundled ordered monoids

Truncation `x ↦ x ⊓ b` at a nonnegative height `b` is subadditive on nonnegative elements as soon
as addition distributes over infima on both sides: `w ⊓ b ≤ u ⊓ b + v ⊓ b` whenever `w ≤ u + v`.
This applies to linear orders in which addition is monotone on both sides, and to lattice-ordered
groups (`TauCeti.add_inf_le_inf_add_inf_of_nonneg`).

## Main results

* `TauCeti.inf_le_inf_add_inf_of_nonneg`: truncation is subadditive on nonnegative elements when
  addition distributes over infima.
* `TauCeti.min_le_min_add_min`: truncation at a height `0 ≤ b` is subadditive on nonnegative
  elements of a linear order, `min w b ≤ min u b + min v b` for `w ≤ u + v`.
-/

public section

namespace TauCeti

/-- If addition distributes over infima on both sides, truncation at a nonnegative height `b` is
subadditive on nonnegative elements: `w ⊓ b ≤ u ⊓ b + v ⊓ b` whenever `w ≤ u + v`. -/
theorem inf_le_inf_add_inf_of_nonneg {α : Type*} [AddZeroClass α] [SemilatticeInf α]
    (hadd_inf : ∀ a b c : α, a + b ⊓ c = (a + b) ⊓ (a + c))
    (hinf_add : ∀ a b c : α, a ⊓ b + c = (a + c) ⊓ (b + c))
    {u v w b : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hw : w ≤ u + v) :
    w ⊓ b ≤ u ⊓ b + v ⊓ b := by
  have : AddLeftMono α := ⟨fun a b c h ↦ by
    simpa only [inf_eq_left.2 h, left_eq_inf] using hadd_inf a b c⟩
  have : AddRightMono α := ⟨fun c a b h ↦ by
    simpa only [Function.swap, inf_eq_left.2 h, left_eq_inf] using hinf_add a b c⟩
  rw [hinf_add, hadd_inf]
  exact le_inf (inf_le_inf hw (le_add_of_nonneg_left hu))
    (inf_le_right.trans (le_add_of_nonneg_right (le_inf hv hb)))

/-- Truncation at a nonnegative height `b` is subadditive on nonnegative elements:
`min w b ≤ min u b + min v b` whenever `w ≤ u + v`. -/
theorem min_le_min_add_min {α : Type*} [AddZeroClass α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {u v w b : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hw : w ≤ u + v) : min w b ≤ min u b + min v b :=
  inf_le_inf_add_inf_of_nonneg (fun a _ _ ↦ (add_right_mono (a := a)).map_min)
    (fun _ _ c ↦ (add_left_mono (a := c)).map_min) hu hv hb hw

end TauCeti
