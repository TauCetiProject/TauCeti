/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products and sums of indicator functions

A finite product of `{0, 1}`-valued indicators has absolute value at most one
(`Finset.abs_prod_indicator_le_one`). A sum over `s` of a function of the indicator of a point
`a ∈ s` takes one value at `a` and another at the remaining `#s - 1` points
(`Finset.sum_apply_indicator_singleton`).

Layer-cake step functions: for `g : β → ℝ` and a step `h > 0`, the step function
`a + ∑_{j < k} h 1{a + (j + 1) h ≤ g x}` of the superlevel sets of `g` at the levels
`a + (j + 1) h` is at most `max (g x) a` (`TauCeti.add_sum_mul_indicator_preimage_Ici_le`), and
adding one more step `h` bounds `g x` strictly from above as soon as `g x < a + (k + 1) h`
(`TauCeti.lt_add_sum_mul_indicator_preimage_Ici`).
-/

public section

namespace Finset

/-- A finite product of `{0, 1}`-valued indicators of coordinates has absolute value at most
one. -/
theorem abs_prod_indicator_le_one {ι β : Type*} (s : Finset ι) (f : ι → β) (B : ι → Set β) :
    |∏ i ∈ s, (B i).indicator (fun _ => (1 : ℝ)) (f i)| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ ∏ i ∈ s, (B i).indicator (fun _ => (1 : ℝ)) (f i) :=
    Finset.prod_nonneg fun i _ => Set.indicator_apply_nonneg fun _ => zero_le_one
  rw [abs_of_nonneg h0]
  exact Finset.prod_le_one₀ (fun i _ => Set.indicator_apply_nonneg fun _ => zero_le_one)
    fun i _ => Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one

/-- The sum over `s` of a function `g` of the indicator `f 1_{a}` of a point `a ∈ s` is `g (f a)`
plus `#s - 1` copies of `g 0`. -/
theorem sum_apply_indicator_singleton {ι N M : Type*} [Zero N] [AddCommMonoid M] {s : Finset ι}
    {a : ι} (ha : a ∈ s) (f : ι → N) (g : N → M) :
    ∑ i ∈ s, g (({a} : Set ι).indicator f i) = g (f a) + (#s - 1) • g 0 := by
  classical
  rw [← add_sum_erase s _ ha, Set.indicator_of_mem (Set.mem_singleton a), ← card_erase_of_mem ha,
    ← sum_const]
  exact congrArg _ (sum_congr rfl fun i hi => by
    rw [Set.indicator_of_notMem (by simpa using ne_of_mem_erase hi)])

end Finset

namespace TauCeti

open Set

/-- Peeling off the first level `a + h` of the layer-cake step function of `g` leaves the step
function at the levels `a + h + (j + 1) h`. -/
theorem sum_range_succ_mul_indicator_preimage_Ici {β : Type*} (g : β → ℝ) (x : β) (h a : ℝ)
    (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), h * (g ⁻¹' Ici (a + (j + 1) * h)).indicator 1 x =
      ∑ j ∈ Finset.range k, h * (g ⁻¹' Ici (a + h + (j + 1) * h)).indicator 1 x +
        h * (g ⁻¹' Ici (a + h)).indicator 1 x := by
  rw [Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlevel : a + (((j + 1 : ℕ) : ℝ) + 1) * h = a + h + (j + 1) * h := by push_cast; ring
    rw [hlevel]
  · simp

/-- Upper layer-cake bound: below `a + (k + 1) h`, a value `g x` lies strictly below the step
function `a + h + ∑_{j < k} h 1{a + (j + 1) h ≤ g x}`. -/
theorem lt_add_sum_mul_indicator_preimage_Ici {β : Type*} (g : β → ℝ) (x : β) {h : ℝ}
    (hh : 0 < h) : ∀ (k : ℕ) (a : ℝ), g x < a + (k + 1) * h →
      g x < a + h + ∑ j ∈ Finset.range k, h * (g ⁻¹' Ici (a + (j + 1) * h)).indicator 1 x
  | 0, a, hv => by simpa using hv
  | k + 1, a, hv => by
    rw [sum_range_succ_mul_indicator_preimage_Ici]
    by_cases hav : a + h ≤ g x
    · have := lt_add_sum_mul_indicator_preimage_Ici g x hh k (a + h)
        (by push_cast at hv; linarith)
      rw [indicator_of_mem (mem_preimage.2 (mem_Ici.2 hav)), Pi.one_apply, mul_one]
      linarith
    · have : 0 ≤ ∑ j ∈ Finset.range k, h * (g ⁻¹' Ici (a + h + (j + 1) * h)).indicator 1 x :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg hh.le (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [indicator_of_notMem (fun hv' ↦ hav (mem_Ici.1 (mem_preimage.1 hv'))), mul_zero]
      linarith

/-- Lower layer-cake bound: the step function `a + ∑_{j < k} h 1{a + (j + 1) h ≤ g x}` is at most
`max (g x) a`. -/
theorem add_sum_mul_indicator_preimage_Ici_le {β : Type*} (g : β → ℝ) (x : β) {h : ℝ}
    (hh : 0 < h) : ∀ (k : ℕ) (a : ℝ),
      a + ∑ j ∈ Finset.range k, h * (g ⁻¹' Ici (a + (j + 1) * h)).indicator 1 x ≤ max (g x) a
  | 0, a => by simp
  | k + 1, a => by
    have := add_sum_mul_indicator_preimage_Ici_le g x hh k (a + h)
    rw [sum_range_succ_mul_indicator_preimage_Ici]
    by_cases hav : a + h ≤ g x
    · rw [indicator_of_mem (mem_preimage.2 (mem_Ici.2 hav)), Pi.one_apply, mul_one]
      rw [max_eq_left hav] at this
      rw [max_eq_left (by linarith)]
      linarith
    · rw [indicator_of_notMem (fun hv' ↦ hav (mem_Ici.1 (mem_preimage.1 hv'))), mul_zero]
      rw [max_eq_right (by linarith)] at this
      linarith [le_max_right (g x) a]

end TauCeti
