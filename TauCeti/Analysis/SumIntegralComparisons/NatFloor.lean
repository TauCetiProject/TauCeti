/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals of step functions of the integer part

A sequence `f : ℕ → E` defines the step function `t ↦ f ⌊t⌋₊` on the real line, constant on each
interval `[n, n + 1)`. Its integral over the half-line `(k, ∞)` is the tail `∑' j, f (j + k)` of
the series of `f`, when the step function is integrable there. Rescaling such integrals is how
tails of series are compared with integrals, for instance in the discrete form of Karamata's
theorem.

## Main results

* `TauCeti.integral_Ioi_natFloor_eq_tsum`: `∫ t in (k, ∞), f ⌊t⌋₊ = ∑' j, f (j + k)` for
  `t ↦ f ⌊t⌋₊` integrable on `(k, ∞)`.
-/

public section

open Function MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral of the step function `t ↦ f ⌊t⌋₊` over `(k, ∞)` is the tail `∑' j, f (j + k)`,
when the step function is integrable there. -/
theorem integral_Ioi_natFloor_eq_tsum {f : ℕ → E} (k : ℕ)
    (hi : IntegrableOn (fun t : ℝ ↦ f ⌊t⌋₊) (Ioi (k : ℝ))) :
    ∫ t in Ioi (k : ℝ), f ⌊t⌋₊ = ∑' j, f (j + k) := by
  set s : ℕ → Set ℝ := fun j ↦ Ico ((j + k : ℕ) : ℝ) ((j + k : ℕ) + 1)
  have hU : (⋃ j, s j) = Ici (k : ℝ) := by
    ext t
    simp only [s, mem_iUnion, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨j, hj, -⟩
      exact le_trans (by exact_mod_cast Nat.le_add_left k j) hj
    · intro ht
      have hk : k ≤ ⌊t⌋₊ := Nat.le_floor ht
      refine ⟨⌊t⌋₊ - k, ?_, ?_⟩ <;> rw [Nat.sub_add_cancel hk]
      · exact Nat.floor_le ((Nat.cast_nonneg k).trans ht)
      · exact Nat.lt_floor_add_one t
  have hd : Pairwise (Disjoint on s) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t hi hj ↦ hij ?_
    have := (Nat.floor_eq_on_Ico _ t hi).symm.trans (Nat.floor_eq_on_Ico _ t hj)
    omega
  rw [← integral_Ici_eq_integral_Ioi, ← hU, integral_iUnion (fun _ ↦ measurableSet_Ico) hd
    (by rwa [hU, integrableOn_Ici_iff_integrableOn_Ioi])]
  refine tsum_congr fun j ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by rw [Nat.floor_eq_on_Ico _ t ht],
    setIntegral_const, Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left, one_smul]

end TauCeti
