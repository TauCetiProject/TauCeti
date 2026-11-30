/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Wenzl's positive-real parameter set

This file defines Wenzl's positive-real projection parameter set `TauCeti.wenzlPositiveSet` for
`Q > 0` and records its interval inclusion, inversion, and complement symmetries, together with the
Markov-parameter conversion `TauCeti.mul_markovParam_proj_eq`.

## Main definitions

* `TauCeti.wenzlPositiveSet Q`: Wenzl's positive-real projection parameter set, the closed interval
  between `1 / (1 + Q)` and `Q / (1 + Q)` union `{wenzlParam d Q | d ≠ 0}`.

## Main results

* `TauCeti.wenzlPositiveSet_inv` and `TauCeti.one_sub_mem_wenzlPositiveSet_iff`: symmetries of
  `wenzlPositiveSet Q` (`mem_wenzlPositiveSet_iff`, `wenzlParam_mem_wenzlPositiveSet`).
* `TauCeti.mul_markovParam_proj_eq`: converting a real projection parameter to the scaled Markov
  parameter `q * z` in `ℂ`.
-/

public section

open Finset

namespace TauCeti

/-- **Wenzl's positive-real projection parameter set** for `Q > 0`: the closed interval between
`1 / (1 + Q)` and `Q / (1 + Q)` union `{wenzlParam d Q | d ≠ 0}`. -/
noncomputable def wenzlPositiveSet (Q : ℝ) : Set ℝ :=
  Set.Icc (min (1 / (1 + Q)) (Q / (1 + Q))) (max (1 / (1 + Q)) (Q / (1 + Q))) ∪
    {η | ∃ d : ℤ, d ≠ 0 ∧ η = wenzlParam d Q}

/-- Characterization of membership in `wenzlPositiveSet Q`. -/
theorem mem_wenzlPositiveSet_iff {Q η : ℝ} :
    η ∈ wenzlPositiveSet Q ↔
      η ∈ Set.Icc (min (1 / (1 + Q)) (Q / (1 + Q))) (max (1 / (1 + Q)) (Q / (1 + Q))) ∨
        ∃ d : ℤ, d ≠ 0 ∧ η = wenzlParam d Q := Iff.rfl

/-- Every nonzero integer parameter `wenzlParam d Q` lies in `wenzlPositiveSet Q`. -/
theorem wenzlParam_mem_wenzlPositiveSet {d : ℤ} (hd : d ≠ 0) (Q : ℝ) :
    wenzlParam d Q ∈ wenzlPositiveSet Q := Or.inr ⟨d, hd, rfl⟩

/-- When `1 ≤ Q`, `[1 / (1 + Q), Q / (1 + Q)] ⊆ wenzlPositiveSet Q`. -/
theorem mem_wenzlPositiveSet_of_mem_Icc_of_one_le {Q : ℝ} (hQ : 1 ≤ Q) {η : ℝ}
    (hη : η ∈ Set.Icc (1 / (1 + Q)) (Q / (1 + Q))) : η ∈ wenzlPositiveSet Q :=
  have hle : 1 / (1 + Q) ≤ Q / (1 + Q) := div_le_div_of_nonneg_right hQ (by linarith)
  Or.inl ⟨(min_eq_left hle).symm ▸ hη.1, (max_eq_right hle).symm ▸ hη.2⟩

/-- When `0 ≤ Q ≤ 1`, `[Q / (1 + Q), 1 / (1 + Q)] ⊆ wenzlPositiveSet Q`. -/
theorem mem_wenzlPositiveSet_of_mem_Icc_of_le_one {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) {η : ℝ}
    (hη : η ∈ Set.Icc (Q / (1 + Q)) (1 / (1 + Q))) : η ∈ wenzlPositiveSet Q :=
  have hle : Q / (1 + Q) ≤ 1 / (1 + Q) := div_le_div_of_nonneg_right hQ1 (by linarith)
  Or.inl ⟨(min_eq_right hle).symm ▸ hη.1, (max_eq_left hle).symm ▸ hη.2⟩

/-- Inversion symmetry `wenzlPositiveSet Q⁻¹ = wenzlPositiveSet Q` for `0 < Q`. -/
@[simp] theorem wenzlPositiveSet_inv {Q : ℝ} (hQ : 0 < Q) :
    wenzlPositiveSet Q⁻¹ = wenzlPositiveSet Q := by
  have h1 : 1 / (1 + Q⁻¹) = Q / (1 + Q) := by field_simp; ring
  have h2 : Q⁻¹ / (1 + Q⁻¹) = 1 / (1 + Q) := by field_simp; ring
  ext η; simp [mem_wenzlPositiveSet_iff, h1, h2, min_comm (Q / (1 + Q)),
    max_comm (Q / (1 + Q)), wenzlParam_inv]

/-- Complement symmetry `1 - η ∈ wenzlPositiveSet Q ↔ η ∈ wenzlPositiveSet Q` for `0 < Q`. -/
@[simp] theorem one_sub_mem_wenzlPositiveSet_iff {Q : ℝ} (hQ : 0 < Q) {η : ℝ} :
    1 - η ∈ wenzlPositiveSet Q ↔ η ∈ wenzlPositiveSet Q := by
  suffices h : ∀ x ∈ wenzlPositiveSet Q, 1 - x ∈ wenzlPositiveSet Q from ⟨fun hx ↦ by
    simpa using h (1 - η) hx, h η⟩
  rintro x (hx | ⟨d, hd, rfl⟩)
  · have hmm : min (1 / (1 + Q)) (Q / (1 + Q)) + max (1 / (1 + Q)) (Q / (1 + Q)) = 1 :=
      (min_add_max _ _).trans (by have : 1 + Q ≠ 0 := by { linarith }; field_simp)
    exact Or.inl ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · refine Or.inr ⟨-d, neg_ne_zero.mpr hd, ?_⟩; linarith [wenzlParam_add_wenzlParam_neg (mul_ne_zero
      (by linarith : 1 + Q ≠ 0) (sum_pos (fun i _ ↦ pow_pos hQ i) (nonempty_range_iff.mpr
        (Int.natAbs_ne_zero.mpr hd))).ne')]

/-- Converting projection parameter `η` to `q * z`:
`q * (q * η - q⁻¹ * (1 - η)) = (1 + Q) * η - 1`. -/
theorem mul_markovParam_proj_eq {q : ℂˣ} {Q : ℝ} (hqQ : (q : ℂ) ^ 2 = Q) (η : ℝ) :
    (q : ℂ) * ((q : ℂ) * η - (↑q⁻¹ : ℂ) * (1 - η)) = (((1 + Q) * η - 1 : ℝ) : ℂ) := by
  simpa [← hqQ] using Units.mul_sub_val_inv_mul_one_sub q (η : ℂ)

end TauCeti
