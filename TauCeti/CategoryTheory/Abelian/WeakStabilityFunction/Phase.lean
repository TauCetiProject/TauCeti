/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanHomeomorph

/-!
# The phase of a slope

Slopes and phases correspond by `φ(μ) = 1/2 + arctan(μ)/π`, with `φ(+∞) = 1`
(`CategoryTheory.WeakStabilityFunction.phaseOfSlope`; Piyaratne–Toda, §2.1). This is a strictly
monotone map from `WithTop ℝ` into `(0, 1]`, and on the semi-closed upper half-plane it takes the
slope of `z` to `arg z / π`.

## Main definitions

* `CategoryTheory.WeakStabilityFunction.phaseOfSlope`: the phase `φ(μ)` of a slope `μ`.

## Main results

* `CategoryTheory.WeakStabilityFunction.phaseOfSlope_mem_Ioc`: `φ` takes values in `(0, 1]`.
* `CategoryTheory.WeakStabilityFunction.strictMono_phaseOfSlope`: `φ` is strictly monotone.
* `CategoryTheory.WeakStabilityFunction.phaseOfSlope_chargeSlope`: for `z` in the semi-closed
  upper half-plane, `φ(μ(z)) = arg z / π`.

## References

* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1.
-/

public section

namespace CategoryTheory

namespace WeakStabilityFunction

/-- The phase `φ(μ) = 1/2 + arctan(μ)/π` of a slope `μ`, with `φ(⊤) = 1` (Piyaratne–Toda, §2.1).
Equivalently `μ = −cot(πφ)`. -/
noncomputable def phaseOfSlope (μ : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe 1 (fun μ : ℝ ↦ 1 / 2 + Real.arctan μ / Real.pi) μ

/-- The phase of a slope, by cases on `⊤` and finite slopes. -/
lemma phaseOfSlope_def (μ : WithTop ℝ) :
    phaseOfSlope μ = WithTop.recTopCoe 1 (fun μ : ℝ ↦ 1 / 2 + Real.arctan μ / Real.pi) μ :=
  (rfl)

/-- The phase of the slope `⊤` is `1`. -/
@[simp]
lemma phaseOfSlope_top : phaseOfSlope ⊤ = 1 :=
  (rfl)

/-- The phase of a finite slope `μ` is `1/2 + arctan(μ)/π`. -/
@[simp]
lemma phaseOfSlope_coe (μ : ℝ) : phaseOfSlope μ = 1 / 2 + Real.arctan μ / Real.pi :=
  (rfl)

/-- The phase of a finite slope lies in `(0, 1)`. -/
theorem phaseOfSlope_coe_mem_Ioo (μ : ℝ) : phaseOfSlope μ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := (TauCeti.iooZeroOneHomeomorphReal.symm μ).property
  rwa [TauCeti.coe_iooZeroOneHomeomorphReal_symm, add_comm, ← one_div, ← phaseOfSlope_coe] at h

/-- The phase of a slope lies in `(0, 1]`. -/
theorem phaseOfSlope_mem_Ioc (μ : WithTop ℝ) : phaseOfSlope μ ∈ Set.Ioc (0 : ℝ) 1 := by
  induction μ with
  | top => simp
  | coe μ => exact Set.Ioo_subset_Ioc_self (phaseOfSlope_coe_mem_Ioo μ)

/-- The phase of a slope is strictly monotone in the slope. -/
theorem strictMono_phaseOfSlope : StrictMono phaseOfSlope := by
  intro a b hab
  induction a with
  | top => exact absurd hab not_top_lt
  | coe a =>
    induction b with
    | top =>
      rw [phaseOfSlope_top]
      exact (phaseOfSlope_coe_mem_Ioo a).2
    | coe b =>
      rw [phaseOfSlope_coe, phaseOfSlope_coe, add_lt_add_iff_left,
        div_lt_div_iff_of_pos_right Real.pi_pos]
      exact Real.arctan_strictMono (WithTop.coe_lt_coe.1 hab)

/-- **Slopes and phases** (Piyaratne–Toda, §2.1): for `z` in the semi-closed upper half-plane
(`0 < arg z`), the phase of the slope of `z` is `arg z / π`. -/
theorem phaseOfSlope_chargeSlope {z : ℂ} (hz : 0 < z.arg) :
    phaseOfSlope (chargeSlope z) = z.arg / Real.pi := by
  rcases lt_or_ge 0 z.im with h | h
  · rw [chargeSlope_of_im_pos h, phaseOfSlope_coe, Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos h,
      neg_div, Real.arctan_neg]
    field_simp
    ring
  · obtain ⟨him, hre⟩ := (Complex.arg_pos_iff.1 hz).resolve_left h.not_gt
    rw [chargeSlope_of_im_nonpos h, phaseOfSlope_top, Complex.arg_eq_pi_iff.2 ⟨hre, him⟩,
      div_self Real.pi_ne_zero]

end WeakStabilityFunction

end CategoryTheory
