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
(`WithTop.phaseOfSlope`; Piyaratne–Toda, §2.1). This is a strictly
monotone map from `WithTop ℝ` into `(0, 1]`, and on the semi-closed upper half-plane it takes the
slope of `z` to `arg z / π`. So the phase `φ(μ(X))` of an object `X`, for a weak stability function
(`CategoryTheory.WeakStabilityFunction.phase`), orders objects as their slope does, and the central
charge of `X` is `|Z(X)| · exp (iπφ)`, also when it vanishes.

## Main definitions

* `WithTop.phaseOfSlope`: the phase `φ(μ)` of a slope `μ`.
* `CategoryTheory.WeakStabilityFunction.phase`: the phase of an object.

## Main results

* `WithTop.phaseOfSlope_mem_Ioc`: `φ` takes values in `(0, 1]`.
* `WithTop.phaseOfSlope_strictMono`: `φ` is strictly monotone.
* `WithTop.phaseOfSlope_chargeSlope`: for `z` in the semi-closed
  upper half-plane, `φ(μ(z)) = arg z / π`.
* `CategoryTheory.WeakStabilityFunction.centralCharge_eq_norm_mul_exp`: the central charge of an
  object of phase `φ` is `|Z(X)| · exp (iπφ)`.

## References

* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2` (MIT licence), two files of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/`:
  `Heart/EquivalenceReverse.lean`, for the phase `WeakStabilityFunction.phase` of an object of a
  heart and its lemmas `phase_mem_Ioc`, `phase_lt_phase_iff` and `phase_eq_of_iso`, and
  `Basic/ChargeRay.lean`, whose `WeakStabilityFunction.charge_ray_of_mem_heart` is followed by
  `CategoryTheory.WeakStabilityFunction.centralCharge_eq_norm_mul_exp`. Here they are stated for an
  abelian category.
-/

public section

namespace WithTop

/-- The phase of a slope `μ`: `φ(μ) = 1/2 + arctan(μ)/π` for finite `μ`, and `φ(⊤) = 1`
(Piyaratne–Toda, §2.1). A finite slope has phase in `(0, 1)` and is recovered as `μ = −cot(πφ)`; the
slope `⊤` is the one of phase `1`, where `cot(πφ)` is undefined. -/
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
theorem phaseOfSlope_strictMono : StrictMono phaseOfSlope := by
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
    z.chargeSlope.phaseOfSlope = z.arg / Real.pi := by
  rcases lt_or_ge 0 z.im with h | h
  · rw [Complex.chargeSlope_of_im_pos h, phaseOfSlope_coe,
      Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos h, neg_div, Real.arctan_neg]
    field_simp
    ring
  · obtain ⟨him, hre⟩ := (Complex.arg_pos_iff.1 hz).resolve_left h.not_gt
    rw [Complex.chargeSlope_of_im_nonpos h, phaseOfSlope_top, Complex.arg_eq_pi_iff.2 ⟨hre, him⟩,
      div_self Real.pi_ne_zero]

end WithTop

namespace CategoryTheory.WeakStabilityFunction

open Limits TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (W : WeakStabilityFunction C)

/-- The phase `φ(μ(X)) ∈ (0, 1]` of an object `X`, the phase of its slope. An object of central
charge zero, in particular a zero object, has phase `1`. -/
noncomputable def phase (X : C) : ℝ :=
  (W.slope X).phaseOfSlope

/-- The phase of an object is the phase of its slope. -/
lemma phase_def (X : C) : W.phase X = (W.slope X).phaseOfSlope :=
  (rfl)

/-- The phase of an object lies in `(0, 1]`. -/
theorem phase_mem_Ioc (X : C) : W.phase X ∈ Set.Ioc (0 : ℝ) 1 :=
  WithTop.phaseOfSlope_mem_Ioc _

variable {W} in
/-- Phases are ordered as slopes. -/
theorem phase_le_phase_iff {X Y : C} : W.phase X ≤ W.phase Y ↔ W.slope X ≤ W.slope Y :=
  WithTop.phaseOfSlope_strictMono.le_iff_le

variable {W} in
/-- Strict inequalities of phases are strict inequalities of slopes. -/
theorem phase_lt_phase_iff {X Y : C} : W.phase X < W.phase Y ↔ W.slope X < W.slope Y :=
  WithTop.phaseOfSlope_strictMono.lt_iff_lt

variable {W} in
/-- An object has the phase of a slope `μ` exactly when it has slope `μ`. -/
theorem phase_eq_phaseOfSlope_iff {X : C} {μ : WithTop ℝ} :
    W.phase X = μ.phaseOfSlope ↔ W.slope X = μ :=
  WithTop.phaseOfSlope_strictMono.injective.eq_iff

/-- Isomorphic objects have the same phase. -/
theorem phase_eq_of_iso {X Y : C} (e : X ≅ Y) : W.phase X = W.phase Y := by
  rw [phase_def, phase_def, W.slope_eq_of_iso e]

/-- An object has phase `1` exactly when its central charge is real. -/
theorem phase_eq_one_iff {X : C} : W.phase X = 1 ↔ (W.centralCharge (AbelianK0.of X)).im = 0 := by
  rw [← WithTop.phaseOfSlope_top, phase_eq_phaseOfSlope_iff, slope_eq_top_iff]

/-- An object of central charge zero has phase `1`. -/
theorem phase_eq_one_of_zeroCharge {X : C} (hX : W.zeroCharge X) : W.phase X = 1 := by
  rw [phase_def, W.slope_eq_top_of_zeroCharge hX, WithTop.phaseOfSlope_top]

/-- A zero object has phase `1`. -/
theorem phase_eq_one_of_isZero {X : C} (hX : IsZero X) : W.phase X = 1 :=
  W.phase_eq_one_of_zeroCharge (W.zeroCharge.prop_of_isZero hX)

open ZeroObject in
/-- The zero object has phase `1`. -/
@[simp]
theorem phase_zero : W.phase (0 : C) = 1 :=
  W.phase_eq_one_of_isZero (isZero_zero C)

/-- The phase of an object `X` of nonzero central charge is `arg Z(X) / π`. -/
theorem phase_eq_arg_div_pi {X : C} (hX : W.centralCharge (AbelianK0.of X) ≠ 0) :
    W.phase X = (W.centralCharge (AbelianK0.of X)).arg / Real.pi := by
  rw [phase_def, slope_def, WithTop.phaseOfSlope_chargeSlope (W.arg_pos X hX)]

/-- The central charge of an object `X` of phase `φ` is `|Z(X)| · exp (iπφ)`. -/
theorem centralCharge_eq_norm_mul_exp (X : C) :
    W.centralCharge (AbelianK0.of X) = ‖W.centralCharge (AbelianK0.of X)‖ *
      Complex.exp (((Real.pi * W.phase X : ℝ) : ℂ) * Complex.I) := by
  by_cases hX : W.centralCharge (AbelianK0.of X) = 0
  · simp [hX]
  rw [W.phase_eq_arg_div_pi hX, mul_div_cancel₀ _ Real.pi_ne_zero, Complex.norm_mul_exp_arg_mul_I]

end CategoryTheory.WeakStabilityFunction
