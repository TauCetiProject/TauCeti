/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.WeakIntegral.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.Basic

/-!
# Weak integrals of curves in normed spaces

This file compares the weak integral of a curve (`TauCeti.HasWeakIntervalIntegral`) with the
integrals that exist for curves in normed spaces over `𝕜 = ℝ` or `ℂ`.

* For a scalar function `f : ℝ → 𝕜` the weak integral is `∫ t in a..b, f t`, with no hypothesis on
  `f`.
* For an interval integrable curve in a Banach space, in particular for a continuous one
  (`ContinuousOn.intervalIntegrable`), it is the Bochner integral.
* For `a ≤ b` and a curve in a normed space that is Pettis integrable on `(a, b]`, it is the Pettis
  integral.

## Main results

* `TauCeti.hasWeakIntervalIntegral_iff_eq_integral`, `TauCeti.weakIntervalIntegral_eq_integral`:
  scalar functions.
* `IntervalIntegrable.hasWeakIntervalIntegral`,
  `IntervalIntegrable.weakIntervalIntegral_eq_integral`: curves in Banach spaces.
* `TauCeti.PettisIntegrable.hasWeakIntervalIntegral`,
  `TauCeti.PettisIntegrable.weakIntervalIntegral_eq_pettisIntegral`: the Pettis integral.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}

/-! ### Scalar functions -/

/-- The weak integral of a scalar function is its integral. -/
theorem hasWeakIntervalIntegral_iff_eq_integral {f : ℝ → 𝕜} {z : 𝕜} :
    HasWeakIntervalIntegral 𝕜 f a b z ↔ z = ∫ t in a..b, f t := by
  refine ⟨fun h ↦ by simpa using h.strongDual_apply_eq (.id 𝕜 𝕜), ?_⟩
  rintro rfl
  refine hasWeakIntervalIntegral_iff.2 fun φ ↦ ?_
  -- A linear functional on `𝕜` is the multiplication by its value at `1`.
  have hφ (x : 𝕜) : φ x = φ 1 * x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp_rw [hφ (f _), intervalIntegral.integral_const_mul]
  exact hφ _

/-- For a scalar function, `weakIntervalIntegral` is the integral. -/
@[simp]
theorem weakIntervalIntegral_eq_integral (f : ℝ → 𝕜) (a b : ℝ) :
    weakIntervalIntegral 𝕜 f a b = ∫ t in a..b, f t :=
  (hasWeakIntervalIntegral_iff_eq_integral.2 rfl).weakIntervalIntegral_eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {γ : ℝ → E}

/-! ### The Bochner integral -/

section Bochner

variable [CompleteSpace E] [NormedSpace ℝ E]

/-- The Bochner integral of an interval integrable curve in a Banach space is its weak integral. -/
theorem _root_.IntervalIntegrable.hasWeakIntervalIntegral (hγ : IntervalIntegrable γ volume a b) :
    HasWeakIntervalIntegral 𝕜 γ a b (∫ t in a..b, γ t) := hasWeakIntervalIntegral_iff.2 fun φ ↦
  (φ.intervalIntegral_comp_comm hγ).symm

/-- For an interval integrable curve in a Banach space, `weakIntervalIntegral` is the Bochner
integral. -/
theorem _root_.IntervalIntegrable.weakIntervalIntegral_eq_integral
    (hγ : IntervalIntegrable γ volume a b) :
    weakIntervalIntegral 𝕜 γ a b = ∫ t in a..b, γ t :=
  hγ.hasWeakIntervalIntegral.weakIntervalIntegral_eq

end Bochner

/-! ### The Pettis integral -/

/-- The Pettis integral over `(a, b]` of a curve that is Pettis integrable there is its weak
integral from `a` to `b`. -/
theorem PettisIntegrable.hasWeakIntervalIntegral (hab : a ≤ b)
    (hγ : PettisIntegrable 𝕜 γ (volume.restrict (Ioc a b))) :
    HasWeakIntervalIntegral 𝕜 γ a b (pettisIntegral 𝕜 (volume.restrict (Ioc a b)) γ) :=
  hasWeakIntervalIntegral_iff.2 fun φ ↦ by
    rw [hγ.strongDual_apply_pettisIntegral, intervalIntegral.integral_of_le hab]

/-- For a curve that is Pettis integrable on `(a, b]`, `weakIntervalIntegral` is the Pettis
integral. -/
theorem PettisIntegrable.weakIntervalIntegral_eq_pettisIntegral (hab : a ≤ b)
    (hγ : PettisIntegrable 𝕜 γ (volume.restrict (Ioc a b))) :
    weakIntervalIntegral 𝕜 γ a b = pettisIntegral 𝕜 (volume.restrict (Ioc a b)) γ :=
  (hγ.hasWeakIntervalIntegral hab).weakIntervalIntegral_eq

end TauCeti
