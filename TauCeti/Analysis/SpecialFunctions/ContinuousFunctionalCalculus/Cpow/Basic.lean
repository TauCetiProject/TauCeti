/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Complex powers in the continuous functional calculus

In a C⋆-algebra the complex functional calculus gives the complex powers `b ^ z = cfc (· ^ z) b`
of a nonnegative element `b`, with the principal branch. Since the complex spectrum of a
self-adjoint element is real (`SpectrumRestricts.algebraMap_image`), for `0 < Re z`
the power `x ↦ x ^ z` is continuous on the spectrum of every self-adjoint `b`, including at `0`
(`CFC.continuousOn_cpow_spectrum`), which is the side condition of every `cfc` rewrite of these
powers.

The complex powers extend the real powers (`CFC.cfc_cpow_ofReal_eq_rpow`) and the natural powers
(`cfc_pow_id` after `cpow_natCast`), and satisfy `b ^ (z + w) = b ^ z b ^ w` for `Re z, Re w > 0`
(`CFC.cfc_cpow_add`). The adjoint of `b ^ z` is the power at the conjugate exponent
(`CFC.star_cfc_cpow`).
-/

public section

open Complex

namespace CFC

variable {B : Type*} [CStarAlgebra B] {b : B} {z : ℂ}

/-- For `0 < Re z`, the principal power `x ↦ x ^ z` is continuous on the complex spectrum of a
self-adjoint element, including at `0`. The spectrum is real, and `x ↦ x ^ z` is continuous on the
real line (`Complex.continuous_ofReal_cpow_const`), even though it jumps across the negative real
axis in the complex plane. -/
theorem continuousOn_cpow_spectrum (hb : IsSelfAdjoint b) (hz : 0 < z.re) :
    ContinuousOn (fun x : ℂ ↦ x ^ z) (spectrum ℂ b) :=
  ((continuous_ofReal_cpow_const hz).comp continuous_re).continuousOn.congr fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := hb.spectrumRestricts.algebraMap_image ▸ hx
    simp

variable [PartialOrder B] [StarOrderedRing B]

/-- For real `σ`, the complex power `cfc (· ^ (σ : ℂ)) b` of a nonnegative element is its real
power `b ^ σ`. -/
theorem cfc_cpow_ofReal_eq_rpow (hb : 0 ≤ b) (σ : ℝ) : cfc (fun x : ℂ ↦ x ^ (σ : ℂ)) b = b ^ σ := by
  rw [rpow_eq_cfc_real hb, cfc_real_eq_complex _ (IsSelfAdjoint.of_nonneg hb)]
  refine cfc_congr fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := (IsSelfAdjoint.of_nonneg hb).spectrumRestricts.algebraMap_image ▸ hx
  rw [coe_algebraMap, ofReal_re, ofReal_cpow (spectrum_nonneg_of_nonneg hb hy)]

/-- The adjoint of a complex power of a nonnegative element is the power at the conjugate exponent:
`star (cfc (· ^ z) b) = cfc (· ^ conj z) b`. -/
theorem star_cfc_cpow (hb : 0 ≤ b) (z : ℂ) :
    star (cfc (fun x : ℂ ↦ x ^ z) b) = cfc (fun x : ℂ ↦ x ^ (starRingEnd ℂ z)) b := by
  rw [← cfc_star]
  refine cfc_congr fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := (IsSelfAdjoint.of_nonneg hb).spectrumRestricts.algebraMap_image ▸ hx
  rw [coe_algebraMap, cpow_conj _ _ (by
      rw [arg_ofReal_of_nonneg (spectrum_nonneg_of_nonneg hb hy)]
      exact Real.pi_ne_zero.symm),
    conj_ofReal, RCLike.star_def]

/-- **The semigroup law of the complex powers.** For a nonnegative element `b` and exponents with
positive real parts, `cfc (· ^ (z + w)) b = cfc (· ^ z) b * cfc (· ^ w) b`. Taking `w` a positive
integer, this composes the powers in the strip `0 < Re z < 1` with the integer powers of `b`
(`cfc_pow_id` after `cpow_natCast`). -/
theorem cfc_cpow_add (hb : 0 ≤ b) {w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    cfc (fun x : ℂ ↦ x ^ (z + w)) b = cfc (fun x : ℂ ↦ x ^ z) b * cfc (fun x : ℂ ↦ x ^ w) b := by
  rw [← cfc_mul _ _ b (continuousOn_cpow_spectrum (IsSelfAdjoint.of_nonneg hb) hz)
    (continuousOn_cpow_spectrum (IsSelfAdjoint.of_nonneg hb) hw)]
  refine cfc_congr fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have hne (u : ℂ) (hu : 0 < u.re) : u ≠ 0 := ne_of_apply_ne re hu.ne'
    rw [zero_cpow (hne _ (by simpa using add_pos hz hw)), zero_cpow (hne z hz), zero_mul]
  · exact cpow_add z w hx

end CFC
