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
self-adjoint element is real (`IsSelfAdjoint.exists_ofReal_eq_of_mem_spectrum`), for `0 < Re z`
the power `x ↦ x ^ z` is continuous on the spectrum of a nonnegative `b`, including at `0`
(`CFC.continuousOn_cpow_spectrum`), which is the side condition of every `cfc` rewrite of these
powers.

The complex powers extend the real powers (`CFC.cfc_cpow_ofReal_eq_rpow`) and the natural powers
(`CFC.cfc_cpow_natCast`), and satisfy `b ^ (z + w) = b ^ z b ^ w` for `Re z, Re w > 0`
(`CFC.cfc_cpow_add`).
-/

public section

open Complex

/-- A point of the complex spectrum of a self-adjoint element is a point of its real spectrum. -/
theorem IsSelfAdjoint.exists_ofReal_eq_of_mem_spectrum {A : Type*} [TopologicalSpace A] [Ring A]
    [StarRing A] [Algebra ℂ A] [ContinuousFunctionalCalculus ℂ A IsStarNormal] {a : A}
    (ha : IsSelfAdjoint a) {x : ℂ} (hx : x ∈ spectrum ℂ a) :
    ∃ y ∈ spectrum ℝ a, (y : ℂ) = x := by
  rw [← ha.spectrumRestricts.algebraMap_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, rfl⟩

namespace CFC

variable {B : Type*} [CStarAlgebra B] {b : B} {z : ℂ}

/-- The complex power `cfc (· ^ (n : ℂ)) b` at a natural exponent is the power `b ^ n`. -/
theorem cfc_cpow_natCast (n : ℕ) (hb : IsStarNormal b := by cfc_tac) :
    cfc (fun x : ℂ ↦ x ^ (n : ℂ)) b = b ^ n := by
  simp_rw [cpow_natCast]
  exact cfc_pow_id b n

variable [PartialOrder B] [StarOrderedRing B]

/-- For `0 < Re z`, the principal power `x ↦ x ^ z` is continuous on the complex spectrum of a
nonnegative element, including at `0`. -/
theorem continuousOn_cpow_spectrum (hb : 0 ≤ b) (hz : 0 < z.re) :
    ContinuousOn (fun x : ℂ ↦ x ^ z) (spectrum ℂ b) := fun x hx ↦ by
  obtain ⟨y, hy, rfl⟩ := (IsSelfAdjoint.of_nonneg hb).exists_ofReal_eq_of_mem_spectrum hx
  exact (continuousAt_cpow_const_of_re_pos (Or.inl (by
    simpa using spectrum_nonneg_of_nonneg hb hy)) hz).continuousWithinAt

/-- For real `σ`, the complex power `cfc (· ^ (σ : ℂ)) b` of a nonnegative element is its real
power `b ^ σ`. -/
theorem cfc_cpow_ofReal_eq_rpow (hb : 0 ≤ b) (σ : ℝ) : cfc (fun x : ℂ ↦ x ^ (σ : ℂ)) b = b ^ σ := by
  rw [rpow_eq_cfc_real hb, cfc_real_eq_complex _ (IsSelfAdjoint.of_nonneg hb)]
  refine cfc_congr fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := (IsSelfAdjoint.of_nonneg hb).exists_ofReal_eq_of_mem_spectrum hx
  rw [ofReal_re, ofReal_cpow (spectrum_nonneg_of_nonneg hb hy)]

/-- **The semigroup law of the complex powers.** For a nonnegative element `b` and exponents with
positive real parts, `cfc (· ^ (z + w)) b = cfc (· ^ z) b * cfc (· ^ w) b`. Taking `w` a positive
integer, this composes the powers in the strip `0 < Re z < 1` with the integer powers of `b`
(`CFC.cfc_cpow_natCast`). -/
theorem cfc_cpow_add (hb : 0 ≤ b) {w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    cfc (fun x : ℂ ↦ x ^ (z + w)) b = cfc (fun x : ℂ ↦ x ^ z) b * cfc (fun x : ℂ ↦ x ^ w) b := by
  rw [← cfc_mul _ _ b (continuousOn_cpow_spectrum hb hz) (continuousOn_cpow_spectrum hb hw)]
  refine cfc_congr fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have hne (u : ℂ) (hu : 0 < u.re) : u ≠ 0 := ne_of_apply_ne re hu.ne'
    rw [zero_cpow (hne _ (by simpa using add_pos hz hw)), zero_cpow (hne z hz), zero_mul]
  · exact cpow_add z w hx

end CFC
