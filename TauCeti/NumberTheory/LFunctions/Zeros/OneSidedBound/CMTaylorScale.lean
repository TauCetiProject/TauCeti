/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale

/-!
# The complex Taylor scale of the CM theta function

The scale for taking Taylor coefficients combines a Weil scalar, a Chowla–Selberg unit and a
period. The area formula and the Weil scalar norm determine its squared absolute value, even
when the scalars and period are taken at a conjugate CM lattice. Multiplication by a quadratic
level factor of norm `M` then gives the squared absolute value `M / Ω` used to price derivatives.

The normalization follows `New.Parameters.norm_jetScale_sq` and
`New.Parameters.norm_gal_periodFactor_div_mul_areaScale_sq` in lsernau/grh-lean at `72fead1`
(`grh/src/New/Derivatives/Vacuum/Scale.lean` and `IntegralVacuum.lean`), and the level factor
calculation is `New.Data.norm_conj_piMBar_mul_jetScale_sq` in
`grh/src/New/Derivatives/Sharpness/Cases.lean`.
-/

public section

open Real
open scoped ComplexConjugate

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters)

/-- The scale for Taylor expansion of a CM theta function with Weil scalar `s₀`,
Chowla–Selberg unit `u` and reference period `ω`. Here `s₀ / u` is the period factor. -/
noncomputable def cmTaylorScale (s₀ u ω : ℂ) : ℂ :=
  s₀ / u * (√(2 * π / √(P.d : ℝ)) : ℂ) / ω

/-- The complex Taylor scale is the period factor times the real Fock coordinate scale,
divided by the reference period. -/
theorem cmTaylorScale_def (s₀ u ω : ℂ) :
    P.cmTaylorScale s₀ u ω = s₀ / u * (√(2 * π / √(P.d : ℝ)) : ℂ) / ω := (rfl)

/-- If the Weil scalar has its prescribed norm and the area `‖ω‖² √d / 2` satisfies the
Chowla–Selberg identity with `u`, the complex Taylor scale has squared norm `Ω⁻¹`.
The statement applies unchanged to the scalar values and period of a conjugate lattice. -/
theorem norm_cmTaylorScale_sq {E : Type*} [Field E] [NumberField E] {s₀ u ω : ℂ}
    (hs₀ : ‖s₀‖ ^ 2 = NumberField.rootDiscr E / √(P.d : ℝ))
    (harea : ‖ω‖ ^ 2 * √(P.d : ℝ) / 2 * ‖u‖ ^ 2 =
      π * exp P.jetLogCorrection * (2 * π / √(P.d : ℝ))) :
    ‖P.cmTaylorScale s₀ u ω‖ ^ 2 = (P.jetScale E)⁻¹ := by
  have hd : 0 < √(P.d : ℝ) := sqrt_pos.2 (by exact_mod_cast P.prime_d.pos)
  have hFock : 0 < 2 * π / √(P.d : ℝ) := by positivity
  have hden : ‖u‖ ^ 2 * ‖ω‖ ^ 2 = exp P.jetLogCorrection * (2 * π / √(P.d : ℝ)) ^ 2 := by
    convert congrArg (fun r : ℝ ↦ (2 / √(P.d : ℝ)) * r) harea using 1 <;>
      field_simp [hd.ne']
  simp only [P.cmTaylorScale_def, norm_div, norm_mul, div_pow, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sq_sqrt hFock.le, hs₀]
  rw [div_mul_eq_mul_div, div_div, hden, P.jetScale_def, inv_div]
  field_simp [hd.ne', Real.pi_ne_zero, exp_ne_zero]

/-- The Taylor scale vanishes exactly when the Weil scalar, unit or period vanishes. -/
@[simp] theorem cmTaylorScale_eq_zero_iff (s₀ u ω : ℂ) :
    P.cmTaylorScale s₀ u ω = 0 ↔ s₀ = 0 ∨ u = 0 ∨ ω = 0 := by
  have hd : 0 < (P.d : ℝ) := by exact_mod_cast P.prime_d.pos
  have h : 0 < √(2 * π / √(P.d : ℝ)) := by positivity
  simp only [P.cmTaylorScale_def, div_eq_zero_iff, mul_eq_zero, Complex.ofReal_ne_zero.mpr h.ne',
    or_false, or_assoc]

/-- Rescaling the CM Taylor variable by a quadratic level factor of norm `M` gives
squared norm `M / Ω`. -/
theorem norm_mul_cmTaylorScale_sq {E : Type*} [Field E] [NumberField E] {s₀ u ω z : ℂ} {M : ℝ}
    (hs₀ : ‖s₀‖ ^ 2 = NumberField.rootDiscr E / √(P.d : ℝ))
    (harea : ‖ω‖ ^ 2 * √(P.d : ℝ) / 2 * ‖u‖ ^ 2 =
      π * exp P.jetLogCorrection * (2 * π / √(P.d : ℝ)))
    (hz : z * conj z = (M : ℂ)) :
    ‖z * P.cmTaylorScale s₀ u ω‖ ^ 2 = M / P.jetScale E := by
  have hM : ‖z‖ ^ 2 = M := by
    simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
      congrArg Complex.re hz
  rw [norm_mul, mul_pow, hM, P.norm_cmTaylorScale_sq hs₀ harea, div_eq_mul_inv]

end TauCeti.OneSidedBound.Parameters
