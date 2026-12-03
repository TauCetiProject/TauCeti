/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The area of the unit sphere and polar coordinates in `ℝⁿ`

The unit sphere `S^{n-1}` of `ℝⁿ` has surface area `ω_{n-1} = 2 π^{n/2} / Γ(n/2)`
(`TauCeti.sphereArea n`). This file identifies it with `n` times the volume of the unit ball, the
total mass of Mathlib's `MeasureTheory.Measure.toSphere`, and restates Mathlib's polar coordinates
for radial integrands on `EuclideanSpace ℝ (Fin n)` with this explicit constant:

`∫ f(‖x‖) dx = ω_{n-1} ∫₀^∞ y^{n-1} f(y) dy`.

The explicit constant is what turns integrals of radial functions over `ℝⁿ`, for instance the
horocycle integrals of the Abel transform of real hyperbolic space, into closed forms. At `n = 0`
the formula `2 π⁰ / Γ(0)` is Mathlib's junk value `0`, which is also `0` times the volume of the
unit ball of the zero space.

## Main statements

* `TauCeti.sphereArea_eq_mul_measureReal_ball`: `ω_{n-1} = n · vol(B(0, 1))`.
* `TauCeti.integral_fun_norm_euclideanSpace`, `TauCeti.integral_fun_sum_sq`: polar coordinates for
  radial integrands on `EuclideanSpace ℝ (Fin n)` and on `Fin n → ℝ`.
* `TauCeti.sphereArea_one`, `TauCeti.sphereArea_two`, `TauCeti.sphereArea_three`: `ω₀ = 2`,
  `ω₁ = 2π`, `ω₂ = 4π`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, 5.19.4 (the
  volume of the unit ball, `π^{n/2} / Γ(n/2 + 1)`).
-/

public section

noncomputable section

open MeasureTheory Metric Real Set

namespace TauCeti

/-- The **area of the unit sphere** `S^{n-1} ⊆ ℝⁿ`, `ω_{n-1} = 2 π^{n/2} / Γ(n/2)`. -/
def sphereArea (n : ℕ) : ℝ :=
  2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

theorem sphereArea_def (n : ℕ) :
    sphereArea n = 2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) :=
  (rfl)

/-- The area of the unit sphere is `n` times the volume of the unit ball. -/
theorem sphereArea_eq_mul_measureReal_ball (n : ℕ) :
    sphereArea n = n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sphereArea, Real.Gamma_zero]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (n : ℝ) / 2 ≠ 0 := by positivity
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity), Real.Gamma_add_one hn', sphereArea,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
  field_simp

/-- **Polar coordinates** in `ℝⁿ` with the explicit area of the unit sphere:
`∫ f(‖x‖) dx = ω_{n-1} ∫₀^∞ y^{n-1} f(y) dy`. -/
theorem integral_fun_norm_euclideanSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : n ≠ 0) (f : ℝ → F) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ =
      sphereArea n • ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • f y := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin,
    sphereArea_eq_mul_measureReal_ball, mul_smul, Nat.cast_smul_eq_nsmul]

/-- **Polar coordinates** on `Fin n → ℝ` for an integrand depending on the squared Euclidean norm
`∑ vᵢ²`: `∫ G(∑ vᵢ²) dv = ω_{n-1} ∫₀^∞ r^{n-1} G(r²) dr`. -/
theorem integral_fun_sum_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : n ≠ 0) (G : ℝ → F) :
    ∫ v : Fin n → ℝ, G (∑ i, v i ^ 2) =
      sphereArea n • ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G (r ^ 2) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp',
    ← integral_fun_norm_euclideanSpace hn (fun r ↦ G (r ^ 2))]
  simp [EuclideanSpace.real_norm_sq_eq]

/-- `ω₀ = 2`: the sphere `S⁰ = {±1}` has two points. -/
theorem sphereArea_one : sphereArea 1 = 2 := by
  have h : π ^ ((1 : ℝ) / 2) = √π := by rw [Real.sqrt_eq_rpow, one_div]
  rw [sphereArea, Nat.cast_one, h, Real.Gamma_one_half_eq,
    mul_div_assoc, div_self (Real.sqrt_pos.2 pi_pos).ne', mul_one]

/-- `ω₁ = 2π`: the circumference of the unit circle. -/
theorem sphereArea_two : sphereArea 2 = 2 * π := by
  simp [sphereArea]

/-- `ω₂ = 4π`: the area of the unit sphere in `ℝ³`. -/
theorem sphereArea_three : sphereArea 3 = 4 * π := by
  have h3 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have hπ : π ^ ((3 : ℝ) / 2) = π * √π := by
    rw [h3, Real.rpow_add pi_pos, Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [sphereArea, Nat.cast_ofNat, hπ, h3, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp
  ring

end TauCeti
