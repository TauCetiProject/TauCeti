/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hardy.Radial.Sharp
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stability of polar quadratic forms

Ray-wise Hardy and the link Rayleigh bound add to give a lower bound for the
polar energy. Product profiles made from a link minimizer and radial cutoffs
show that the sum of the two constants is sharp. For a cone of dimension
`m + 3`, the radial weights are `r ^ (m + 2)` in the radial energy and
`r ^ m` in the link energy and weighted mass.
-/

public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace TauCeti

variable {Γ : Type*} [MeasurableSpace Γ]

/-- The cone mass with the inverse-square weight. -/
def conePolarMass (ν : Measure Γ) (m : ℕ) (u : ℝ → Γ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ m * ∫ x, u r x ^ 2 ∂ν

/-- The radial Dirichlet energy plus the integrated link energy. -/
def conePolarEnergy (ν : Measure Γ) (q : (Γ → ℝ) → ℝ) (m : ℕ) (u : ℝ → Γ → ℝ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), ∫ x, r ^ (m + 2) * deriv (u · x) r ^ 2 ∂ν) +
    ∫ r in Ioi (0 : ℝ), r ^ m * q (u r)

/-- Formula for the inverse-square weighted polar mass. -/
theorem conePolarMass_def (ν : Measure Γ) (m : ℕ) (u : ℝ → Γ → ℝ) :
    conePolarMass ν m u = ∫ r in Ioi (0 : ℝ), r ^ m * ∫ x, u r x ^ 2 ∂ν := by rfl

/-- Formula for the polar energy in terms of its radial and link contributions. -/
theorem conePolarEnergy_def (ν : Measure Γ) (q : (Γ → ℝ) → ℝ) (m : ℕ) (u : ℝ → Γ → ℝ) :
    conePolarEnergy ν q m u =
      (∫ r in Ioi (0 : ℝ), ∫ x, r ^ (m + 2) * deriv (u · x) r ^ 2 ∂ν) +
        ∫ r in Ioi (0 : ℝ), r ^ m * q (u r) := by rfl

/-- The polar mass is nonnegative. -/
theorem conePolarMass_nonneg (ν : Measure Γ) (m : ℕ) (u : ℝ → Γ → ℝ) :
    0 ≤ conePolarMass ν m u := by
  rw [conePolarMass_def]
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  exact mul_nonneg (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) _) (integral_nonneg (fun _ ↦ sq_nonneg _))

/-- A link Rayleigh lower bound and the radial Hardy bound give a lower bound for the polar energy
of any profile that is `C¹` with compact support along almost every ray and has integrable energy
terms. -/
theorem conePolarEnergy_lower_bound (ν : Measure Γ) [SFinite ν] (q : (Γ → ℝ) → ℝ)
    (m : ℕ) (u : ℝ → Γ → ℝ) (c_link : ℝ)
    (h_regular : ∀ᵐ x ∂ν, ContDiff ℝ 1 (u · x) ∧ HasCompactSupport (u · x))
    (h_mass : Integrable (fun p : ℝ × Γ ↦ p.1 ^ m * u p.1 p.2 ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod ν))
    (h_radial : Integrable (fun p : ℝ × Γ ↦ p.1 ^ (m + 2) * deriv (u · p.2) p.1 ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod ν))
    (h_link : IntegrableOn (fun r ↦ r ^ m * q (u r)) (Ioi (0 : ℝ)))
    (h_rayleigh : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      c_link * (∫ x, u r x ^ 2 ∂ν) ≤ q (u r)) :
    (c_link + ((m + 1 : ℝ) / 2) ^ 2) * conePolarMass ν m u ≤
      conePolarEnergy ν q m u := by
  have h_radial_bound := integral_mono_ae
    (h_mass.integral_prod_right.const_mul (((m + 1 : ℝ) / 2) ^ 2))
    h_radial.integral_prod_right (by
      filter_upwards [h_regular] with x hx
      exact radialHardy_weighted hx.1 hx.2 m)
  rw [integral_const_mul] at h_radial_bound
  have h_radial_bound' := calc
    _ = _ := congrArg (fun t : ℝ ↦ ((m + 1 : ℝ) / 2) ^ 2 * t)
      (integral_integral_swap h_mass)
    _ ≤ _ := h_radial_bound
    _ = _ := (integral_integral_swap h_radial).symm
  have h_link_bound := integral_mono_ae (h_mass.integral_prod_left.const_mul c_link) h_link (by
    filter_upwards [h_rayleigh, ae_restrict_mem measurableSet_Ioi] with r hray hr
    rw [integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hray (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) _))
  rw [integral_const_mul] at h_link_bound
  simp_rw [integral_const_mul] at h_radial_bound' h_link_bound
  rw [conePolarEnergy_def, conePolarMass_def]
  rw [add_comm c_link, add_mul]
  simp_rw [integral_const_mul]
  exact add_le_add h_radial_bound' h_link_bound

/-- A radial cutoff times a link mode with positive mass and Rayleigh value `c_link`
has a polar Rayleigh quotient arbitrarily close to the sum of `c_link` and the
Hardy constant. The cutoff vanishes on a neighborhood of the cone vertex. -/
theorem exists_conePolarEnergy_lt (ν : Measure Γ) (q : (Γ → ℝ) → ℝ)
    (m : ℕ) (ψ : Γ → ℝ) {c_link c : ℝ}
    (hψ : 0 < ∫ x, ψ x ^ 2 ∂ν)
    (hq : ∀ a : ℝ, q (fun x ↦ a * ψ x) = a ^ 2 * (c_link * ∫ x, ψ x ^ 2 ∂ν))
    (hc : c_link + ((m + 1 : ℝ) / 2) ^ 2 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∃ ε > 0, EqOn f 0 (Iio ε)) ∧
      conePolarEnergy ν q m (fun r x ↦ f r * ψ x) <
        c * conePolarMass ν m (fun r x ↦ f r * ψ x) := by
  obtain ⟨f, hf, hfc, h_zero, h_hardy⟩ :=
    exists_smooth_radialHardy_weighted_lt (m := m) (c := c - c_link) (by linarith)
  refine ⟨f, hf, hfc, h_zero, ?_⟩
  rw [conePolarEnergy_def, conePolarMass_def]
  simp_rw [deriv_mul_const_field, mul_pow, ← mul_assoc, integral_const_mul, hq]
  simp_rw [← mul_assoc, integral_mul_const]
  nlinarith only [mul_lt_mul_of_pos_right h_hardy hψ]


/-- The optimal polar energy lower bound on a family of test profiles. Every
profile in the family must satisfy the ray regularity, integrability and link
Rayleigh conditions. For sharpness the family must contain radial cutoffs
times an attaining link mode. -/
theorem isGreatest_conePolarEnergy_lower_bound (ν : Measure Γ) [SFinite ν]
    (q : (Γ → ℝ) → ℝ) (m : ℕ) (tests : Set (ℝ → Γ → ℝ)) (ψ : Γ → ℝ) (c_link : ℝ)
    (h_tests : ∀ u ∈ tests,
      (∀ᵐ x ∂ν, ContDiff ℝ 1 (u · x) ∧ HasCompactSupport (u · x)) ∧
      Integrable (fun p : ℝ × Γ ↦ p.1 ^ m * u p.1 p.2 ^ 2)
        ((volume.restrict (Ioi (0 : ℝ))).prod ν) ∧
      Integrable (fun p : ℝ × Γ ↦ p.1 ^ (m + 2) * deriv (u · p.2) p.1 ^ 2)
        ((volume.restrict (Ioi (0 : ℝ))).prod ν) ∧
      IntegrableOn (fun r ↦ r ^ m * q (u r)) (Ioi (0 : ℝ)) ∧
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), c_link * (∫ x, u r x ^ 2 ∂ν) ≤ q (u r))
    (hψ : 0 < ∫ x, ψ x ^ 2 ∂ν)
    (hq : ∀ a : ℝ, q (fun x ↦ a * ψ x) = a ^ 2 * (c_link * ∫ x, ψ x ^ 2 ∂ν))
    (h_product : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∃ ε > 0, EqOn f 0 (Iio ε)) → (fun r x ↦ f r * ψ x) ∈ tests) :
    IsGreatest {c | ∀ u ∈ tests, c * conePolarMass ν m u ≤ conePolarEnergy ν q m u}
      (c_link + ((m + 1 : ℝ) / 2) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨h_regular, h_mass, h_radial, h_link, h_rayleigh⟩ := h_tests u hu
    exact conePolarEnergy_lower_bound ν q m u c_link h_regular h_mass h_radial h_link h_rayleigh
  · intro c hc
    by_contra! h
    obtain ⟨f, hf, hfc, h_zero, h_lt⟩ := exists_conePolarEnergy_lt ν q m ψ hψ hq h
    exact (not_lt_of_ge (hc _ (h_product f (hf.of_le (by simp)) hfc h_zero))) h_lt

/-- Nonnegativity of the polar energy is equivalent to nonnegativity of the
optimal weighted mass bound. -/
theorem conePolarEnergy_nonneg_iff (ν : Measure Γ) (q : (Γ → ℝ) → ℝ)
    (m : ℕ) (tests : Set (ℝ → Γ → ℝ)) {c : ℝ}
    (hc : IsGreatest {d | ∀ u ∈ tests, d * conePolarMass ν m u ≤ conePolarEnergy ν q m u} c) :
    (∀ u ∈ tests, 0 ≤ conePolarEnergy ν q m u) ↔ 0 ≤ c := by
  constructor
  · intro h
    exact hc.2 (by simpa only [mem_ofPred_eq, zero_mul] using h)
  · intro h u hu
    exact (mul_nonneg h (conePolarMass_nonneg ν m u)).trans (hc.1 u hu)

/-- A positive polar energy lower bound relative to weighted mass exists
precisely when the optimal constant is positive. -/
theorem conePolarEnergy_pos_bound_iff (ν : Measure Γ) (q : (Γ → ℝ) → ℝ)
    (m : ℕ) (tests : Set (ℝ → Γ → ℝ)) {c : ℝ}
    (hc : IsGreatest {d | ∀ u ∈ tests, d * conePolarMass ν m u ≤ conePolarEnergy ν q m u} c) :
    (∃ d > 0, ∀ u ∈ tests, d * conePolarMass ν m u ≤ conePolarEnergy ν q m u) ↔ 0 < c := by
  constructor
  · rintro ⟨d, hd, hd_bound⟩
    exact hd.trans_le (hc.2 hd_bound)
  · exact fun h ↦ ⟨c, h, hc.1⟩

/-- A positive mass bound for a polar energy gives strict stability relative
to both Dirichlet energy and weighted mass when the potential energy is at
most `b` times the mass. The reverse implication uses nonnegativity of the
Dirichlet energy. -/
theorem conePolarEnergy_strict_stability_iff (ν : Measure Γ) (q : (Γ → ℝ) → ℝ)
    (m : ℕ) (tests : Set (ℝ → Γ → ℝ))
    (dirichlet potential : (ℝ → Γ → ℝ) → ℝ) {b c : ℝ}
    (h_dirichlet : ∀ u ∈ tests, 0 ≤ dirichlet u)
    (h_potential : ∀ u ∈ tests, potential u ≤ b * conePolarMass ν m u)
    (h_energy : ∀ u ∈ tests, conePolarEnergy ν q m u = dirichlet u - potential u)
    (hc : IsGreatest {d | ∀ u ∈ tests, d * conePolarMass ν m u ≤ conePolarEnergy ν q m u} c) :
    (∃ κ > 0, ∀ u ∈ tests, κ * (dirichlet u + conePolarMass ν m u) ≤
      conePolarEnergy ν q m u) ↔ 0 < c := by
  rw [← conePolarEnergy_pos_bound_iff ν q m tests hc]
  constructor
  · rintro ⟨κ, hκ, h_bound⟩
    refine ⟨κ, hκ, fun u hu ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h_dirichlet u hu))
      hκ.le).trans (h_bound u hu)
  · rintro ⟨d, hd, h_bound⟩
    have h_den : 0 < 1 + |b| + d := by positivity
    refine ⟨d / (1 + |b| + d), div_pos hd h_den, fun u hu ↦ ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ h_den]
    have h_mass := mul_le_mul_of_nonneg_left (h_bound u hu) (by positivity : 0 ≤ 1 + |b|)
    have h_curvature := mul_le_mul_of_nonneg_left ((h_potential u hu).trans <|
      mul_le_mul_of_nonneg_right (le_abs_self b) (conePolarMass_nonneg ν m u)) hd.le
    rw [h_energy u hu] at h_mass ⊢
    linarith only [h_mass, h_curvature]

end TauCeti
