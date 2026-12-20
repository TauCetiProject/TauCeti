/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.PoincarePerron

/-!
# The coefficient ratios and the radius of convergence of the local Heun function

Divided by `j²`, the recurrence `Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁` of the Maclaurin coefficients
of `Hl(a, q; α, β, γ, δ; z) = ∑ cⱼ zʲ` has the characteristic equation `a t² - (1 + a) t + 1 = 0`
in the limit `j → ∞`, with roots `1` and `1/a`. For `‖a‖ ≠ 1` these have distinct moduli, so when
the series does not terminate the ratio `cⱼ₊₁ / cⱼ` tends to `1` or to `1/a`. Hence the radius of
convergence is `1`, `‖a‖` or, when the series terminates, `∞`.

As in `TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution`, the coefficients are defined for all
parameters, with `x / 0 = 0` in the recurrence. The results need no condition on `γ`; for `a = 0`
the series is the constant `1`.

## Main results

* `TauCeti.tendsto_heunP_div_heunR`: `Pⱼ / Rⱼ → 1/a`.
* `TauCeti.tendsto_heunQ_add_div_heunR`: `(Qⱼ + q) / Rⱼ → 1 + 1/a`, for `a ≠ 0`.
* `TauCeti.eventually_heunLocalCoeff_ne_zero`: for `‖a‖ ≠ 1`, a series that does not terminate has
  only finitely many vanishing coefficients.
* `TauCeti.tendsto_heunLocalCoeff_succ_div`: the ratio `cⱼ₊₁ / cⱼ` then tends to `1` or to `1/a`.
* `TauCeti.radius_heunLocalSeries_eq`: for `‖a‖ ≠ 1` the radius of convergence is `1`, `‖a‖`
  or `∞`.
* `TauCeti.radius_heunLocalSeries`: the radius of convergence is `1` or at least `‖a‖`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §3.3, (3.3.9), p. 35, and Appendix B, pp. 76–80.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, (8.6)–(8.7) and
  Theorem 8.1, pp. 144–146.

The application of the Poincaré–Perron theorem to the coefficients is adapted from
`DLMF/Heun/SeriesBoundary.lean` (`exists_heunLocalCoeff_ratio_limit`) in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter FormalMultilinearSeries Topology

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-! ### The limits of the recurrence coefficients -/

/-- `Pⱼ / Rⱼ → 1/a` as `j → ∞`; for `a = 0` both sides are `0`. -/
theorem tendsto_heunP_div_heunR (a α β γ : ℂ) :
    Tendsto (fun j : ℕ => heunP α β j / heunR a γ j) atTop (𝓝 a⁻¹) := by
  have h₁ := tendsto_add_mul_div_add_mul_atTop_nhds (α - 1) 1 1 (one_ne_zero (α := ℂ))
  have h₂ := tendsto_add_mul_div_add_mul_atTop_nhds (β - 1) γ 1 (one_ne_zero (α := ℂ))
  have h := (h₁.mul h₂).const_mul a⁻¹
  simp only [div_one, mul_one] at h
  refine h.congr fun j => ?_
  rw [heunP_def, heunR_def, div_mul_div_comm, ← div_eq_inv_mul, div_div]
  congr 1 <;> ring

/-- `(Qⱼ + q) / Rⱼ → 1 + 1/a` as `j → ∞`, for `a ≠ 0`. -/
theorem tendsto_heunQ_add_div_heunR (ha : a ≠ 0) (q α β γ δ : ℂ) :
    Tendsto (fun j : ℕ => (heunQ a α β γ δ j + q) / heunR a γ j) atTop (𝓝 (1 + a⁻¹)) := by
  have h₁ := tendsto_add_mul_div_add_mul_atTop_nhds 0 1 1 (one_ne_zero (α := ℂ))
  have h₂ := tendsto_add_mul_div_add_mul_atTop_nhds
    ((γ - 1) * (1 + a) + a * δ + heunEps α β γ δ) γ (1 + a) (one_ne_zero (α := ℂ))
  have h₃ := tendsto_add_mul_div_add_mul_atTop_nhds q 1 0 (one_ne_zero (α := ℂ))
  have h₄ := tendsto_add_mul_div_add_mul_atTop_nhds 1 γ 0 (one_ne_zero (α := ℂ))
  have h := ((h₁.mul h₂).add (h₃.mul h₄)).const_mul a⁻¹
  have he : a⁻¹ * (1 / 1 * ((1 + a) / 1) + 0 / 1 * (0 / 1)) = 1 + a⁻¹ := by
    field_simp
    ring
  rw [he] at h
  refine h.congr fun j => ?_
  rw [heunQ_def, heunR_def, div_mul_div_comm, div_mul_div_comm, ← add_div, ← div_eq_inv_mul,
    div_div]
  congr 1 <;> ring

/-! ### The ratio of consecutive coefficients -/

/-- The recurrence of the coefficients of `Hl` in the form to which the Poincaré–Perron theorem
applies. -/
private theorem heunLocalCoeff_difference_eq_zero (j : ℕ) :
    heunLocalCoeff a q α β γ δ (j + 2) +
      -((heunQ a α β γ δ (j + 1) + q) / heunR a γ (j + 1)) * heunLocalCoeff a q α β γ δ (j + 1) +
        heunP α β (j + 1) / heunR a γ (j + 1) * heunLocalCoeff a q α β γ δ j = 0 := by
  rw [heunLocalCoeff_add_two]
  ring

/-- A series that does not terminate has `a ≠ 0`. -/
private theorem ne_zero_of_frequently (h : ∃ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj, hne⟩ := frequently_atTop.1 h 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact hne (heunLocalCoeff_zero_left_succ n)

/-- The limit of the coefficient of `cⱼ₊₁` in the recurrence. -/
private theorem tendsto_neg_heunQ_add_div_heunR (ha : a ≠ 0) :
    Tendsto (fun j : ℕ => -((heunQ a α β γ δ (j + 1) + q) / heunR a γ (j + 1))) atTop
      (𝓝 (-(1 + a⁻¹))) :=
  ((tendsto_heunQ_add_div_heunR ha q α β γ δ).comp (tendsto_add_atTop_nat 1)).neg

/-- The limit of the coefficient of `cⱼ` in the recurrence. -/
private theorem tendsto_heunP_div_heunR_succ :
    Tendsto (fun j : ℕ => heunP α β (j + 1) / heunR a γ (j + 1)) atTop (𝓝 (1 * a⁻¹)) := by
  rw [one_mul]
  exact (tendsto_heunP_div_heunR a α β γ).comp (tendsto_add_atTop_nat 1)

/-- For `‖a‖ ≠ 1`, if infinitely many Maclaurin coefficients of `Hl` are nonzero, then all but
finitely many are. -/
theorem eventually_heunLocalCoeff_ne_zero (ha : ‖a‖ ≠ 1)
    (h : ∃ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0) :
    ∀ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0 :=
  eventually_ne_zero_of_difference_eq_zero (by simpa [eq_comm] using ha)
    (tendsto_neg_heunQ_add_div_heunR (ne_zero_of_frequently h)) tendsto_heunP_div_heunR_succ
    (.of_forall heunLocalCoeff_difference_eq_zero) h

/-- **The ratio of consecutive coefficients** of `Hl` (Ronveaux, Part A, (3.3.9)). For `‖a‖ ≠ 1`,
if infinitely many Maclaurin coefficients `cⱼ` are nonzero, then `cⱼ₊₁ / cⱼ` tends to `1` or to
`1/a`. -/
theorem tendsto_heunLocalCoeff_succ_div (ha : ‖a‖ ≠ 1)
    (h : ∃ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0) :
    Tendsto (fun j => heunLocalCoeff a q α β γ δ (j + 1) / heunLocalCoeff a q α β γ δ j)
        atTop (𝓝 1) ∨
      Tendsto (fun j => heunLocalCoeff a q α β γ δ (j + 1) / heunLocalCoeff a q α β γ δ j)
        atTop (𝓝 a⁻¹) :=
  tendsto_succ_div_of_difference_eq_zero (by simpa [eq_comm] using ha)
    (tendsto_neg_heunQ_add_div_heunR (ne_zero_of_frequently h)) tendsto_heunP_div_heunR_succ
    (.of_forall heunLocalCoeff_difference_eq_zero) h

/-! ### The radius of convergence -/

/-- For `‖a‖ ≠ 1` the Maclaurin series of `Hl` has radius of convergence `1`, `‖a‖` or `∞`. -/
theorem radius_heunLocalSeries_eq (ha : ‖a‖ ≠ 1) :
    (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius = 1 ∨
      (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius = ‖a‖₊ ∨
        (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius = ⊤ := by
  by_cases h : ∃ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0
  · have ha₀ := ne_zero_of_frequently h
    rcases tendsto_heunLocalCoeff_succ_div ha h with h | h
    · refine .inl ?_
      simpa using ofScalars_radius_eq_inv_of_tendsto ℂ _ one_ne_zero
        (by simpa only [norm_div, norm_one, NNReal.coe_one] using h.norm)
    · refine .inr (.inl ?_)
      simpa using ofScalars_radius_eq_inv_of_tendsto ℂ _ (inv_ne_zero (nnNorm_ne_zero_iff.2 ha₀))
        (by simpa only [norm_div, norm_inv, NNReal.coe_inv, coe_nnNorm] using h.norm)
  · refine .inr (.inr ?_)
    simp only [not_frequently, not_not] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact radius_eq_top_of_forall_image_add_eq_zero _ N fun m =>
      ofScalars_eq_zero_of_scalar_zero ℂ (hN _ (Nat.le_add_left _ _))

/-- **The radius of convergence** of the Maclaurin series of `Hl` is `1` or at least `‖a‖`
(Ronveaux, Part A, (3.3.9); Kristensson, Theorem 8.1). For `‖a‖ ≤ 1` the second alternative holds,
by `TauCeti.le_radius_heunLocalSeries`. -/
theorem radius_heunLocalSeries :
    (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius = 1 ∨
      (‖a‖₊ : ENNReal) ≤ (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius := by
  rcases le_or_gt ‖a‖ 1 with ha | ha
  · refine .inr ?_
    have h := le_radius_heunLocalSeries (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    rwa [min_eq_right ha, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal] at h
  · rcases radius_heunLocalSeries_eq ha.ne' with h | h | h
    · exact .inl h
    · exact .inr h.ge
    · exact .inr (h ▸ le_top)

end TauCeti
