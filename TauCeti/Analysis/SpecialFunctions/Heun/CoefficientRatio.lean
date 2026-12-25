/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import TauCeti.Analysis.SpecificLimits.PoincarePerron

/-!
# The coefficient ratios and the radius of convergence of the local Heun function

Write `cⱼ = heunLocalCoeff a q α β γ δ j`. For `a ≠ 0` and `γ ∉ {0, −1, −2, …}`, these are the
Maclaurin coefficients of `Hl(a, q; α, β, γ, δ; z)`. The defining recurrence uses `x / 0 = 0`
for all parameters. In particular, for `a = 0` the series is the constant `1`.

For `a ≠ 0`, the denominator `Rⱼ` is eventually nonzero, so for large `j` we have
`Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁`. Dividing by `j²` gives the limiting characteristic equation
`a t² - (1 + a) t + 1 = 0` with roots `1` and `1/a`. For `‖a‖ ≠ 1` these have distinct moduli,
so if the series does not terminate, `cⱼ₊₁ / cⱼ` tends to `1` or to `1/a`.

## Main results

* `TauCeti.eventually_heunLocalCoeff_ne_zero`: for `‖a‖ ≠ 1`, a series that does not terminate has
  only finitely many vanishing coefficients.
* `TauCeti.tendsto_heunLocalCoeff_succ_div`: the ratio `cⱼ₊₁ / cⱼ` then tends to `1` or to `1/a`.
* `TauCeti.radius_heunLocalSeries_eq_one_or_eq_nnnorm_or_eq_top`: for `‖a‖ ≠ 1` the radius
  is `1`, `‖a‖` or `∞`.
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

/-! ### The ratio of consecutive coefficients -/

/-- The defining recurrence of `heunLocalCoeff` in Poincaré–Perron form. -/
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

/-- For `‖a‖ ≠ 1`, if infinitely many terms of `heunLocalCoeff` are nonzero, then all but
finitely many are. -/
theorem eventually_heunLocalCoeff_ne_zero (ha : ‖a‖ ≠ 1)
    (h : ∃ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0) :
    ∀ᶠ j in atTop, heunLocalCoeff a q α β γ δ j ≠ 0 :=
  eventually_ne_zero_of_difference_eq_zero (by simpa [eq_comm] using ha)
    (tendsto_neg_heunQ_add_div_heunR (ne_zero_of_frequently h)) tendsto_heunP_div_heunR_succ
    (.of_forall heunLocalCoeff_difference_eq_zero) h

/-- **The ratio of consecutive terms** of `heunLocalCoeff` (Ronveaux, Part A, (3.3.9)).
For `‖a‖ ≠ 1`, if infinitely many coefficients `cⱼ` are nonzero, then `cⱼ₊₁ / cⱼ` tends to `1` or to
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

/-- For `‖a‖ ≠ 1` the series defined by `heunLocalCoeff` has radius `1`, `‖a‖` or `∞`. -/
theorem radius_heunLocalSeries_eq_one_or_eq_nnnorm_or_eq_top (ha : ‖a‖ ≠ 1) :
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
    exact radius_eq_top_of_eventually_eq_zero _
      (h.mono fun _ hn => ofScalars_eq_zero_of_scalar_zero ℂ hn)

/-- **The radius of convergence** of the series defined by `heunLocalCoeff` is `1` or at least `‖a‖`
(Ronveaux, Part A, (3.3.9); Kristensson, Theorem 8.1). For `‖a‖ ≤ 1` the second alternative holds,
by `TauCeti.le_radius_heunLocalSeries`. -/
theorem radius_heunLocalSeries :
    (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius = 1 ∨
      (‖a‖₊ : ENNReal) ≤ (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius := by
  rcases le_or_gt ‖a‖ 1 with ha | ha
  · refine .inr ?_
    have h := le_radius_heunLocalSeries (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    rwa [min_eq_right ha, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal] at h
  · rcases radius_heunLocalSeries_eq_one_or_eq_nnnorm_or_eq_top ha.ne' with h | h | h
    · exact .inl h
    · exact .inr h.ge
    · exact .inr (h ▸ le_top)

end TauCeti
