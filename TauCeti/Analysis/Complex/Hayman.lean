/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.Moments
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Hayman's saddle-point quantities

For a function `G` on the complex plane, Hayman's saddle-point quantities on the positive axis are
`a(r) = r G′(r)/G(r)` (`TauCeti.haymanA`, the real part of that quotient) and `b(r) = r a′(r)`
(`TauCeti.haymanB`); `TauCeti.leftNhdsRadius ρ` is the filter of real `r → ρ⁻` for a radius
`ρ ∈ (0, ∞]`, equal to `atTop` for `ρ = ∞` (`TauCeti.leftNhdsRadius_top`).

When `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with real `aₙ`, `G` is real on `[0, ρ)`, with
`r G′(r) = ∑ n aₙ rⁿ` by termwise differentiation. For `aₙ ≥ 0` and `G(r) ≠ 0`,
`a(r)` is the mean of the Boltzmann law `n ↦ aₙ rⁿ / G(r)` (`TauCeti.haymanA_eq_tsum_div`).
If `aₙ ≥ 0` and two coefficients are nonzero,
`a` is strictly increasing on `(0, ρ)` (`TauCeti.haymanA_strictMonoOn`): for `r < s`, the
difference `(∑ n aₙ sⁿ)(∑ aₘ rᵐ) - (∑ n aₙ rⁿ)(∑ aₘ sᵐ)` is a double series whose symmetrization
`½ ∑ aₙ aₘ (n - m)(sⁿ rᵐ - rⁿ sᵐ)` has nonnegative terms, positive at the two nonzero
coefficients (`TauCeti.tsum_mul_tsum_lt`). For `aₙ ≥ 0`, the saddle-point bound is
`aₙ ≤ G(r)/rⁿ` for `0 < r < ρ` (`TauCeti.le_div_pow_of_hasSum`).

## Main definitions

* `TauCeti.leftNhdsRadius`: the filter of `r → ρ⁻`.
* `TauCeti.haymanA`: Hayman's `a(r) = Re (r G′(r)/G(r))`.
* `TauCeti.haymanB`: Hayman's `b(r) = r a′(r)`.

## Main results

* `TauCeti.haymanA_eq_tsum_div`: `a(r) = (∑ n aₙ rⁿ)/G(r)` for a power series with real
  coefficients.
* `TauCeti.haymanA_strictMonoOn`: `a` is strictly increasing on `(0, ρ)` for `aₙ ≥ 0`
  with at least two nonzero coefficients.
* `TauCeti.le_div_pow_of_hasSum`: saddle-point bound `aₙ ≤ G(r)/rⁿ` for `aₙ ≥ 0` and `0 < r < ρ`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: (47)–(48), p. 564; Note VIII.4, p. 550; Corollary VIII.1, p. 549.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989, Chapter II, § 7.
-/

public section

noncomputable section

open Filter Topology Metric
open scoped ENNReal NNReal

namespace TauCeti

/-- The filter of real `r` tending to `ρ` from below, for `ρ ∈ (0, ∞]`; it is `atTop` when
`ρ = ∞` (`TauCeti.leftNhdsRadius_top`). -/
def leftNhdsRadius (ρ : ℝ≥0∞) : Filter ℝ :=
  comap ENNReal.ofReal (𝓝[<] ρ)

/-- Hayman's `a(r) = r G′(r)/G(r)` on the positive axis (its real part). -/
def haymanA (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  ((r : ℂ) * deriv G r / G r).re

/-- Hayman's `b(r) = r a′(r)`. -/
def haymanB (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * deriv (haymanA G) r

/-- Defining equation of `TauCeti.leftNhdsRadius`. -/
theorem leftNhdsRadius_def (ρ : ℝ≥0∞) :
    leftNhdsRadius ρ = comap ENNReal.ofReal (𝓝[<] ρ) := (rfl)

/-- Defining equation of `TauCeti.haymanA`. -/
theorem haymanA_def (G : ℂ → ℂ) (r : ℝ) : haymanA G r = ((r : ℂ) * deriv G r / G r).re := (rfl)

/-- Defining equation of `TauCeti.haymanB`. -/
theorem haymanB_def (G : ℂ → ℂ) (r : ℝ) : haymanB G r = r * deriv (haymanA G) r := (rfl)

/-- For `ρ = ∞`, `r → ρ⁻` is `r → ∞`. -/
@[simp] theorem leftNhdsRadius_top : leftNhdsRadius ⊤ = atTop := by
  refine le_antisymm (fun t ht ↦ ?_) (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2
    ⟨ENNReal.tendsto_ofReal_atTop, .of_forall fun _ ↦ ENNReal.ofReal_lt_top⟩))
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 ht
  refine ⟨Set.Ioi (ENNReal.ofReal (max c 0)), mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds ENNReal.ofReal_lt_top), fun x hx ↦ hc x ?_⟩
  have hx' : max c 0 < x := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hx
  exact (le_max_left _ _).trans hx'.le

/-- At a positive finite radius the filter is the ordinary left neighbourhood. -/
@[simp] theorem leftNhdsRadius_ofReal {R : ℝ} (hR : 0 < R) :
    leftNhdsRadius (ENNReal.ofReal R) = 𝓝[<] R := by
  refine le_antisymm (fun t ht ↦ ?_) (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2
    ⟨ENNReal.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩))
  · obtain ⟨c, hc, hct⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
    refine ⟨Set.Ioo (ENNReal.ofReal (max c 0)) (ENNReal.ofReal R),
      Ioo_mem_nhdsLT ((ENNReal.ofReal_lt_ofReal_iff hR).2 (max_lt hc hR)), fun x hx ↦ hct ?_⟩
    exact ⟨(le_max_left _ _).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hx.1),
      (ENNReal.ofReal_lt_ofReal_iff hR).1 hx.2⟩
  · exact eventually_mem_nhdsWithin.mono fun _ hx ↦ (ENNReal.ofReal_lt_ofReal_iff hR).2 hx

/-- Approaching a nonzero radius from below gives a nontrivial filter. -/
theorem neBot_leftNhdsRadius {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) : (leftNhdsRadius ρ).NeBot := by
  by_cases ht : ρ = ⊤
  · rw [ht, leftNhdsRadius_top]; infer_instance
  rw [← ENNReal.ofReal_toReal ht, leftNhdsRadius_ofReal (ENNReal.toReal_pos hρ ht)]
  infer_instance

/-- Eventually the real argument is positive and inside the disc. -/
theorem eventually_leftNhdsRadius {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) :
    ∀ᶠ r in leftNhdsRadius ρ, 0 < r ∧ ENNReal.ofReal r < ρ := by
  exact ⟨Set.Ioo 0 ρ, Ioo_mem_nhdsLT (pos_of_ne_zero hρ),
    fun _ hx ↦ ⟨ENNReal.ofReal_pos.mp hx.1, hx.2⟩⟩

variable {a : ℕ → ℝ} {ρ : ℝ≥0∞} {G : ℂ → ℂ}

/-- For a power series with real coefficients, `a(r) = (∑ n aₙ rⁿ)/G(r)` on `[0, ρ)`; for
`aₙ ≥ 0` and `G(r) ≠ 0` this is the mean of the Boltzmann law `n ↦ aₙ rⁿ/G(r)`. -/
theorem haymanA_eq_tsum_div
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : ENNReal.ofReal r < ρ) :
    haymanA G r = (∑' n : ℕ, (n : ℝ) * a n * r ^ n) / (G r).re := by
  have hz := (ofReal_mem_eball_zero_iff hr).2 hrρ
  have h := hasFPowerSeriesOnBall_of_hasSum_mul_pow (zero_le.trans_lt hrρ) hG
  have hd := h.hasSum_mul_deriv_ofScalars (mem_eball_zero_iff.mp hz)
  have he : (r : ℂ) * deriv G r = ((∑' n : ℕ, (n : ℝ) * a n * r ^ n : ℝ) : ℂ) := by
    rw [← hd.tsum_eq, Complex.ofReal_tsum]
    simp
  rw [haymanA, he, ← (hG r hz).ofReal_re_eq_of_mul_pow,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]

/-- **The saddle-point equation has its root increasing**: for coefficients `aₙ ≥ 0`, not all
supported at one index, `a(r)` is strictly increasing on `(0, ρ)`
(Flajolet–Sedgewick, Note VIII.4). -/
theorem haymanA_strictMonoOn {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hmono : ∃ m n, m ≠ n ∧ a m ≠ 0 ∧ a n ≠ 0) {ρ : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) :
    StrictMonoOn (haymanA G) {r | 0 < r ∧ ENNReal.ofReal r < ρ} := by
  obtain ⟨m₀, n₀, hmn, hm, hn⟩ := hmono
  intro r hr s hs hrs
  have hS (x : ℝ) (hx : x ∈ {r | 0 < r ∧ ENNReal.ofReal r < ρ}) :
      HasSum (fun n ↦ a n * x ^ n) (G x).re ∧ 0 < (G x).re := by
    have h := (hG x ((ofReal_mem_eball_zero_iff hx.1.le).2 hx.2)).re_mul_pow_ofReal
    refine ⟨h, h.tsum_eq ▸ h.summable.tsum_pos (fun n ↦ by have := ha n; have := hx.1; positivity)
      m₀ (mul_pos ((ha m₀).lt_of_ne' hm) (pow_pos hx.1 m₀))⟩
  obtain ⟨hSr, hr0⟩ := hS r hr
  obtain ⟨hSs, hs0⟩ := hS s hs
  rw [haymanA_eq_tsum_div hG hr.1.le hr.2, haymanA_eq_tsum_div hG hs.1.le hs.2,
    div_lt_div_iff₀ hr0 hs0, ← hSr.tsum_eq, ← hSs.tsum_eq]
  exact tsum_mul_tsum_lt ha hr.1 hrs
    (by simpa only [pow_one, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
      Real.norm_eq_abs, abs_of_nonneg (ha _)] using
      summable_pow_mul_norm_mul_pow hG 1 ((ofReal_mem_eball_zero_iff hs.1.le).2 hs.2)) hmn hm hn

/-- **The saddle-point bound.** If `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with `aₙ ≥ 0`, then
`aₙ ≤ G(r)/rⁿ` for every `0 < r < ρ` (Flajolet–Sedgewick, Corollary VIII.1). -/
theorem le_div_pow_of_hasSum (ha : ∀ n, 0 ≤ a n)
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ} (hr : 0 < r)
    (hrρ : ENNReal.ofReal r < ρ) (n : ℕ) : a n ≤ (G r).re / r ^ n := by
  have h := (hG r ((ofReal_mem_eball_zero_iff hr.le).2 hrρ)).re_mul_pow_ofReal
  rw [le_div_iff₀ (pow_pos hr n), ← h.tsum_eq]
  exact h.summable.le_tsum n fun j _ ↦ by have := ha j; positivity

end TauCeti

end
