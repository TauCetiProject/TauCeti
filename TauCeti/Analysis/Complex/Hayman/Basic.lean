/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Complex.PowerSeries.Moments
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.Basic

/-!
# Hayman's saddle-point quantities

For a function `G` on the complex plane, Hayman's saddle-point quantities on the positive axis are
`a(r) = r G′(r)/G(r)` (`TauCeti.haymanA`, the real part of that quotient) and `b(r) = r a′(r)`
(`TauCeti.haymanB`); `TauCeti.leftNhdsRadius ρ` is the filter of real `r → ρ⁻` for a radius
`ρ ∈ (0, ∞]`, equal to `atTop` for `ρ = ∞` (`TauCeti.leftNhdsRadius_top`) and to `𝓝[<] R` at a
positive finite radius `R` (`TauCeti.leftNhdsRadius_ofReal`, `TauCeti.leftNhdsRadius_coe`); the
intervals `R < r < ρ` with `0 ≤ R < ρ` form a basis of it (`TauCeti.hasBasis_leftNhdsRadius`).

When `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with real `aₙ`, `G` is real at the real
points `r` of the disc, with `r G′(r) = ∑ n aₙ rⁿ` by termwise differentiation
(`TauCeti.ofReal_mul_deriv_eq_tsum` in `TauCeti.Analysis.Analytic.OfScalars`). For `aₙ ≥ 0`,
`r ≥ 0` and `G(r) ≠ 0`,
`a(r)` is the mean of the Boltzmann law `n ↦ aₙ rⁿ / G(r)` (`TauCeti.haymanA_eq_tsum_div`).
If `aₙ ≥ 0` and two coefficients are nonzero,
`a` is strictly increasing on `(0, ρ)` (`TauCeti.haymanA_strictMonoOn`): for `r < s`, the
difference `(∑ n aₙ sⁿ)(∑ aₘ rᵐ) - (∑ n aₙ rⁿ)(∑ aₘ sᵐ)` is a double series whose symmetrization
`½ ∑ aₙ aₘ (n - m)(sⁿ rᵐ - rⁿ sᵐ)` has nonnegative terms, positive at the two nonzero
coefficients (`TauCeti.tsum_natCast_mul_mul_pow_mul_tsum_lt`). For `aₙ ≥ 0`, the saddle-point
bound is `aₙ ≤ G(r)/rⁿ` at every `r > 0` where the series converges
(`TauCeti.le_div_pow_of_hasSum` in `TauCeti.Analysis.Complex.PowerSeries.Moments`).

## Main definitions

* `TauCeti.leftNhdsRadius`: the filter of `r → ρ⁻`.
* `TauCeti.haymanA`: Hayman's `a(r) = Re (r G′(r)/G(r))`.
* `TauCeti.haymanB`: Hayman's `b(r) = r a′(r)`.

## Main results

* `TauCeti.hasBasis_leftNhdsRadius`, `TauCeti.mem_leftNhdsRadius_iff`: basis and membership for the
  filter `r → ρ⁻`.
* `TauCeti.haymanA_cexp`: `a(r) = Re (r f′(r))` for `G = e^f`.
* `TauCeti.haymanA_eq_tsum_div`: `a(r) = (∑ n aₙ rⁿ)/G(r)` for a power series with real
  coefficients.
* `TauCeti.haymanA_strictMonoOn`: `a` is strictly increasing on `(0, ρ)` for `aₙ ≥ 0`
  with at least two nonzero coefficients.
* `TauCeti.haymanA_mul`, `TauCeti.haymanB_mul`: `a` and `b` are additive under products,
  `a_{GH} = a_G + a_H` and `b_{GH} = b_G + b_H`, at real points where `G` and `H` are analytic and
  nonzero.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: (47)–(48), p. 564; Note VIII.4, p. 550.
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

/-- At a positive finite radius `R : ℝ≥0` the filter is the ordinary left neighbourhood. -/
@[simp] theorem leftNhdsRadius_coe {R : ℝ≥0} (hR : 0 < R) :
    leftNhdsRadius R = 𝓝[<] (R : ℝ) := by
  rw [← ENNReal.ofReal_coe_nnreal, leftNhdsRadius_ofReal (NNReal.coe_pos.2 hR)]

/-- For `ρ = 1`, `r → ρ⁻` is the left neighbourhood of `1`. -/
@[simp] theorem leftNhdsRadius_one : leftNhdsRadius 1 = 𝓝[<] 1 := by
  simpa using leftNhdsRadius_coe one_pos

/-- At radius `0` there is no real `r` with `0 ≤ r < 0` to approach from, so the filter is `⊥`. -/
@[simp] theorem leftNhdsRadius_zero : leftNhdsRadius 0 = ⊥ := by
  simp [leftNhdsRadius]

/-- Approaching a nonzero radius from below gives a nontrivial filter. -/
instance leftNhdsRadius_neBot {ρ : ℝ≥0∞} [NeZero ρ] : (leftNhdsRadius ρ).NeBot := by
  by_cases ht : ρ = ⊤
  · rw [ht, leftNhdsRadius_top]; infer_instance
  rw [← ENNReal.ofReal_toReal ht, leftNhdsRadius_ofReal (ENNReal.toReal_pos NeZero.out ht)]
  infer_instance

/-- For `ρ ≠ 0`, the sets `{r | R < r < ρ}` with `0 ≤ R < ρ` form a basis of `r → ρ⁻`. -/
theorem hasBasis_leftNhdsRadius {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) :
    (leftNhdsRadius ρ).HasBasis (fun R : ℝ ↦ 0 ≤ R ∧ ENNReal.ofReal R < ρ)
      fun R ↦ {r | R < r ∧ ENNReal.ofReal r < ρ} := by
  refine ((nhdsLT_basis_of_exists_lt ⟨0, pos_of_ne_zero hρ⟩).comap ENNReal.ofReal).to_hasBasis
    (fun x hx ↦ ?_) fun R hR ↦ ⟨ENNReal.ofReal R, hR.2, fun r hr ↦
      ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.1).1 hr.1, hr.2⟩⟩
  have hx' : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal (ne_top_of_lt hx)
  refine ⟨x.toReal, ⟨ENNReal.toReal_nonneg, hx'.trans_lt hx⟩, fun r hr ↦ ⟨?_, hr.2⟩⟩
  exact hx'.symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hr.1)

/-- Membership in the filter `r → ρ⁻`, for `ρ ≠ 0`: a set belongs to it exactly when it contains
all real `r` with `R < r < ρ`, for some real `0 ≤ R < ρ`. -/
theorem mem_leftNhdsRadius_iff {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) {t : Set ℝ} :
    t ∈ leftNhdsRadius ρ ↔ ∃ R : ℝ, 0 ≤ R ∧ ENNReal.ofReal R < ρ ∧
      ∀ r, R < r → ENNReal.ofReal r < ρ → r ∈ t := by
  simp only [(hasBasis_leftNhdsRadius hρ).mem_iff, Set.subset_def, Set.mem_ofPred_eq,
    and_imp, and_assoc]

/-- For `R < ρ`, eventually `R < r < ρ` as `r → ρ⁻`. The real `R` may be negative, provided that
`ρ ≠ 0`. -/
theorem eventually_lt_and_ofReal_lt_leftNhdsRadius {ρ : ℝ≥0∞} {R : ℝ}
    (hRρ : ENNReal.ofReal R < ρ) : ∀ᶠ r in leftNhdsRadius ρ, R < r ∧ ENNReal.ofReal r < ρ := by
  have hmem := (hasBasis_leftNhdsRadius (zero_le.trans_lt hRρ).ne').mem_of_mem (i := max R 0)
    ⟨le_max_right R 0, by simpa [ENNReal.ofReal_max] using hRρ⟩
  filter_upwards [hmem] with r hr using ⟨(le_max_left R 0).trans_lt hr.1, hr.2⟩

/-- The sets `{r | R < r < ρ}`, which form a basis of `r → ρ⁻`, are intervals. -/
theorem ordConnected_setOf_lt_and_ofReal_lt (R : ℝ) (ρ : ℝ≥0∞) :
    {r : ℝ | R < r ∧ ENNReal.ofReal r < ρ}.OrdConnected :=
  Set.ordConnected_Ioi.inter (Set.ordConnected_Iio.preimage_mono ENNReal.ofReal_mono)

/-- Eventually, as `r → ρ⁻`, the real argument is positive and inside the disc of radius `ρ`. At
`ρ = 0` the filter is trivial and the statement is vacuous. -/
theorem eventually_pos_and_ofReal_lt_leftNhdsRadius (ρ : ℝ≥0∞) :
    ∀ᶠ r in leftNhdsRadius ρ, 0 < r ∧ ENNReal.ofReal r < ρ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · exact eventually_lt_and_ofReal_lt_leftNhdsRadius
      (ENNReal.ofReal_zero.trans_lt (pos_of_ne_zero hρ))

/-- At a real point where `G` is analytic and nonzero, Hayman's `a` is differentiable. -/
theorem differentiableAt_haymanA {G : ℂ → ℂ} {r : ℝ} (hG : AnalyticAt ℂ G r) (hG₀ : G r ≠ 0) :
    DifferentiableAt ℝ (haymanA G) r := by
  have h : AnalyticAt ℂ (fun z ↦ z * deriv G z / G z) r := (analyticAt_id.mul hG.deriv).div hG hG₀
  rw [show haymanA G = fun x : ℝ ↦ ((x : ℂ) * deriv G x / G x).re from funext (haymanA_def G)]
  exact (HasDerivAt.real_of_complex h.differentiableAt.hasDerivAt).differentiableAt

/-- **Hayman's `a` is additive under products**: `a_{GH}(r) = a_G(r) + a_H(r)` at a real point
where `G` and `H` are differentiable and nonzero. -/
theorem haymanA_mul {G H : ℂ → ℂ} {r : ℝ} (hG : DifferentiableAt ℂ G r)
    (hH : DifferentiableAt ℂ H r) (hG₀ : G r ≠ 0) (hH₀ : H r ≠ 0) :
    haymanA (fun z ↦ G z * H z) r = haymanA G r + haymanA H r := by
  simp only [haymanA_def, mul_div_assoc, ← logDeriv_apply]
  rw [← Pi.mul_def, logDeriv_mul _ hG₀ hH₀ hG hH, mul_add,
    Complex.add_re]

/-- **Hayman's `b` is additive under products**: `b_{GH}(r) = b_G(r) + b_H(r)` at a real point
where `G` and `H` are analytic and nonzero. -/
theorem haymanB_mul {G H : ℂ → ℂ} {r : ℝ} (hG : AnalyticAt ℂ G r) (hH : AnalyticAt ℂ H r)
    (hG₀ : G r ≠ 0) (hH₀ : H r ≠ 0) :
    haymanB (fun z ↦ G z * H z) r = haymanB G r + haymanB H r := by
  have hc : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 r) (𝓝 (r : ℂ)) :=
    Complex.continuous_ofReal.continuousAt
  have hev : haymanA (fun z ↦ G z * H z) =ᶠ[𝓝 r] fun x ↦ haymanA G x + haymanA H x := by
    filter_upwards [hc.eventually hG.eventually_analyticAt, hc.eventually hH.eventually_analyticAt,
      hc.eventually (hG.continuousAt.eventually_ne hG₀),
      hc.eventually (hH.continuousAt.eventually_ne hH₀)] with x h₁ h₂ h₃ h₄
    exact haymanA_mul h₁.differentiableAt h₂.differentiableAt h₃ h₄
  rw [haymanB_def, haymanB_def, haymanB_def, hev.deriv_eq,
    deriv_fun_add (differentiableAt_haymanA hG hG₀) (differentiableAt_haymanA hH hH₀), mul_add]

variable {a : ℕ → ℝ} {ρ : ℝ≥0∞} {G : ℂ → ℂ}

/-- For a power series with real coefficients, `a(r) = (∑ n aₙ rⁿ)/G(r)` at every real `r` in the
disc of radius `ρ`; for `aₙ ≥ 0`, `r ≥ 0` and `G(r) ≠ 0` this is the mean of the Boltzmann law
`n ↦ aₙ rⁿ/G(r)`. -/
theorem haymanA_eq_tsum_div
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ}
    (hz : (r : ℂ) ∈ eball (0 : ℂ) ρ) :
    haymanA G r = (∑' n : ℕ, (n : ℝ) * a n * r ^ n) / (G r).re := by
  rw [haymanA, ofReal_mul_deriv_eq_tsum hG hz, ← (hG r hz).ofReal_re_eq_of_mul_pow,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]

/-- **Hayman's `a(r)` is strictly increasing** on `(0, ρ)` for coefficients `aₙ ≥ 0`, at least two
of them nonzero (Flajolet–Sedgewick, Note VIII.4). So the saddle-point equation `a(r) = x` has at
most one root in `(0, ρ)`, and the roots, when they exist, increase with `x`. -/
theorem haymanA_strictMonoOn {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hmono : ∃ m n, m ≠ n ∧ a m ≠ 0 ∧ a n ≠ 0) {ρ : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) :
    StrictMonoOn (haymanA G) {r | 0 < r ∧ ENNReal.ofReal r < ρ} := by
  obtain ⟨m₀, n₀, hmn, hm, hn⟩ := hmono
  intro r hr s hs hrs
  have hmem {x : ℝ} (hx : x ∈ {r | 0 < r ∧ ENNReal.ofReal r < ρ}) : (x : ℂ) ∈ eball (0 : ℂ) ρ :=
    (ofReal_mem_eball_zero_iff hx.1.le).2 hx.2
  have hS (x : ℝ) (hx : x ∈ {r | 0 < r ∧ ENNReal.ofReal r < ρ}) :
      HasSum (fun n ↦ a n * x ^ n) (G x).re ∧ 0 < (G x).re := by
    have h := (hG x (hmem hx)).re_mul_pow_ofReal
    refine ⟨h, h.tsum_eq ▸ h.summable.tsum_pos (fun n ↦ by have := ha n; have := hx.1; positivity)
      m₀ (mul_pos ((ha m₀).lt_of_ne' hm) (pow_pos hx.1 m₀))⟩
  obtain ⟨hSr, hr0⟩ := hS r hr
  obtain ⟨hSs, hs0⟩ := hS s hs
  rw [haymanA_eq_tsum_div hG (hmem hr), haymanA_eq_tsum_div hG (hmem hs),
    div_lt_div_iff₀ hr0 hs0, ← hSr.tsum_eq, ← hSs.tsum_eq]
  have hsρ := mem_eball_zero_iff.mp (hmem hs)
  have hrad := hsρ.trans_le
    (hasFPowerSeriesOnBall_of_hasSum_mul_pow (zero_le.trans_lt hsρ) hG).r_le
  exact tsum_natCast_mul_mul_pow_mul_tsum_lt ha hr.1 hrs
    (by simpa only [pow_one, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
      Real.norm_of_nonneg (ha _)] using
      FormalMultilinearSeries.summable_pow_mul_norm_mul_pow_of_lt_radius _ 1 hrad) hmn hm hn

/-- For an exponential `G = e^f`, `a(r) = Re (r f′(r))` at every real `r` where `f` is complex
differentiable. -/
theorem haymanA_cexp {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableAt ℂ f r) :
    haymanA (fun z ↦ Complex.exp (f z)) r = ((r : ℂ) * deriv f r).re := by
  rw [haymanA_def, deriv_cexp hf, mul_left_comm, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

end TauCeti

end
