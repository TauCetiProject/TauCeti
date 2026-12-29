/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Asymptotics.Gevrey.Algebra
import TauCeti.Analysis.Asymptotics.Gevrey.Poincare

/-!
# Gevrey asymptotics and monodromy

In the coordinate `x = exp ζ` of `TauCeti.logSector`, a turn about `x = 0` is the translation
`ζ ↦ ζ + 2πi`. It does not change the terms `aₙ xⁿ` of a series. So the translate by `2πi` of a
function Gevrey asymptotic to `∑ aₙ xⁿ` is Gevrey asymptotic to the same series on the translated
sector (`TauCeti.IsGevreyAsymp.comp_sub_two_pi_mul_I`), and it is in general a different function of
`x`. This is the case `c = -2π` of the rotation `x ↦ e^{ic} x`
(`TauCeti.IsGevreyAsymp.comp_add_ofReal_mul_I`).

If the function is single-valued on a sector of opening larger than `2π`, then the series converges
(`TauCeti.IsGevreyAsymp.isGevrey_zero_of_add_two_pi_mul_I`): the function is then holomorphic and
bounded on a punctured disc, so that it extends holomorphically to `x = 0`, and `∑ aₙ xⁿ` is its
Taylor series.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definition 1.2.7.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s α β ρ : ℝ} {a : ℕ → E}
  {f : ℂ → E}

/-- **Rotation of the sector.** If `f` is Gevrey asymptotic to `∑ aₙ xⁿ`, `x = exp ζ`, then
`f(e^{ic} x)` is Gevrey asymptotic of the same order to `∑ e^{inc} aₙ xⁿ` on the rotated sector. -/
theorem IsGevreyAsymp.comp_add_ofReal_mul_I (h : IsGevreyAsymp s a f α β ρ) (c : ℝ) :
    IsGevreyAsymp s (fun n ↦ cexp (n * (c * I)) • a n) (fun ζ ↦ f (ζ + c * I)) (α - c) (β - c)
      ρ := by
  have him (ζ : ℂ) : (ζ + c * I).im = ζ.im + c := by simp
  have hre (ζ : ℂ) : (ζ + c * I).re = ζ.re := by simp
  refine isGevreyAsymp_iff.2 ⟨h.differentiableOn.comp (by fun_prop) fun ζ hζ ↦ ?_,
    fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_logSector.1 hζ
    exact mem_logSector.2 ⟨by rwa [hre], by rw [him]; linarith, by rw [him]; linarith⟩
  · obtain ⟨C, A, hCA⟩ := h.exists_bound (α' := α' + c) (β' := β' + c) (by linarith)
      (by linarith) hρ' hρ
    refine ⟨C, A, fun N ζ h1 h2 ↦ ?_⟩
    have hb := hCA N (ζ + c * I) (by rwa [hre])
      ⟨by rw [him]; linarith [h2.1], by rw [him]; linarith [h2.2]⟩
    simpa only [mul_add, exp_add, mul_smul, hre] using hb

/-- A turn about `x = 0`, `x = exp ζ`, moves the sector of a Gevrey asymptotic function but does not
change the series. -/
theorem IsGevreyAsymp.comp_sub_two_pi_mul_I (h : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s a (fun ζ ↦ f (ζ - 2 * π * I)) (α + 2 * π) (β + 2 * π) ρ := by
  have hexp (n : ℕ) : cexp (-(n * (2 * π * I))) = 1 := by
    rw [exp_neg, exp_nat_mul_two_pi_mul_I, inv_one]
  simpa [hexp, sub_eq_add_neg] using h.comp_add_ofReal_mul_I (-(2 * π))

/-- Gevrey asymptotics in the completion of the space of values. -/
private theorem IsGevreyAsymp.toCompletion (h : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s (fun n ↦ (a n : UniformSpace.Completion E))
      (fun ζ ↦ (f ζ : UniformSpace.Completion E)) α β ρ := by
  let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  refine isGevreyAsymp_iff.2
    ⟨J.toContinuousLinearMap.differentiable.comp_differentiableOn h.differentiableOn,
      fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C, A, hCA⟩ := h.exists_bound hα hβ hρ' hρ
  refine ⟨C, A, fun N ζ h1 h2 ↦ ?_⟩
  have hJ : J (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) =
      J (f ζ) - ∑ n ∈ Finset.range N, cexp (n * ζ) • J (a n) := by
    simp only [map_sub, map_sum, map_smul]
  exact (congrArg norm hJ).symm.trans_le ((J.norm_map _).trans_le (hCA N ζ h1 h2))

/-- The principal logarithm of `y ≠ 0` is `log (-y) + πi`, up to a full turn. -/
private theorem log_eq_or_eq_sub {y : ℂ} (hy : y ≠ 0) :
    log y = log (-y) + π * I ∨ log y = log (-y) + π * I - 2 * π * I := by
  have hexp : cexp (log (-y) + π * I) = y := by
    rw [exp_add, exp_log (neg_ne_zero.2 hy), exp_pi_mul_I, mul_neg_one, neg_neg]
  have him : (log (-y) + π * I).im = arg (-y) + π := by simp [log_im]
  have him' : (log (-y) + π * I - 2 * π * I).im = arg (-y) + π - 2 * π := by simp [log_im]
  rcases le_or_gt (arg (-y)) 0 with h | h
  · left
    rw [← log_exp (x := log (-y) + π * I) (by rw [him]; linarith [neg_pi_lt_arg (-y), Real.pi_pos])
      (by rw [him]; linarith), hexp]
  · right
    rw [← log_exp (x := log (-y) + π * I - 2 * π * I) (by rw [him']; linarith)
      (by rw [him']; linarith [arg_le_pi (-y), Real.pi_pos]), exp_sub, exp_two_pi_mul_I, div_one,
      hexp]

/-- A function on a sector containing `-π ≤ arg x ≤ π` that is invariant under a turn about `x = 0`
is a holomorphic function of `x` on a punctured disc. -/
private theorem differentiableOn_comp_log (hf : DifferentiableOn ℂ f (logSector α β ρ))
    (hα : α < -π) (hβ : π < β) (hper : ∀ ζ ∈ logSector α β ρ,
      ζ + 2 * π * I ∈ logSector α β ρ → f (ζ + 2 * π * I) = f ζ) :
    DifferentiableOn ℂ (fun x ↦ f (log x)) (Metric.ball 0 ρ \ {0}) := by
  intro x ⟨hx, hx0⟩
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hre : Real.log ‖x‖ < Real.log ρ := Real.log_lt_log hx0' (mem_ball_zero_iff.1 hx)
  have hfd {ζ : ℂ} (hζ : ζ ∈ logSector α β ρ) : DifferentiableAt ℂ f ζ :=
    hf.differentiableAt (isOpen_logSector.mem_nhds hζ)
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hs : x ∈ slitPlane
  · refine (hfd (mem_logSector.2 ⟨by rwa [log_re], ?_, ?_⟩)).comp x (differentiableAt_id.clog hs)
    · rw [log_im]; linarith [neg_pi_lt_arg x]
    · rw [log_im]; linarith [arg_le_pi x]
  -- On the negative real axis use the branch of the logarithm that is continuous there.
  have hs' : -x ∈ slitPlane := by
    rcases mem_slitPlane_or_neg_mem_slitPlane hx0 with h | h
    · exact (hs h).elim
    · exact h
  have hxim : x.im = 0 := by
    by_contra h
    exact hs (mem_slitPlane_iff.2 (Or.inr h))
  have hxre : 0 < (-x).re := by
    rcases mem_slitPlane_iff.1 hs' with h | h
    · exact h
    · simp [hxim] at h
  let L (y : ℂ) : ℂ := log (-y) + π * I
  have hLd : DifferentiableAt ℂ L x :=
    (differentiableAt_fun_id.fun_neg.clog hs').add_const _
  have hLim : (L x).im = π := by
    have : arg (-x) = 0 := arg_eq_zero_iff.2 ⟨hxre.le, by simp [hxim]⟩
    simp [L, log_im, this]
  have hLre (y : ℂ) : (L y).re = Real.log ‖y‖ := by simp [L, log_re]
  have hLmem : L x ∈ logSector α β ρ :=
    mem_logSector.2 ⟨by rwa [hLre], by rw [hLim]; linarith [Real.pi_pos], by rwa [hLim]⟩
  have hLmem' : L x - 2 * π * I ∈ logSector α β ρ := by
    refine mem_logSector.2 ⟨by simpa [hLre] using hre, ?_, ?_⟩ <;>
    · simp only [sub_im, hLim, mul_I_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im]
      linarith [Real.pi_pos]
  have heq : (fun y ↦ f (log y)) =ᶠ[𝓝 x] fun y ↦ f (L y) := by
    filter_upwards [hLd.continuousAt.eventually (isOpen_logSector.mem_nhds hLmem),
      (hLd.continuousAt.sub_const (2 * π * I)).eventually (isOpen_logSector.mem_nhds hLmem'),
      isOpen_ne.mem_nhds hx0] with y hy hy' hy0
    rcases log_eq_or_eq_sub hy0 with h | h
    · rw [h]
    · rw [h, ← hper _ hy' (by rwa [sub_add_cancel]), sub_add_cancel]
  exact ((hfd hLmem).comp x hLd).congr_of_eventuallyEq heq

/-- The theorem `TauCeti.IsGevreyAsymp.isGevrey_zero_of_add_two_pi_mul_I` for values in a complete
space and a sector containing `-π ≤ arg x ≤ π`. -/
private theorem isGevrey_zero_of_lt_neg_pi [CompleteSpace E]
    (h : IsGevreyAsymp s a f α β ρ) (hα : α < -π) (hβ : π < β) (hρ : 0 < ρ)
    (hper : ∀ ζ ∈ logSector α β ρ, ζ + 2 * π * I ∈ logSector α β ρ → f (ζ + 2 * π * I) = f ζ) :
    IsGevrey 0 a := by
  have hd := differentiableOn_comp_log h.differentiableOn hα hβ hper
  obtain ⟨C, A, hCA⟩ := h.exists_bound hα hβ (half_pos hρ) (half_lt_self hρ)
  have hsub : Metric.ball (0 : ℂ) (ρ / 2) \ {0} ⊆ Metric.ball 0 ρ \ {0} :=
    sdiff_subset_sdiff_left (Metric.ball_subset_ball (half_le_self hρ.le))
  -- The function of `x` is bounded, so it extends holomorphically to `x = 0`.
  have hG := differentiableOn_update_limUnder_of_bddAbove
    (Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ)) (hd.mono hsub) ⟨C, by
      rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
      have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
      simpa using hCA 0 (log x) (by
        rw [log_re]
        exact Real.log_le_log hx0' (mem_ball_zero_iff.1 hx).le)
        ⟨by rw [log_im]; exact (neg_pi_lt_arg x).le, by rw [log_im]; exact arg_le_pi x⟩⟩
  set G := Function.update (fun x ↦ f (log x)) 0 (limUnder (𝓝[≠] 0) fun x ↦ f (log x))
  obtain ⟨p, hp⟩ := hG.analyticAt (Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.1 (hasFPowerSeriesAt_iff.1 hp)
  simp only [zero_add] at hrp
  have hb : IsGevrey 0 p.coeff := by
    obtain ⟨K, hK⟩ := (hrp (r / 2 : ℝ) (by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr)).summable.tendsto_atTop_zero.norm.bddAbove_range
    refine isGevrey_zero_iff.2 ⟨K, (r / 2)⁻¹, fun n ↦ ?_⟩
    have h := hK ⟨n, rfl⟩
    simp only [norm_smul, norm_pow, Complex.norm_of_nonneg (half_pos hr).le] at h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  obtain ⟨σ, hσ, hsum⟩ := hb.isGevreyAsymp_tsum
  have hρ' : 0 < min ρ (min r σ) := lt_min hρ (lt_min hr hσ)
  have h1 := h.mono_logSector hα.le hβ.le hρ' (min_le_left _ _)
  have h2 := (hsum (-π) π).mono_logSector le_rfl le_rfl hρ'
    ((min_le_right _ _).trans (min_le_right _ _))
  refine (h1.congr fun ζ hζ ↦ ?_).eq_coeff h2 (by linarith [Real.pi_pos]) hρ' ▸ hb
  obtain ⟨h3, h4, h5⟩ := mem_logSector.1 hζ
  have hζr : cexp ζ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_exp]
    exact ((Real.lt_log_iff_exp_lt hρ').1 h3).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := (hrp _ hζr).tsum_eq
  have hG0 : G (cexp ζ) = f ζ := by
    rw [← log_exp h4 h5.le]
    simp [G, log_exp h4 h5.le]
  simp only [exp_natCast_mul]
  exact (h6.trans hG0).symm

/-- **A single-valued Gevrey asymptotic function has a convergent series.** Let `f` be Gevrey
asymptotic to `∑ aₙ xⁿ`, of some order, on a sector of opening larger than `2π`. If `f` takes the
same value at `ζ` and `ζ + 2πi` whenever both lie in the sector, then `∑ aₙ xⁿ` has a positive
radius of convergence. -/
theorem IsGevreyAsymp.isGevrey_zero_of_add_two_pi_mul_I (h : IsGevreyAsymp s a f α β ρ)
    (hαβ : 2 * π < β - α) (hρ : 0 < ρ)
    (hper : ∀ ζ ∈ logSector α β ρ, ζ + 2 * π * I ∈ logSector α β ρ → f (ζ + 2 * π * I) = f ζ) :
    IsGevrey 0 a := by
  -- Rotate the bisector of the sector to `arg x = 0`.
  set c := (α + β) / 2 with hc
  have hmem {ζ : ℂ} (hζ : ζ ∈ logSector (α - c) (β - c) ρ) : ζ + c * I ∈ logSector α β ρ := by
    obtain ⟨h1, h2, h3⟩ := mem_logSector.1 hζ
    have him : (ζ + c * I).im = ζ.im + c := by simp
    exact mem_logSector.2 ⟨by simpa using h1, by rw [him]; linarith, by rw [him]; linarith⟩
  have hg := isGevrey_zero_of_lt_neg_pi (h.comp_add_ofReal_mul_I c).toCompletion (by linarith)
    (by linarith) hρ fun ζ hζ hζ' ↦ by
      have h1 := hmem hζ'
      rw [add_right_comm] at h1 ⊢
      rw [hper _ (hmem hζ) h1]
  refine hg.of_norm_le fun n ↦ le_of_eq ?_
  rw [UniformSpace.Completion.norm_coe, norm_smul, norm_exp]
  simp

end TauCeti
