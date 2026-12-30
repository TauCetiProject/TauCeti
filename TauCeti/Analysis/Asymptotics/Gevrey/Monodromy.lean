/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import Mathlib.Analysis.Complex.RemovableSingularity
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

/-- The theorem `TauCeti.IsGevreyAsymp.isGevrey_zero_of_add_two_pi_mul_I` for a sector
 containing `-π ≤ arg x ≤ π`. -/
private theorem isGevrey_zero_of_lt_neg_pi
    (h : IsGevreyAsymp s a f α β ρ) (hα : α < -π) (hβ : π < β) (hρ : 0 < ρ)
    (hper : ∀ ζ ∈ logSector α β ρ, ζ + 2 * π * I ∈ logSector α β ρ → f (ζ + 2 * π * I) = f ζ) :
    IsGevrey 0 a := by
  let g (ζ : ℂ) := (f ζ : UniformSpace.Completion E)
  have hg := h.toCompletion
  refine IsGevrey.of_norm_le (a := fun n ↦ (a n : UniformSpace.Completion E)) ?_
    (fun n ↦ le_of_eq (UniformSpace.Completion.norm_coe _).symm)
  have hd := hg.differentiableOn.comp_log_of_logSector hα.le hβ fun ζ hζ hζ' ↦ by
    rw [hper ζ hζ hζ']
  obtain ⟨C, A, hCA⟩ := hg.exists_bound hα hβ (half_pos hρ) (half_lt_self hρ)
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
  set G := Function.update (fun x ↦ g (log x)) 0 (limUnder (𝓝[≠] 0) fun x ↦ g (log x))
  obtain ⟨p, hp⟩ := hG.analyticAt (Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.1 (hasFPowerSeriesAt_iff.1 hp)
  simp only [zero_add] at hrp
  have hb : IsGevrey 0 p.coeff := by
    obtain ⟨K, B, _, _, hbound⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
    exact isGevrey_zero_iff.2 ⟨K, B, fun n ↦ by
      simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef] using hbound n⟩
  obtain ⟨σ, hσ, hsum⟩ := hb.isGevreyAsymp_tsum
  have hρ' : 0 < min ρ (min r σ) := lt_min hρ (lt_min hr hσ)
  have h1 := hg.mono_logSector hα.le hβ.le hρ' (min_le_left _ _)
  have h2 := (hsum (-π) π).mono_logSector le_rfl le_rfl hρ'
    ((min_le_right _ _).trans (min_le_right _ _))
  refine (h1.congr fun ζ hζ ↦ ?_).eq_coeff h2 (by linarith [Real.pi_pos]) hρ' ▸ hb
  obtain ⟨h3, h4, h5⟩ := mem_logSector.1 hζ
  have hζr : cexp ζ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_exp]
    exact ((Real.lt_log_iff_exp_lt hρ').1 h3).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := (hrp _ hζr).tsum_eq
  have hG0 : G (cexp ζ) = g ζ := by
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
  have hg := isGevrey_zero_of_lt_neg_pi (h.comp_add_ofReal_mul_I c) (by linarith)
    (by linarith) hρ fun ζ hζ hζ' ↦ by
      have h1 := hmem hζ'
      rw [add_right_comm] at h1 ⊢
      rw [hper _ (hmem hζ) h1]
  refine hg.of_norm_le fun n ↦ le_of_eq ?_
  rw [norm_smul, norm_exp]
  simp

end TauCeti
