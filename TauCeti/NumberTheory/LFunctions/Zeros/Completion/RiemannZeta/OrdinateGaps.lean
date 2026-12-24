/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import Mathlib.Analysis.Complex.HalfPlane
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.CriticalLine
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window

/-!
# Littlewood's theorem on gaps between ordinates of zeta zeros

Every open interval of fixed positive length sufficiently far up the positive axis
contains the ordinate of a nontrivial zero of the Riemann zeta function. This supplies
distinct ordinates for uniqueness arguments, independently of the multiplicities.

Titchmarsh maps a zero-free rectangle to a disc and applies Borel–Carathéodory and the
three-circles theorem to a logarithm. Here `TauCeti.montel` replaces the three-circles
argument. Suppose gaps of radius `δ > 0` occur at heights `T` tending to infinity.
We translate `ζ′/ζ` by `iT` and divide by `log (T + 2)`, avoiding a choice of logarithm
branch. For `T ≥ δ`, `TauCeti.exists_norm_logDeriv_riemannZeta_le_of_separation` gives
a uniform bound on the intersection of `|z - 2| < 2` with `|Im z| < δ / 2`.
A subsequential limit vanishes near `2`, hence throughout this connected domain.
At `1/2`, the functional equation gives the incompatible upper bound `-1/4` on the
normalized real part at large heights.

## Main result

* `TauCeti.LFunctions.eventually_exists_zetaZeroMult_ne_zero_abs_im_sub_lt` gives the
  unconditional gap theorem.

## References

* J. E. Littlewood, *Two notes on the Riemann zeta-function*, Proc. Cambridge Philos. Soc.
  22 (1924), 234–242.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., revised by
  D. R. Heath-Brown, Oxford, 1986, Theorem 9.11, p. 223, proof p. 224.
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti.LFunctions

/-- If `T ≥ δ` and no nontrivial zero has ordinate in `(T - δ, T + δ)`, each point `z + iT`
with `|Im z| ≤ δ / 2` is at distance at least `δ / 2` from the pole and every zero of zeta. -/
private theorem le_norm_sub_of_ordinate_gap {δ T : ℝ} {z : ℂ} (hT : δ ≤ T)
    (hgap : ¬∃ ρ : ℂ, zetaZeroMult ρ ≠ 0 ∧ |ρ.im - T| < δ) (him : |z.im| ≤ δ / 2)
    (ρ : ℂ) (hρ : ρ = 1 ∨ riemannZeta ρ = 0) : δ / 2 ≤ ‖z + T * I - ρ‖ := by
  have hdist : δ ≤ |ρ.im - T| := by
    by_cases hr : ρ.im = 0
    · simpa [hr] using hT.trans (le_abs_self T)
    have h₁ : ρ ≠ 1 := fun h ↦ hr (by rw [h, one_im])
    have hm : zetaZeroMult ρ ≠ 0 := by
      refine zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mpr
        ⟨hρ.resolve_left h₁, ?_, h₁⟩
      rintro ⟨n, rfl⟩
      exact hr (by simp)
    exact not_lt.mp fun h ↦ hgap ⟨ρ, hm, h⟩
  refine le_trans ?_ (abs_im_le_norm _)
  rw [sub_im, add_im, mul_I_im, ofReal_re, abs_sub_comm]
  have htri := abs_sub_le ρ.im (z.im + T) T
  rw [add_sub_cancel_right] at htri
  linarith

/-- If there is no nontrivial zero with ordinate in `(T - δ, T + δ)` and `T ≥ δ > 0`,
then `ζ′/ζ(z + iT)` is regular and bounded by `C(δ) log (T + 2)` for `|z - 2| ≤ 2`
and `|Im z| ≤ δ / 2`. -/
private theorem exists_norm_logDeriv_riemannZeta_le_of_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T : ℝ, δ ≤ T → (¬∃ ρ : ℂ, zetaZeroMult ρ ≠ 0 ∧ |ρ.im - T| < δ) →
      ∀ z ∈ closedBall (2 : ℂ) 2, |z.im| ≤ δ / 2 →
        riemannZeta (z + T * I) ≠ 0 ∧
        DifferentiableAt ℂ (logDeriv riemannZeta) (z + T * I) ∧
        ‖logDeriv riemannZeta (z + T * I) / (Real.log (T + 2) : ℂ)‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := exists_norm_logDeriv_riemannZeta_le_of_separation 2
  refine ⟨C * (1 + (δ / 2)⁻¹), fun T hT hgap z hz him ↦ ?_⟩
  have hsep := le_norm_sub_of_ordinate_gap hT hgap him
  have hp := hsep 1 (.inl rfl)
  have hζ : riemannZeta (z + T * I) ≠ 0 := fun h ↦
    (half_pos hδ).not_ge (by simpa using hsep _ (.inr h))
  have h₁ := norm_sub_pos_iff.mp ((half_pos hδ).trans_le hp)
  refine ⟨hζ, ((analyticOn_riemannZeta _ h₁).logDeriv hζ).differentiableAt, ?_⟩
  have hL : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  rw [norm_div, Complex.norm_of_nonneg hL.le, div_le_iff₀ hL]
  simpa only [abs_of_pos (hδ.trans_le hT)] using
    hC (half_pos hδ) T (z + T * I) (by simpa [dist_eq_norm] using mem_closedBall.mp hz) hp
      (fun ρ hρ ↦ hsep ρ (.inr (mem_riemannZetaZerosClosedBall.mp hρ).2))

/-- **Littlewood's theorem.** For every positive `δ`, all sufficiently large real heights
are within `δ` of the ordinate of a nontrivial zeta zero. -/
theorem eventually_exists_zetaZeroMult_ne_zero_abs_im_sub_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ ρ : ℂ, zetaZeroMult ρ ≠ 0 ∧ |ρ.im - T| < δ := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨T, hT, hgap⟩ := exists_seq_forall_of_frequently (h.and_eventually (eventually_ge_atTop δ))
  let Ω := ball (2 : ℂ) 2 ∩ {z : ℂ | |z.im| < δ / 2}
  have hΩ : IsOpen Ω := isOpen_ball.inter (isOpen_setOf_abs_im_lt (δ / 2))
  have hconn : IsPreconnected Ω :=
    ((convex_ball (2 : ℂ) 2).inter (convex_setOf_abs_im_lt (δ / 2))).isPreconnected
  have h₂ : (2 : ℂ) ∈ Ω := by simp [Ω, hδ]
  have hh : (1 / 2 : ℂ) ∈ Ω := by
    refine ⟨?_, by simpa using half_pos hδ⟩
    rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq]
    norm_num
  let L (n : ℕ) := Real.log (T n + 2)
  have hL (n) : 0 < L n := Real.log_pos (by linarith [(hgap n).2])
  let F (n : ℕ) (z : ℂ) := logDeriv riemannZeta (z + T n * I) / (L n : ℂ)
  obtain ⟨C, hC⟩ := exists_norm_logDeriv_riemannZeta_le_of_gap hδ
  have hb (n) (z) (hz : z ∈ Ω) :=
    hC (T n) (hgap n).2 (hgap n).1 z (ball_subset_closedBall hz.1) (le_of_lt hz.2)
  have hd (n) : DifferentiableOn ℂ (F n) Ω := by
    intro z hz
    have ha := (hb n z hz).2.1.comp z (differentiableAt_id.add_const (T n * I))
    exact (ha.div_const _).differentiableWithinAt
  have hbd : IsLocallyBoundedOn F Ω :=
    isLocallyBoundedOn_of_forall_norm_le (C := C) fun n z hz ↦ (hb n z hz).2.2
  obtain ⟨φ, g, hφ, hg, hlim⟩ := montel hΩ hd hbd
  -- On the right of the line of absolute convergence only the denominator grows.
  have hzero : g =ᶠ[𝓝 2] fun _ ↦ 0 := by
    filter_upwards [hΩ.mem_nhds h₂, (Complex.isOpen_re_gt 1).mem_nhds
      (by norm_num : 1 < (2 : ℂ).re)] with z hz hre
    have ht : Tendsto (fun n ↦ L (φ n)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 (hT.comp hφ.tendsto_atTop))
    refine tendsto_nhds_unique (hlim.tendsto_at hz) (squeeze_zero_norm (fun n ↦ ?_)
      (ht.const_div_atTop (-(logDeriv riemannZeta z.re).re)))
    dsimp only [F]
    rw [norm_div, Complex.norm_of_nonneg (hL _).le]
    exact div_le_div_of_nonneg_right (norm_logDeriv_riemannZeta_le_of_le_re hre (by simp)) (hL _).le
  have hg₀ := (hg.analyticOnNhd hΩ).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hconn h₂ hzero hh
  -- At 1/2 the real part would have to approach zero while staying at most -1/4.
  have hsmall := ((continuous_re.tendsto _).comp (hlim.tendsto_at hh)).eventually
    (lt_mem_nhds (by rw [hg₀, zero_re]; norm_num : -(1 / 4) < (g (1 / 2)).re))
  obtain ⟨n, hn, hcrit⟩ := (hsmall.and ((hT.comp hφ.tendsto_atTop).eventually
    (eventually_re_logDeriv_riemannZeta_one_half_add_mul_I_le (c := 1 / 4) (by norm_num)))).exists
  have hl := hcrit (hb (φ n) _ hh).1
  simp only [Function.comp_apply, F, div_ofReal_re, lt_div_iff₀ (hL _), L] at hn hl
  linarith

end TauCeti.LFunctions
