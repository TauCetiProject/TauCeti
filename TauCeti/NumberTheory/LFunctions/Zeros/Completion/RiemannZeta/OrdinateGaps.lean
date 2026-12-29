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

Every open interval of fixed positive length sufficiently far up the positive axis contains the
ordinate of a nontrivial zero of the Riemann zeta function. This is
`TauCeti.LFunctions.eventually_exists_zetaZeroMult_ne_zero_abs_im_sub_lt`.

Titchmarsh applies Borel–Carathéodory and the three-circles theorem to a logarithm. Here, if gaps
of radius `δ > 0` occur at heights `T` tending to infinity, we translate `ζ′/ζ` by `iT` and divide
by `log (T + 2)`. By `Real.exists_norm_logDeriv_riemannZeta_le_of_separation` these functions are
uniformly bounded for `|z - 2| < 2`, `|Im z| < δ / 2`, and `TauCeti.montel` gives a subsequential
limit. It vanishes near `2`, hence at `1/2`, where the functional equation bounds the normalized
real part by `-1/4` at large heights.

About any centre, some closed disc contains more distinct nontrivial zeros than a prescribed affine
function of its radius (`Complex.exists_lt_ncard_closedBall_inter_support_zetaZeroMult`). To count
them, we apply the gap theorem to disjoint open intervals of ordinates, whose common length can be
taken small enough to beat any prescribed slope.

## References

* J. E. Littlewood, *Two notes on the Riemann zeta-function*, Proc. Cambridge Philos. Soc.
  22 (1924), 234–242.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., revised by
  D. R. Heath-Brown, Oxford, 1986, Theorem 9.11, p. 223, proof p. 224.
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti.LFunctions

/-- If there is no nontrivial zero with ordinate in `(T - δ, T + δ)` and `T ≥ δ > 0`,
then `ζ′/ζ(z + iT)` is regular and bounded by `C(δ) log (T + 2)` for `|z - 2| ≤ 2`
and `|Im z| ≤ δ / 2`. -/
private theorem exists_norm_logDeriv_riemannZeta_le_of_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T : ℝ, δ ≤ T → (¬∃ ρ : ℂ, zetaZeroMult ρ ≠ 0 ∧ |ρ.im - T| < δ) →
      ∀ z ∈ closedBall (2 : ℂ) 2, |z.im| ≤ δ / 2 →
        riemannZeta (z + T * I) ≠ 0 ∧
        DifferentiableAt ℂ (logDeriv riemannZeta) (z + T * I) ∧
        ‖logDeriv riemannZeta (z + T * I) / (Real.log (T + 2) : ℂ)‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := Real.exists_norm_logDeriv_riemannZeta_le_of_separation 2
  refine ⟨C * (1 + (δ / 2)⁻¹), fun T hT hgap z hz him ↦ ?_⟩
  have hsep {ρ : ℂ} (hρ : δ ≤ |ρ.im - T|) : δ / 2 ≤ ‖z + T * I - ρ‖ := by
    have htri := abs_sub_le ρ.im (z.im + T) T
    refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, add_im, mul_I_im, ofReal_re, abs_sub_comm]
    linarith [add_sub_cancel_right z.im T ▸ htri]
  have hreal {ρ : ℂ} (hρ : ρ.im = 0) : δ ≤ |ρ.im - T| := by
    simpa [hρ] using hT.trans (le_abs_self T)
  have hp := hsep (hreal one_im)
  obtain ⟨hζ, hbound⟩ := hC (half_pos hδ) T (z + T * I)
    (by simpa [dist_eq_norm] using mem_closedBall.mp hz) hp fun ρ hρ ↦ hsep <| not_lt.mp fun h ↦
      hgap ⟨ρ, zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mpr
        ⟨(mem_riemannZetaZerosClosedBall.mp hρ).2, fun ⟨n, hn⟩ ↦ h.not_ge (hreal (by simp [hn])),
          fun h₁ ↦ h.not_ge (hreal (by simp [h₁]))⟩, h⟩
  have h₁ := norm_sub_pos_iff.mp ((half_pos hδ).trans_le hp)
  refine ⟨hζ, ((analyticOn_riemannZeta _ h₁).logDeriv hζ).differentiableAt, ?_⟩
  have hL : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  rw [norm_div, Complex.norm_of_nonneg hL.le, div_le_iff₀ hL]
  simpa only [abs_of_pos (hδ.trans_le hT)] using hbound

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
  have hh : (1 / 2 : ℂ) ∈ Ω := ⟨by norm_num [dist_eq_norm], by simpa using half_pos hδ⟩
  let L (n : ℕ) := Real.log (T n + 2)
  have hL (n) : 0 < L n := Real.log_pos (by linarith [(hgap n).2])
  let F (n : ℕ) (z : ℂ) := logDeriv riemannZeta (z + T n * I) / (L n : ℂ)
  obtain ⟨C, hC⟩ := exists_norm_logDeriv_riemannZeta_le_of_gap hδ
  have hb (n) (z) (hz : z ∈ Ω) :=
    hC (T n) (hgap n).2 (hgap n).1 z (ball_subset_closedBall hz.1) (le_of_lt hz.2)
  have hd (n) : DifferentiableOn ℂ (F n) Ω := fun z hz ↦ (((hb n z hz).2.1.comp z
    (differentiableAt_id.add_const (T n * I))).div_const _).differentiableWithinAt
  obtain ⟨φ, g, hφ, hg, hlim⟩ := montel hΩ hd
    (isLocallyBoundedOn_of_forall_norm_le (C := C) fun n z hz ↦ (hb n z hz).2.2)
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

/-- For any centre and affine bound in the radius, some positive-radius closed disc contains
more distinct nontrivial zeros of the Riemann zeta function than the bound. -/
theorem _root_.Complex.exists_lt_ncard_closedBall_inter_support_zetaZeroMult (c : ℂ) (B K : ℝ) :
    ∃ R : ℝ, 0 < R ∧ B + K * R < ((closedBall c R ∩ Function.support zetaZeroMult).ncard : ℝ) := by
  let δ := 1 / (2 * (|K| + 1))
  have hδ : 0 < δ := by positivity
  have hslope : 0 < 1 - K * (2 * δ) := by
    unfold δ
    field_simp
    linarith [le_abs_self K]
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and
    (eventually_exists_zetaZeroMult_ne_zero_abs_im_sub_lt hδ))
  have hT₀ := (hT T le_rfl).1
  -- Consecutive open intervals have a common endpoint but do not overlap.
  choose ρ hm hρ using fun n : ℕ ↦
    (hT (T + 2 * δ * n) (le_add_of_nonneg_right (by positivity))).2
  have hmono : StrictMono fun n ↦ (ρ n).im := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hn := (abs_lt.mp (hρ (n + 1))).1
    push_cast at hn
    linarith only [hn, (abs_lt.mp (hρ n)).2]
  let D := 1 + T + δ + ‖c‖
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + K * D) / (1 - K * (2 * δ)))
  let R := D + 2 * δ * N
  refine ⟨R, by unfold R D; positivity, ?_⟩
  have hcard : N ≤ (closedBall c R ∩ Function.support zetaZeroMult).ncard := by
    refine le_ncard_of_inj_on_range ρ
      (fun n hn ↦ ⟨mem_closedBall.mpr ?_, Function.mem_support.mpr (hm n)⟩)
      (fun _ _ _ _ he ↦ hmono.injective (congrArg im he))
      isBounded_closedBall.finite_inter_support_zetaZeroMult
    obtain ⟨hre, hre'⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero (hm n)
    have hstep : 2 * δ * n ≤ 2 * δ * N := by gcongr
    refine (dist_le_norm_add_norm _ _).trans ?_
    have hi := (abs_sub_abs_le_abs_sub _ _).trans (hρ n).le
    rw [abs_of_nonneg (by positivity : 0 ≤ T + 2 * δ * n)] at hi
    have hz := norm_le_abs_re_add_abs_im (ρ n)
    rw [abs_of_pos hre] at hz
    unfold R D
    linarith only [hz, hre', hi, hstep]
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr hcard)
  unfold R
  linarith only [(div_lt_iff₀ hslope).mp hN]

end TauCeti.LFunctions
