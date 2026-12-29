/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.LatticeSums
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Complex.Taylor.Log
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Normalized.Basic

/-!
# Power series of the logarithms of the theta functions

For `Im τ > 0` and `z` in a disc about `0` that contains no other zero of the theta function than
`z = 0` for `θ₁`,

* `θ₁(πz|τ) = πz θ₁′(0|τ) exp(−∑_{j≥1} δ_{2j}(τ) z^{2j} / (2j))` (DLMF 20.6.2),
* `θ₂(πz|τ) = θ₂(0|τ) exp(−∑_{j≥1} α_{2j}(τ) z^{2j} / (2j))` (DLMF 20.6.3),
* `θ₃(πz|τ) = θ₃(0|τ) exp(−∑_{j≥1} β_{2j}(τ) z^{2j} / (2j))` (DLMF 20.6.4),
* `θ₄(πz|τ) = θ₄(0|τ) exp(−∑_{j≥1} γ_{2j}(τ) z^{2j} / (2j))` (DLMF 20.6.5),

with the lattice sums `δ`, `α`, `β`, `γ` of
`TauCeti.Analysis.SpecialFunctions.JacobiTheta.LatticeSums`. The convergence of the series is part
of the statements.

The discs are `|z| < |m + nτ|` for all `(m, n) ≠ (0, 0)` for `θ₁`, `|z| < |m − ½ + nτ|` for `θ₂`,
`|z| < |m − ½ + (n − ½)τ|` for `θ₃` and `|z| < |m + (n − ½)τ|` for `θ₄`, for all `m, n ∈ ℤ`. DLMF
20.6.1 gives the first disc for all four functions. It is the right one for `θ₁` only: at `τ = i`
it has radius `1`, while `θ₂(πz|i)` vanishes at `z = ½`.

## Main results

* `TauCeti.exists_hasSum_thetaDelta_and_jacobiThetaOne_eq`,
  `TauCeti.exists_hasSum_thetaAlpha_and_jacobiThetaTwo_eq`,
  `TauCeti.exists_hasSum_thetaBeta_and_jacobiThetaThree_eq`,
  `TauCeti.exists_hasSum_thetaGamma_and_jacobiThetaFour_eq`: the four expansions.
* `TauCeti.iteratedLatticeSum_eq_zero_of_odd`: the lattice sums of odd order vanish if the shift
  is half a lattice point.

## Implementation notes

`θ₁(πy|τ)` is a constant times `exp(−η₁y²/2) σ(y)`, where `σ` is the Weierstrass function of the
lattice `ℤτ + ℤ` and `η₁` is the quasi-period of `1`, and the other three functions are translates
of `θ₁` by half-periods, up to an exponential factor. So the second logarithmic derivative of each
function is `−℘(w + x) − η₁` with `x = 0`, `½`, `½ + τ/2`, `τ/2`. The Taylor coefficients of `℘` at
`x` are the lattice sums of order at least `3`, and `℘(x) + η₁` is the one of order `2`, summed
over the rows. The series converge in the whole disc because a holomorphic function without zeros
on a disc has a holomorphic logarithm there.

## References

* *NIST Digital Library of Mathematical Functions*, [§20.6](https://dlmf.nist.gov/20.6),
  equations 20.6.1–20.6.5.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Theta/PowerSeries.lean`; the proofs are different.
-/

public section

open Complex Filter Topology UpperHalfPlane
open scoped Real Nat PeriodPair ModularForm

namespace TauCeti

/-! ### Lattice sums of odd order -/

/-- The lattice sum of odd order `k` vanishes if the shift `c` is half a lattice point,
`2c = a + bτ` with `a, b ∈ ℤ`. -/
theorem iteratedLatticeSum_eq_zero_of_odd {k : ℕ} (hk : Odd k) {c τ : ℂ} {a b : ℤ}
    (hc : 2 * c = a + b * τ) : iteratedLatticeSum k c τ = 0 := by
  rw [← CharZero.eq_neg_self_iff]
  conv_lhs => rw [iteratedLatticeSum_def, ← (Equiv.subLeft (-b)).tsum_eq]
  rw [iteratedLatticeSum_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [← tsum_neg, ← (Equiv.subLeft (-a)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.subLeft_apply, Equiv.subLeft_apply, ← inv_neg, ← hk.neg_pow]
  congr 2
  push_cast
  linear_combination hc

/-! ### The Weierstrass function and the lattice sums -/

/-- `℘(x) + η₁` is the lattice sum of order `2` with shift `-x`. Here `η₁` is the quasi-period
of `1`. -/
private theorem weierstrassP_add_quasiPeriod (t : ℍ) (x : ℂ) :
    ℘[t.periodPair] x + t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ =
      iteratedLatticeSum 2 (-x) t := by
  have h := (t.hasSum_weierstrassP_periodPair_rows x).add t.hasSum_quasiPeriod_ω₂_periodPair
  rw [iteratedLatticeSum_def, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [sub_add_cancel, UpperHalfPlane.rowSum_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [one_div, Equiv.neg_apply]
  push_cast
  ring_nf

/-- For `k ≥ 3` Mathlib's shifted lattice sum at `x` is the lattice sum with shift `-x`. -/
private theorem sumInvPow_periodPair (t : ℍ) (x : ℂ) {k : ℕ} (hk : 3 ≤ k) :
    t.periodPair.sumInvPow x k = iteratedLatticeSum k (-x) t := by
  have ht : (t : ℂ).im ≠ 0 := t.im_ne_zero
  have hL : t.periodPair.lattice = (PeriodPair.ofReal 1 (t : ℂ) one_ne_zero ht).lattice := by
    ext y
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice, exists_comm]
    simp_rw [periodPair_ω₁, periodPair_ω₂, PeriodPair.ofReal_ω₁, PeriodPair.ofReal_ω₂, ofReal_one,
      add_comm]
  rw [iteratedLatticeSum_eq_sumInvPow hk ht, neg_neg, PeriodPair.sumInvPow,
    PeriodPair.sumInvPow, hL]

/-- The derivatives at `0` of `w ↦ -℘(w + x) - η₁`, without the term of `℘` with a pole at `x`. -/
private theorem iteratedDeriv_neg_weierstrassPExcept (t : ℍ) {x : ℂ}
    (hx : ℘[t.periodPair - x] x = ℘[t.periodPair] x) (n : ℕ) :
    iteratedDeriv n (fun w ↦ -℘[t.periodPair - x] (w + x) -
        t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩) 0 =
      -((n + 1)! : ℕ) * iteratedLatticeSum (n + 2) (-x) t := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero, zero_add, zero_add, hx, ← weierstrassP_add_quasiPeriod]
    simp
    ring
  | succ n =>
    have hs := t.periodPair.hasFPowerSeriesAt_weierstrassPExcept x
    have hc := congrArg (fun p ↦ p.coeff (n + 1))
      (hs.eq_formalMultilinearSeries hs.analyticAt.hasFPowerSeriesAt)
    simp only [FormalMultilinearSeries.coeff_ofScalars, Nat.succ_ne_zero, ite_false,
      sumInvPow_periodPair t x (show 3 ≤ n + 1 + 2 by omega)] at hc
    have hd : deriv (fun w ↦ -℘[t.periodPair - x] (w + x) -
        t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩) =
          fun w ↦ -deriv ℘[t.periodPair - x] (w + x) := by
      funext w
      rw [deriv_sub_const, deriv.fun_neg, deriv_comp_add_const]
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_neg, iteratedDeriv_comp_add_const]
    beta_reduce
    rw [zero_add, ← iteratedDeriv_succ', Nat.factorial_succ (n + 1)]
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at hc
    rw [← hc]
    push_cast
    ring

/-! ### The common argument -/

/-- An entire even function `F` with `(F'/F)'(w) = -℘(w + x) - η₁` near `0`, where `x` is half a
lattice point, is `F(0)` times the exponential of minus the series of the lattice sums with shift
`-x`, at every `z` such that `F` has no zero in the closed disc of radius `‖z‖`. -/
private theorem exists_hasSum_and_eq_mul_exp_neg {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heven : F.Even) (t : ℍ) {c x z : ℂ} (hcx : -x = c)
    (hx : ℘[t.periodPair - x] x = ℘[t.periodPair] x)
    (hodd : ∀ k, Odd k → iteratedLatticeSum k c t = 0) (hne : ∀ w, ‖w‖ ≤ ‖z‖ → F w ≠ 0)
    (hder : deriv (logDeriv F) =ᶠ[𝓝 0] fun w ↦ -℘[t.periodPair - x] (w + x) -
      t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        iteratedLatticeSum (2 * (j + 1)) c t * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      F z = F 0 * cexp (-S) := by
  -- `F` has no zero in a slightly larger disc
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) ‖z‖).exists_thickening_subset_open
    (isOpen_ne_fun hF.continuous continuous_const)
    (fun w hw ↦ hne w (by simpa using hw))
  rw [thickening_closedBall hδ (norm_nonneg z)] at hsub
  obtain ⟨S, hS, hFz⟩ := exists_hasSum_iteratedDeriv_logDeriv_and_eq_mul_exp
    hF.differentiableOn hsub (show z ∈ Metric.ball 0 (δ + ‖z‖) by simpa using hδ)
  refine ⟨-S, ?_, by rw [neg_neg, hFz]⟩
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun i j h ↦ by simpa using h
  have hterm (n : ℕ) : iteratedDeriv (n + 1) (logDeriv F) 0 =
      -((n + 1)! : ℕ) * iteratedLatticeSum (n + 2) c t := by
    rw [iteratedDeriv_succ', hder.iteratedDeriv_eq, iteratedDeriv_neg_weierstrassPExcept t hx, hcx]
  have h := ((hinj.hasSum_iff fun n hn ↦ ?_).2 hS).neg
  · refine h.congr_fun fun j ↦ ?_
    simp only [Function.comp_apply]
    rw [hterm, Nat.factorial_succ (2 * j + 1), sub_zero, show 2 * j + 2 = 2 * (j + 1) by ring]
    have h1 : ((2 * j + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : (j + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero j
    push_cast
    field_simp
  · cases n with
    | zero => simp [logDeriv_apply, heven.deriv_zero]
    | succ n =>
      have : Odd (n + 2) := by
        rcases Nat.even_or_odd n with ⟨j, hj⟩ | ho
        · exact absurd ⟨j, by simp only; omega⟩ hn
        · exact ho.add_even even_two
      rw [hterm, hodd _ this, mul_zero, zero_div, zero_mul]

/-- `θ₁(πy|τ)` is a nonzero constant times `exp(-η₁ y² / 2) σ(y)`. -/
private theorem exists_jacobiThetaOne_eq_mul_weierstrassSigma (t : ℍ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ y : ℂ, jacobiThetaOne (π * y) t =
      C * (cexp (-(t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ * y ^ 2 / 2)) *
        t.periodPair.weierstrassSigma y) := by
  have hη : η t ≠ 0 := ModularForm.eta_ne_zero t.im_pos
  refine ⟨2 * π * η t ^ 3, by positivity, fun y ↦ ?_⟩
  have h := normalizedJacobiTheta_eq_weierstrassSigma t y
  rw [normalizedJacobiTheta_def, div_eq_iff hη] at h
  refine mul_left_cancel₀ I_ne_zero (h.trans ?_)
  ring

/-- The second logarithmic derivative of `exp(bw - η₁ (w + x)² / 2) σ(w + x)`. -/
private theorem hasDerivAt_logDeriv_mul_weierstrassSigma (t : ℍ) {C b x w : ℂ} (hC : C ≠ 0)
    {F : ℂ → ℂ} (hF : ∀ w, F w = C * (cexp (b * w -
      t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ * (w + x) ^ 2 / 2) *
        t.periodPair.weierstrassSigma (w + x))) (hw : w + x ∉ t.periodPair.lattice) :
    HasDerivAt (logDeriv F) (-℘[t.periodPair] (w + x) -
      t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩) w := by
  set e := t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩
  have hq (y : ℂ) : HasDerivAt (fun w ↦ b * w - e * (w + x) ^ 2 / 2) (b - e * (y + x)) y := by
    have := ((hasDerivAt_id y).const_mul b).sub
      (((((hasDerivAt_id y).add_const x).pow 2).const_mul e).div_const 2)
    refine this.congr_deriv ?_
    simp
    ring
  have hlog : logDeriv F =ᶠ[𝓝 w]
      fun y ↦ b - e * (y + x) + t.periodPair.weierstrassZeta (y + x) := by
    have ho : IsOpen {y : ℂ | y + x ∉ t.periodPair.lattice} :=
      t.periodPair.isClosed_lattice.isOpen_compl.preimage (continuous_add_const x)
    filter_upwards [ho.mem_nhds hw] with y hy
    have hσ : DifferentiableAt ℂ (fun y ↦ t.periodPair.weierstrassSigma (y + x)) y :=
      (t.periodPair.differentiable_weierstrassSigma.comp (by fun_prop)).differentiableAt
    rw [show F = _ from funext hF, logDeriv_const_mul _ _ hC,
      logDeriv_cexp_mul (g := fun y ↦ t.periodPair.weierstrassSigma (y + x))
        (t.periodPair.weierstrassSigma_ne_zero hy) hσ (hq y).differentiableAt,
      (hq y).deriv, ← t.periodPair.logDeriv_weierstrassSigma hy, logDeriv_apply, logDeriv_apply,
      deriv_comp_add_const]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hlog)
  have hζ := (t.periodPair.hasDerivAt_weierstrassZeta hw).comp_add_const w x
  refine ((((hasDerivAt_id w).add_const x).const_mul e).const_sub b |>.add hζ).congr_deriv ?_
  ring

/-- The common argument for `θ₂`, `θ₃` and `θ₄`. -/
private theorem exists_hasSum_and_eq_mul_exp_neg_of_eq_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heven : F.Even) (t : ℍ) {b c z M : ℂ} (hM : M ≠ 0) (x : ℂ)
    (hFx : ∀ w, F w = M * cexp (b * w) * jacobiThetaOne (π * (w + x)) t) (hcx : -x = c)
    (hodd : ∀ k, Odd k → iteratedLatticeSum k c t = 0) (hne : ∀ w, ‖w‖ ≤ ‖z‖ → F w ≠ 0) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        iteratedLatticeSum (2 * (j + 1)) c t * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      F z = F 0 * cexp (-S) := by
  obtain ⟨C, hC, hθ⟩ := exists_jacobiThetaOne_eq_mul_weierstrassSigma t
  have hF' (w : ℂ) : F w = M * C * (cexp (b * w -
      t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ * (w + x) ^ 2 / 2) *
        t.periodPair.weierstrassSigma (w + x)) := by
    rw [hFx, hθ, sub_eq_add_neg, exp_add]
    ring
  have hxL : x ∉ t.periodPair.lattice := fun h ↦ hne 0 (by simp) <| by
    rw [hF', zero_add, t.periodPair.weierstrassSigma_eq_zero_iff.2 h, mul_zero, mul_zero]
  have hP := t.periodPair.weierstrassPExcept_of_notMem x hxL
  refine exists_hasSum_and_eq_mul_exp_neg hF heven t hcx (by rw [hP]) hodd hne ?_
  have ho : IsOpen {y : ℂ | y + x ∉ t.periodPair.lattice} :=
    t.periodPair.isClosed_lattice.isOpen_compl.preimage (continuous_add_const x)
  filter_upwards [ho.mem_nhds (show 0 + x ∉ t.periodPair.lattice by rwa [zero_add])] with w hw
  rw [hP, (hasDerivAt_logDeriv_mul_weierstrassSigma t (mul_ne_zero hM hC) hF' hw).deriv]

/-- `℘` is the sum of its term `1 / w²` and of `℘[L - 0]`. -/
private theorem weierstrassPExcept_zero_add (t : ℍ) (w : ℂ) :
    ℘[t.periodPair - (0 : ℂ)] w + 1 / w ^ 2 = ℘[t.periodPair] w := by
  simpa using t.periodPair.weierstrassPExcept_add 0 w

/-- The second logarithmic derivative of the entire function `θ₁(πw|τ) / w` near `0`. -/
private theorem deriv_logDeriv_dslope_jacobiThetaOne (t : ℍ) :
    deriv (logDeriv (dslope (fun w ↦ jacobiThetaOne (π * w) t) 0)) =ᶠ[𝓝 0]
      fun w ↦ -℘[t.periodPair - (0 : ℂ)] (w + 0) -
        t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ := by
  set f : ℂ → ℂ := fun w ↦ jacobiThetaOne (π * w) t with hf
  have hfd : Differentiable ℂ f := (differentiable_jacobiThetaOne t.im_pos).comp (by fun_prop)
  have hFd : Differentiable ℂ (dslope f 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    exact hfd.differentiableOn
  have hd0 : dslope f 0 0 ≠ 0 := by
    rw [dslope_same, hf, deriv_comp_mul_left (π : ℂ) (jacobiThetaOne · t), mul_zero, smul_eq_mul]
    exact mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
      (deriv_jacobiThetaOne_zero_ne_zero t.im_pos)
  have hP := (t.periodPair.hasFPowerSeriesAt_weierstrassPExcept 0).continuousAt
  -- both sides are continuous at `0`, and off the lattice they agree
  refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ?_ ?_).1 ?_
  · exact ((hFd.analyticAt 0).deriv.div (hFd.analyticAt 0) hd0).deriv.continuousAt
  · simp only [add_zero]
    exact hP.neg.sub continuousAt_const
  obtain ⟨C, hC, hθ⟩ := exists_jacobiThetaOne_eq_mul_weierstrassSigma t
  filter_upwards [nhdsWithin_le_nhds (t.periodPair.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with w hwL hw0
  have hw : w ∉ t.periodPair.lattice := fun h ↦ hwL ⟨h, hw0⟩
  have hlog : logDeriv (dslope f 0) =ᶠ[𝓝 w] fun y ↦ logDeriv f y - y⁻¹ := by
    filter_upwards [t.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hw,
      isOpen_ne.mem_nhds hw0] with y hyL (hy0 : y ≠ 0)
    have he : dslope f 0 =ᶠ[𝓝 y] fun u ↦ f u / u := by
      filter_upwards [isOpen_ne.mem_nhds hy0] with u (hu : u ≠ 0)
      rw [dslope_of_ne _ hu, slope_def_field, show f 0 = 0 by simp [hf], sub_zero, sub_zero]
    have hfy : f y ≠ 0 := by
      simp only [hf, hθ]
      exact mul_ne_zero hC (mul_ne_zero (exp_ne_zero _) (t.periodPair.weierstrassSigma_ne_zero hyL))
    rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply (fun u ↦ f u / u),
      ← one_div, ← logDeriv_id' y]
    exact logDeriv_div y hfy hy0 (hfd y) differentiableAt_id
  have h := hasDerivAt_logDeriv_mul_weierstrassSigma t (b := 0) (x := 0) (w := w) hC
    (F := f) (fun w ↦ by simp [hf, hθ]) (by rwa [add_zero])
  rw [hlog.deriv_eq, (h.fun_sub (hasDerivAt_inv hw0)).deriv, add_zero,
    ← weierstrassPExcept_zero_add]
  ring

/-! ### The four expansions -/

/-- **DLMF 20.6.2**: `θ₁(πz|τ) = πz θ₁′(0|τ) exp(−∑_{j≥1} δ_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m + nτ|` for all integers `(m, n) ≠ (0, 0)`. The series converges. -/
theorem exists_hasSum_thetaDelta_and_jacobiThetaOne_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 → ‖z‖ < ‖(m + n * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaDelta (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaOne (π * z) τ = π * z * deriv (jacobiThetaOne · τ) 0 * cexp (-S) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  let t : ℍ := ⟨τ, hτ⟩
  set f : ℂ → ℂ := fun w ↦ jacobiThetaOne (π * w) τ with hf
  have hfd : Differentiable ℂ f := (differentiable_jacobiThetaOne hτ).comp (by fun_prop)
  have hf0 : f 0 = 0 := by simp [hf]
  -- the entire function `F(w) = θ₁(πw) / w`
  set F := dslope f 0 with hFdef
  have hFne {w : ℂ} (hw : w ≠ 0) : F w = f w / w := by
    rw [hFdef, dslope_of_ne _ hw, slope_def_field, hf0, sub_zero, sub_zero]
  have hF0 : F 0 = π * deriv (jacobiThetaOne · τ) 0 := by
    rw [hFdef, dslope_same, hf, deriv_comp_mul_left (π : ℂ) (jacobiThetaOne · τ), mul_zero,
      smul_eq_mul]
  have hFd : Differentiable ℂ F := by
    rw [← differentiableOn_univ, hFdef, differentiableOn_dslope univ_mem]
    exact hfd.differentiableOn
  have heven : F.Even := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [neg_zero]
    · rw [hFne hw, hFne (neg_ne_zero.2 hw), hf]
      simp only [mul_neg, jacobiThetaOne_neg, neg_div_neg_eq]
  have hd0 : F 0 ≠ 0 := hF0 ▸ mul_ne_zero hπ (deriv_jacobiThetaOne_zero_ne_zero hτ)
  have hne : ∀ w, ‖w‖ ≤ ‖z‖ → F w ≠ 0 := fun w hw h0 ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hd0 h0
    · rw [hFne hw0, div_eq_zero_iff, or_iff_left hw0] at h0
      obtain ⟨m, n, h⟩ := (jacobiThetaOne_eq_zero_iff hτ).1 h0
      have hwmn : w = m + n * τ := mul_left_cancel₀ hπ (h.trans (mul_comm _ _))
      have hmn : m ≠ 0 ∨ n ≠ 0 := by
        by_contra! hc
        exact hw0 (by rw [hwmn, hc.1, hc.2]; simp)
      exact (hw.trans_lt (hz m n hmn)).ne (congrArg _ hwmn)
  obtain ⟨S, hS, hSz⟩ := exists_hasSum_and_eq_mul_exp_neg hFd heven t (c := 0) (x := 0) (z := z)
    neg_zero (by simp [← weierstrassPExcept_zero_add t 0])
    (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := 0) (b := 0) (by simp))
    hne (deriv_logDeriv_dslope_jacobiThetaOne t)
  refine ⟨S, by simpa only [thetaDelta_def] using hS, ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rw [hFne hz0, div_eq_iff hz0, hF0] at hSz
    exact hSz.trans (by ring)

/-- **DLMF 20.6.3**: `θ₂(πz|τ) = θ₂(0|τ) exp(−∑_{j≥1} α_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m − ½ + nτ|` for all integers `m`, `n`. The series converges. -/
theorem exists_hasSum_thetaAlpha_and_jacobiThetaTwo_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m - 1 / 2 + n * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaAlpha (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaTwo (π * z) τ = jacobiThetaTwo 0 τ * cexp (-S) := by
  have h := exists_hasSum_and_eq_mul_exp_neg_of_eq_mul (F := fun w ↦ jacobiThetaTwo (π * w) τ)
    (z := z) (c := -1 / 2) (b := 0) ((differentiable_jacobiThetaTwo hτ).comp (by fun_prop))
    (fun w ↦ by simp only [mul_neg, jacobiThetaTwo_neg]) ⟨τ, hτ⟩ one_ne_zero (1 / 2)
    (fun w ↦ by simp [mul_add, ← jacobiThetaOne_add_pi_div_two, div_eq_mul_inv]) (by ring)
    (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := -1) (b := 0) (by push_cast; ring))
    (fun w hw h0 ↦ ?_)
  · simpa only [mul_zero, thetaAlpha_def] using h
  · obtain ⟨m, n, h⟩ := (jacobiThetaTwo_eq_zero_iff hτ).1 h0
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine (hw.trans_lt (hz (m + 1) n)).ne (congrArg _ (mul_left_cancel₀ hπ (h.trans ?_)))
    push_cast
    ring

/-- **DLMF 20.6.4**: `θ₃(πz|τ) = θ₃(0|τ) exp(−∑_{j≥1} β_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m − ½ + (n − ½)τ|` for all integers `m`, `n`. The series converges. -/
theorem exists_hasSum_thetaBeta_and_jacobiThetaThree_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m - 1 / 2 + (n - 1 / 2) * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaBeta (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaThree (π * z) τ = jacobiThetaThree 0 τ * cexp (-S) := by
  have h := exists_hasSum_and_eq_mul_exp_neg_of_eq_mul (F := fun w ↦ jacobiThetaThree (π * w) τ)
    (z := z) (c := -1 / 2 - τ / 2) (b := π * I)
    ((differentiable_jacobiThetaThree hτ).comp (by fun_prop))
    (fun w ↦ by simp only [mul_neg, jacobiThetaThree_neg]) ⟨τ, hτ⟩
    (thetaMultiplier_ne_zero 0 τ) (1 / 2 + τ / 2) (fun w ↦ ?_) (by ring)
    (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := -1) (b := -1)
      (by push_cast; ring)) (fun w hw h0 ↦ ?_)
  · simpa only [mul_zero, thetaBeta_def] using h
  · have hm : thetaMultiplier 0 τ * cexp (π * I * w) = thetaMultiplier (π * w) τ := by
      rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
      ring_nf
    change _ = _ * jacobiThetaOne _ τ
    rw [hm, show (π * (w + (1 / 2 + τ / 2)) : ℂ) = π * w + π / 2 + π * τ / 2 by ring,
      jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two,
      mul_inv_cancel_left₀ (thetaMultiplier_ne_zero _ _)]
  · obtain ⟨m, n, h⟩ := (jacobiThetaThree_eq_zero_iff hτ).1 h0
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine (hw.trans_lt (hz (m + 1) (n + 1))).ne
      (congrArg _ (mul_left_cancel₀ hπ (h.trans ?_)))
    push_cast
    ring

/-- **DLMF 20.6.5**: `θ₄(πz|τ) = θ₄(0|τ) exp(−∑_{j≥1} γ_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m + (n − ½)τ|` for all integers `m`, `n`. The series converges. -/
theorem exists_hasSum_thetaGamma_and_jacobiThetaFour_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m + (n - 1 / 2) * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaGamma (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaFour (π * z) τ = jacobiThetaFour 0 τ * cexp (-S) := by
  have h := exists_hasSum_and_eq_mul_exp_neg_of_eq_mul (F := fun w ↦ jacobiThetaFour (π * w) τ)
    (z := z) (c := -τ / 2) (b := π * I)
    ((differentiable_jacobiThetaFour hτ).comp (by fun_prop))
    (fun w ↦ by simp only [mul_neg, jacobiThetaFour_neg]) ⟨τ, hτ⟩
    (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (thetaMultiplier_ne_zero 0 τ)) (τ / 2) (fun w ↦ ?_)
    (by ring) (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := 0) (b := -1)
      (by push_cast; ring)) (fun w hw h0 ↦ ?_)
  · simpa only [mul_zero, thetaGamma_def] using h
  · have hm : thetaMultiplier 0 τ * cexp (π * I * w) = thetaMultiplier (π * w) τ := by
      rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
      ring_nf
    change _ = _ * jacobiThetaOne _ τ
    rw [mul_assoc (-I), hm, show (π * (w + τ / 2) : ℂ) = π * w + π * τ / 2 by ring,
      jacobiThetaOne_add_pi_mul_div_two]
    linear_combination jacobiThetaFour (π * w) τ * I_sq +
      I ^ 2 * jacobiThetaFour (π * w) τ * mul_inv_cancel₀ (thetaMultiplier_ne_zero (π * w) τ)
  · obtain ⟨m, n, h⟩ := (jacobiThetaFour_eq_zero_iff hτ).1 h0
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine (hw.trans_lt (hz m (n + 1))).ne (congrArg _ (mul_left_cancel₀ hπ (h.trans ?_)))
    push_cast
    ring

end TauCeti
