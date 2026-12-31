/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.LatticeSums
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Complex.Taylor.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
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

## Implementation notes

`θ₁(πy|τ)` is a constant times `exp(−η₁y²/2) σ(y)`, where `σ` is the Weierstrass function of the
lattice `ℤτ + ℤ` and `η₁` is the quasi-period of `1`, and the other three functions are translates
of `θ₁` by half-periods, up to an exponential factor. So the second logarithmic derivative of each
function away from its zeros is `−℘(w + x) − η₁` with `x = 0`, `½`, `½ + τ/2`, `τ/2`. At
`x = 0` we use the entire extension of `θ₁(πw|τ)/w`, replacing `℘(w)` by its regular part
`℘(w) − 1/w²`. The degree-`n` Taylor coefficient of the regularized `℘(w + x)` for `n ≥ 1` is
`(n + 1) * iteratedLatticeSum (n + 2) (-x) t`. Its constant term plus `η₁` is the row-ordered
lattice sum of order `2` with shift `-x`. The series converge in the whole disc because a
holomorphic function without zeros on a disc has a holomorphic logarithm there.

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

/-- The derivatives at `0` of `w ↦ -℘(w + x) - η₁`, without the term of `℘` with a pole at `x`. -/
private theorem iteratedDeriv_neg_weierstrassPExcept (t : ℍ) {x : ℂ}
    (hx : ℘[t.periodPair - x] x = ℘[t.periodPair] x) (n : ℕ) :
    iteratedDeriv n (fun w ↦ -℘[t.periodPair - x] (w + x) -
        t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩) 0 =
      -((n + 1)! : ℕ) * iteratedLatticeSum (n + 2) (-x) t := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero, zero_add, zero_add, hx,
      ← t.weierstrassP_periodPair_add_quasiPeriod_ω₂_eq_iteratedLatticeSum]
    simp
    ring
  | succ n =>
    have hd : deriv (fun w ↦ -℘[t.periodPair - x] (w + x) -
        t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩) =
          fun w ↦ -deriv ℘[t.periodPair - x] (w + x) := by
      funext w
      rw [deriv_sub_const, deriv.fun_neg, deriv_comp_add_const]
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_neg, iteratedDeriv_comp_add_const]
    beta_reduce
    rw [zero_add, ← iteratedDeriv_succ', t.periodPair.iteratedDeriv_weierstrassPExcept_self,
      ite_eq_right (Nat.succ_ne_zero n), t.sumInvPow_periodPair_eq_iteratedLatticeSum x (by omega),
      neg_mul]

/-! ### The common argument -/

/-- An entire even function `F` with `(F'/F)'(w) = -℘[L - x](w + x) - η₁` near `0`,
where the pole term at the half-period `x` is omitted, is `F(0)` times the exponential
of minus the series of the lattice sums with shift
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
  obtain ⟨S, hS, hFz⟩ :=
    hF.differentiableOn.exists_hasSum_iteratedDeriv_logDeriv_and_eq_mul_exp hsub
      (show z ∈ Metric.ball 0 (δ + ‖z‖) by simpa using hδ)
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
      have : Odd (n + 2) := Nat.odd_add_one.mpr
        (by simpa only [range_two_mul_add_one, Set.mem_ofPred_eq] using hn)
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
      fun y ↦ b - e * (y + x) + logDeriv t.periodPair.weierstrassSigma (y + x) := by
    have ho : IsOpen {y : ℂ | y + x ∉ t.periodPair.lattice} :=
      t.periodPair.isClosed_lattice.isOpen_compl.preimage (continuous_add_const x)
    filter_upwards [ho.mem_nhds hw] with y hy
    have hσ : DifferentiableAt ℂ (fun y ↦ t.periodPair.weierstrassSigma (y + x)) y :=
      (t.periodPair.differentiable_weierstrassSigma.comp (by fun_prop)).differentiableAt
    rw [show F = _ from funext hF, logDeriv_const_mul _ _ hC,
      logDeriv_cexp_mul (g := fun y ↦ t.periodPair.weierstrassSigma (y + x))
        (t.periodPair.weierstrassSigma_ne_zero hy) hσ (hq y).differentiableAt,
      (hq y).deriv, logDeriv_apply, logDeriv_apply,
      deriv_comp_add_const]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hlog)
  have hσ := (t.periodPair.hasDerivAt_logDeriv_weierstrassSigma hw).comp_add_const w x
  refine ((((hasDerivAt_id w).add_const x).const_mul e).const_sub b |>.add hσ).congr_deriv ?_
  ring

/-- The common argument for `θ₂`, `θ₃` and `θ₄`. -/
private theorem exists_hasSum_and_eq_mul_exp_neg_of_eq_mul {F : ℂ → ℂ}
    (heven : F.Even) (t : ℍ) {a b c z : ℂ} (x : ℂ)
    (hFx : ∀ w, F w = cexp a * cexp (b * w) * jacobiThetaOne (π * (w + x)) t) (hcx : -x = c)
    (hodd : ∀ k, Odd k → iteratedLatticeSum k c t = 0)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m + n * (t : ℂ) - x)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        iteratedLatticeSum (2 * (j + 1)) c t * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      F z = F 0 * cexp (-S) := by
  have hne (w : ℂ) (hw : ‖w‖ ≤ ‖z‖) : F w ≠ 0 := by
    rw [hFx]
    refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) fun h ↦ ?_
    obtain ⟨m, n, hmn⟩ := (jacobiThetaOne_eq_zero_iff t.im_pos).1 h
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have he := eq_sub_of_add_eq (mul_left_cancel₀ hπ (hmn.trans (mul_comm _ _)))
    exact (hw.trans_lt (hz m n)).ne (congrArg _ he)
  obtain ⟨C, hC, hθ⟩ := exists_jacobiThetaOne_eq_mul_weierstrassSigma t
  have hF' (w : ℂ) : F w = cexp a * C * (cexp (b * w -
      t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ * (w + x) ^ 2 / 2) *
        t.periodPair.weierstrassSigma (w + x)) := by
    rw [hFx, hθ, sub_eq_add_neg, exp_add]
    ring
  have hF : Differentiable ℂ F := by
    rw [funext hFx]
    have := differentiable_jacobiThetaOne t.im_pos
    fun_prop
  have hxL : x ∉ t.periodPair.lattice := fun h ↦ hne 0 (by simp) <| by
    rw [hF', zero_add, t.periodPair.weierstrassSigma_eq_zero_iff.2 h, mul_zero, mul_zero]
  have hP := t.periodPair.weierstrassPExcept_of_notMem x hxL
  refine exists_hasSum_and_eq_mul_exp_neg hF heven t hcx (by rw [hP]) hodd hne ?_
  have ho : IsOpen {y : ℂ | y + x ∉ t.periodPair.lattice} :=
    t.periodPair.isClosed_lattice.isOpen_compl.preimage (continuous_add_const x)
  filter_upwards [ho.mem_nhds (show 0 + x ∉ t.periodPair.lattice by rwa [zero_add])] with w hw
  rw [hP,
    (hasDerivAt_logDeriv_mul_weierstrassSigma t (mul_ne_zero (exp_ne_zero a) hC) hF' hw).deriv]

/-- The extension of `θ₁(πw|τ)/w` is entire and nonzero at the origin. -/
private theorem dslope_jacobiThetaOne_at_zero (t : ℍ) :
    let f := fun w ↦ jacobiThetaOne (π * w) t
    Differentiable ℂ f ∧ Differentiable ℂ (dslope f 0) ∧
      dslope f 0 0 = π * deriv (jacobiThetaOne · t) 0 ∧ dslope f 0 0 ≠ 0 := by
  intro f
  have hfd : Differentiable ℂ f := (differentiable_jacobiThetaOne t.im_pos).comp (by fun_prop)
  have h0 : dslope f 0 0 = π * deriv (jacobiThetaOne · t) 0 := by
    rw [dslope_same, deriv_comp_mul_left (π : ℂ) (jacobiThetaOne · t), mul_zero, smul_eq_mul]
  refine ⟨hfd, ?_, h0, h0 ▸ mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    (deriv_jacobiThetaOne_zero_ne_zero t.im_pos)⟩
  rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
  exact hfd.differentiableOn

/-- The second logarithmic derivative of the entire function `θ₁(πw|τ) / w` near `0`. -/
private theorem deriv_logDeriv_dslope_jacobiThetaOne (t : ℍ) :
    deriv (logDeriv (dslope (fun w ↦ jacobiThetaOne (π * w) t) 0)) =ᶠ[𝓝 0]
      fun w ↦ -℘[t.periodPair - (0 : ℂ)] (w + 0) -
        t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ := by
  set f : ℂ → ℂ := fun w ↦ jacobiThetaOne (π * w) t with hf
  obtain ⟨hfd, hFd, _, hd0⟩ := dslope_jacobiThetaOne_at_zero t
  have hP := (t.periodPair.analyticAt_weierstrassPExcept 0).continuousAt
  -- both sides are continuous at `0`, and off the lattice they agree
  refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ?_ ?_).1 ?_
  · exact ((hFd.analyticAt 0).deriv.div (hFd.analyticAt 0) hd0).deriv.continuousAt
  · simp only [add_zero]
    exact hP.neg.sub continuousAt_const
  obtain ⟨C, hC, hθ⟩ := exists_jacobiThetaOne_eq_mul_weierstrassSigma t
  filter_upwards [t.periodPair.eventually_notMem_lattice 0, self_mem_nhdsWithin] with w hw hw0
  have hlog : logDeriv (dslope f 0) =ᶠ[𝓝 w] fun y ↦ logDeriv f y - y⁻¹ := by
    filter_upwards [t.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hw,
      isOpen_ne.mem_nhds hw0] with y hyL (hy0 : y ≠ 0)
    have he : dslope f 0 =ᶠ[𝓝 y] fun u ↦ f u / u := by
      refine (dslope_eventuallyEq_slope_of_ne f hy0).trans ?_
      exact Eventually.of_forall fun u ↦ by
        simp only [slope_def_field, show f 0 = 0 by simp [hf], sub_zero]
    have hfy : f y ≠ 0 := by
      simp only [hf, hθ]
      exact mul_ne_zero hC (mul_ne_zero (exp_ne_zero _) (t.periodPair.weierstrassSigma_ne_zero hyL))
    rw [(logDeriv_congr_nhds he).eq_of_nhds, ← one_div, ← logDeriv_id' y]
    exact logDeriv_fun_div y hfy hy0 (hfd y) differentiableAt_id
  have h := hasDerivAt_logDeriv_mul_weierstrassSigma t (b := 0) (x := 0) (w := w) hC
    (F := f) (fun w ↦ by simp [hf, hθ]) (by rwa [add_zero])
  rw [hlog.deriv_eq, (h.fun_sub (hasDerivAt_inv hw0)).deriv, add_zero,
    ← t.periodPair.weierstrassPExcept_add 0 w]
  simp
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
  obtain ⟨_, hFd, hF0, hd0⟩ := dslope_jacobiThetaOne_at_zero t
  have hf0 : f 0 = 0 := by simp [hf]
  -- the entire function `F(w) = θ₁(πw) / w`
  set F := dslope f 0 with hFdef
  have hFne {w : ℂ} (hw : w ≠ 0) : F w = f w / w := by
    rw [hFdef, dslope_of_ne _ hw, slope_def_field, hf0, sub_zero, sub_zero]
  have hfodd : f.Odd := fun w ↦ by simp only [hf, mul_neg, jacobiThetaOne_neg]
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
  obtain ⟨S, hS, hSz⟩ := exists_hasSum_and_eq_mul_exp_neg (F := F) hFd hfodd.even_dslope_zero
    t (c := 0) (x := 0) (z := z)
    neg_zero (by simp)
    (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := 0) (b := 0) (by simp))
    hne (deriv_logDeriv_dslope_jacobiThetaOne t)
  refine ⟨S, by simpa only [thetaDelta_def] using hS, ?_⟩
  have hzF : z * F z = f z := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf0 z
  exact hzF.symm.trans (by rw [hSz, hF0]; ring)

/-- **DLMF 20.6.3**: `θ₂(πz|τ) = θ₂(0|τ) exp(−∑_{j≥1} α_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m − ½ + nτ|` for all integers `m`, `n`. The series converges. -/
theorem exists_hasSum_thetaAlpha_and_jacobiThetaTwo_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m - 1 / 2 + n * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaAlpha (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaTwo (π * z) τ = jacobiThetaTwo 0 τ * cexp (-S) := by
  have h := exists_hasSum_and_eq_mul_exp_neg_of_eq_mul (F := fun w ↦ jacobiThetaTwo (π * w) τ)
    (z := z) (c := -1 / 2) (b := 0)
    (fun w ↦ by simp only [mul_neg, jacobiThetaTwo_neg]) ⟨τ, hτ⟩ (a := 0) (1 / 2)
    (fun w ↦ by simp [mul_add, ← jacobiThetaOne_add_pi_div_two, div_eq_mul_inv]) (by ring)
    (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := -1) (b := 0) (by push_cast; ring))
    (fun m n ↦ by simpa only [UpperHalfPlane.coe_mk, show (m + n * τ - (1 / 2) : ℂ) =
      m - 1 / 2 + n * τ by ring] using hz m n)
  simpa only [mul_zero, thetaAlpha_def] using h

private theorem exp_mul_exp_eq_thetaMultiplier (τ w : ℂ) :
    cexp (π * I * τ / 4) * cexp (π * I * w) = thetaMultiplier (π * w) τ := by
  rw [thetaMultiplier_def, ← exp_add]
  ring_nf

/-- **DLMF 20.6.4**: `θ₃(πz|τ) = θ₃(0|τ) exp(−∑_{j≥1} β_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m − ½ + (n − ½)τ|` for all integers `m`, `n`. The series converges. -/
theorem exists_hasSum_thetaBeta_and_jacobiThetaThree_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m - 1 / 2 + (n - 1 / 2) * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaBeta (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaThree (π * z) τ = jacobiThetaThree 0 τ * cexp (-S) := by
  have h := exists_hasSum_and_eq_mul_exp_neg_of_eq_mul (F := fun w ↦ jacobiThetaThree (π * w) τ)
    (z := z) (c := -1 / 2 - τ / 2) (b := π * I)
    (fun w ↦ by simp only [mul_neg, jacobiThetaThree_neg]) ⟨τ, hτ⟩
    (a := π * I * τ / 4) (1 / 2 + τ / 2) (fun w ↦ ?_) (by ring)
    (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := -1) (b := -1)
      (by push_cast; ring)) (fun m n ↦ by
        simpa only [UpperHalfPlane.coe_mk, show (m + n * τ - (1 / 2 + τ / 2) : ℂ) =
          m - 1 / 2 + (n - 1 / 2) * τ by ring] using hz m n)
  · simpa only [mul_zero, thetaBeta_def] using h
  · rw [UpperHalfPlane.coe_mk, exp_mul_exp_eq_thetaMultiplier,
      show (π * (w + (1 / 2 + τ / 2)) : ℂ) = π * w + π / 2 + π * τ / 2 by ring,
      jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two,
      mul_inv_cancel_left₀ (thetaMultiplier_ne_zero _ _)]

/-- **DLMF 20.6.5**: `θ₄(πz|τ) = θ₄(0|τ) exp(−∑_{j≥1} γ_{2j}(τ) z^{2j} / (2j))`
for `Im τ > 0` and `|z| < |m + (n − ½)τ|` for all integers `m`, `n`. The series converges. -/
theorem exists_hasSum_thetaGamma_and_jacobiThetaFour_eq {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ m n : ℤ, ‖z‖ < ‖(m + (n - 1 / 2) * τ : ℂ)‖) :
    ∃ S : ℂ, HasSum (fun j : ℕ ↦
        thetaGamma (2 * (j + 1)) τ * z ^ (2 * (j + 1)) / (2 * (j + 1))) S ∧
      jacobiThetaFour (π * z) τ = jacobiThetaFour 0 τ * cexp (-S) := by
  have h := exists_hasSum_and_eq_mul_exp_neg_of_eq_mul (F := fun w ↦ jacobiThetaFour (π * w) τ)
    (z := z) (c := -τ / 2) (b := π * I)
    (fun w ↦ by simp only [mul_neg, jacobiThetaFour_neg]) ⟨τ, hτ⟩
    (a := Complex.log (-I) + π * I * τ / 4) (τ / 2) (fun w ↦ ?_)
    (by ring) (fun k hk ↦ iteratedLatticeSum_eq_zero_of_odd hk (a := 0) (b := -1)
      (by push_cast; ring)) (fun m n ↦ by
        simpa only [UpperHalfPlane.coe_mk, show (m + n * τ - τ / 2 : ℂ) =
          m + (n - 1 / 2) * τ by ring] using hz m n)
  · simpa only [mul_zero, thetaGamma_def] using h
  · rw [UpperHalfPlane.coe_mk, exp_add, exp_log (neg_ne_zero.2 I_ne_zero), mul_assoc (-I),
      exp_mul_exp_eq_thetaMultiplier,
      show (π * (w + τ / 2) : ℂ) = π * w + π * τ / 2 by ring,
      jacobiThetaOne_add_pi_mul_div_two]
    linear_combination jacobiThetaFour (π * w) τ * I_sq +
      I ^ 2 * jacobiThetaFour (π * w) τ * mul_inv_cancel₀ (thetaMultiplier_ne_zero (π * w) τ)

end TauCeti
