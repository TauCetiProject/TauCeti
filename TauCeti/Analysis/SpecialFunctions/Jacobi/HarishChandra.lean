/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The Harish-Chandra series of the Jacobi equation

For complex `α`, `β`, `λ` put `ρ = α + β + 1`. The Harish-Chandra series is

`Φ_λ(t) = (2 cosh t)^{iλ - ρ} F((ρ - iλ)/2, (α - β + 1 - iλ)/2; 1 - iλ; cosh⁻² t)`

(DLMF 15.9.14), with `F = Γ(c) 𝐅` the Gauss function in terms of the regularized series
`Complex.regularizedGaussHGFun`. For `t ≠ 0` the argument `cosh⁻² t` lies in `(0, 1)`, inside the
unit disc. Mathlib's `Γ` is `0` at its poles, so `Φ_λ ≡ 0` is a junk value when
`iλ ∈ {1, 2, …}`. At `t = 0` the argument is `1`, on the circle of convergence, where the value
is that of Mathlib's series and is not used below.

The substitution `z = cosh⁻² t` turns the Jacobi operator applied to `(2 cosh t)^{iλ - ρ} w(z)`
into `4z` times Gauss's hypergeometric operator, so `Φ_λ` is an eigenfunction of the Jacobi
operator. As `t → ∞`, `cosh⁻² t → 0` and `e^t / (2 cosh t) → 1`, which gives the leading
behaviour `Φ_λ(t) ~ e^{(iλ - ρ) t}`.

## Main definitions

* `Complex.harishChandraSeries α β λ t`: the Harish-Chandra series `Φ_λ(t)`.

## Main results

* `Complex.harishChandraSeries_eq_zero_of_I_mul_eq`: the junk value `Φ_λ ≡ 0` for
  `iλ ∈ {1, 2, …}`.
* `Complex.jacobiOperator_harishChandraSeries`: the Jacobi equation `L Φ_λ = -(λ² + ρ²) Φ_λ` at
  every `t ≠ 0`, for all complex `α`, `β`, `λ`.
* `Complex.tendsto_harishChandraSeries`: `Φ_λ(t) e^{(ρ - iλ) t} → 1` as `t → ∞`, for
  `iλ ∉ {1, 2, …}`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 15.9.14 and 15.10.1.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of
  Mathematical Sciences 59, Springer, 1995, Part II, Ch. 5, §2.4, (15), p. 233.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1, (8.4)–(8.5), p. 172.

The definition and both theorems are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), files `SFVK/RankOne/HarishChandra.lean`
(`harishChandraSeries`, `jacobiOperator_harishChandraSeries`) and
`SFVK/RankOne/JacobiAsymptotics.lean` (`tendsto_harishChandraSeries`), rewritten for the
regularized Gauss function `Complex.regularizedGaussHGFun` on the unit disc.
-/

public section

open scoped Topology

namespace Complex

/-- The Harish-Chandra series
`Φ_λ(t) = (2 cosh t)^{iλ - ρ} F((ρ - iλ)/2, (α - β + 1 - iλ)/2; 1 - iλ; cosh⁻² t)`, `ρ = α + β + 1`
(DLMF 15.9.14), with `F = Γ(c) 𝐅`. It is the junk value `0` when `iλ ∈ {1, 2, …}`; at `t = 0`
the Gauss series is evaluated on its circle of convergence. -/
noncomputable def harishChandraSeries (α β lam : ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) *
    (Gamma (1 - I * lam) * regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
      ((α - β + 1 - I * lam) / 2) (1 - I * lam) ((Real.cosh t : ℂ) ^ 2)⁻¹)

/-- The Harish-Chandra series as a power of `2 cosh t` times `Γ(c) 𝐅(a, b; c; cosh⁻² t)`. -/
theorem harishChandraSeries_def (α β lam : ℂ) (t : ℝ) :
    harishChandraSeries α β lam t =
      ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) *
        (Gamma (1 - I * lam) * regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
          ((α - β + 1 - I * lam) / 2) (1 - I * lam) ((Real.cosh t : ℂ) ^ 2)⁻¹) :=
  (rfl)

/-- The junk value of the Harish-Chandra series: `Φ_λ ≡ 0` when `iλ = k + 1` for a natural
number `k`, since `Γ(1 - iλ) = Γ(-k) = 0`. -/
theorem harishChandraSeries_eq_zero_of_I_mul_eq (α β lam : ℂ) {k : ℕ} (hk : I * lam = k + 1)
    (t : ℝ) : harishChandraSeries α β lam t = 0 := by
  rw [harishChandraSeries_def, hk, show (1 : ℂ) - (k + 1) = -k by ring, Gamma_neg_nat_eq_zero,
    zero_mul, mul_zero]

/-- For `s ≠ 0`, the argument `cosh⁻² s` of the Gauss function in `Φ_λ` lies in the open unit
disc. -/
private theorem norm_inv_ofReal_cosh_sq_lt_one {s : ℝ} (hs : s ≠ 0) :
    ‖((Real.cosh s : ℂ) ^ 2)⁻¹‖ < 1 := by
  rw [← ofReal_pow, ← ofReal_inv, norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos s) 2))]
  refine inv_lt_one_of_one_lt₀ ?_
  rw [Real.cosh_sq]
  linarith [sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hs)]

/-- The derivative of `s ↦ cosh⁻² s`, the variable of the Gauss function in `Φ_λ`. -/
private theorem hasDerivAt_inv_ofReal_cosh_sq (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.cosh s : ℂ) ^ 2)⁻¹)
      (-2 * ((Real.cosh s : ℂ) ^ 2)⁻¹ * Real.tanh s) s := by
  have h := ((Real.hasDerivAt_inv_cosh s).pow 2).ofReal_comp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · push_cast
    ring
  · simp only [Pi.pow_apply]
    push_cast
    rw [inv_pow]

/-- The derivative of the power `(2 cosh s)^σ` in `Φ_λ`: its logarithmic derivative is
`σ tanh s`. -/
private theorem hasDerivAt_two_mul_cosh_cpow (σ : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ)
      (((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (σ * Real.tanh s)) s := by
  have hc : Complex.cosh s ≠ 0 := by
    rw [← ofReal_cosh]
    exact ofReal_ne_zero.mpr (Real.cosh_pos s).ne'
  have hslit : (2 : ℂ) * Complex.cosh s ∈ slitPlane := by
    rw [← ofReal_cosh, ← ofReal_ofNat, ← ofReal_mul]
    exact ofReal_mem_slitPlane.mpr (mul_pos two_pos (Real.cosh_pos s))
  have h := (((Complex.hasDerivAt_cosh s).const_mul (2 : ℂ)).cpow_const (c := σ) hslit).comp_ofReal
  push_cast
  refine h.congr_deriv ?_
  rw [sub_eq_add_neg σ, cpow_add _ _ (mul_ne_zero two_ne_zero hc), cpow_neg_one,
    tanh_eq_sinh_div_cosh]
  field_simp

/-- The first derivative of `s ↦ (2 cosh s)^σ K w(cosh⁻² s)` at `s ≠ 0`, for `w` analytic on the
unit disc, by the chain rule through `cosh⁻² s`. -/
private theorem hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq (σ K : ℂ) {w : ℂ → ℂ}
    (hw : AnalyticOnNhd ℂ w (Metric.ball 0 1)) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (K * w ((Real.cosh s : ℂ) ^ 2)⁻¹))
      (K * (((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (σ * Real.tanh s * w ((Real.cosh s : ℂ) ^ 2)⁻¹ -
        2 * ((Real.cosh s : ℂ) ^ 2)⁻¹ * Real.tanh s * deriv w ((Real.cosh s : ℂ) ^ 2)⁻¹))) s :=
  ((hasDerivAt_two_mul_cosh_cpow σ s).mul
    (((hw _ (mem_ball_zero_iff.2 (norm_inv_ofReal_cosh_sq_lt_one hs))).differentiableAt
      |>.hasDerivAt.comp s (hasDerivAt_inv_ofReal_cosh_sq s)).const_mul K)).congr_deriv
    (by simp only [Function.comp_apply]; ring)

/-- The second derivative of `s ↦ (2 cosh s)^σ K w(cosh⁻² s)` at `t ≠ 0`, for `w` analytic on the
unit disc, in terms of `q = cosh⁻² t`, `T = tanh t` and `w`, `w'`, `w''` at `q`. -/
private theorem deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq (σ K : ℂ) {w : ℂ → ℂ}
    (hw : AnalyticOnNhd ℂ w (Metric.ball 0 1)) {t : ℝ} (ht : t ≠ 0) :
    let q : ℂ := ((Real.cosh t : ℂ) ^ 2)⁻¹
    let T : ℂ := Real.tanh t
    deriv (deriv fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (K * w ((Real.cosh s : ℂ) ^ 2)⁻¹))
      t = K * (((2 * Real.cosh t : ℝ) : ℂ) ^ σ * (σ * T * (σ * T * w q - 2 * q * T * deriv w q) +
        σ * q * w q - 2 * σ * q * T ^ 2 * deriv w q + 4 * q * T ^ 2 * deriv w q -
        2 * q ^ 2 * deriv w q + 4 * q ^ 2 * T ^ 2 * deriv^[2] w q)) := by
  intro q T
  set p : ℝ → ℂ := fun s => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ
  set Q : ℝ → ℂ := fun s => ((Real.cosh s : ℂ) ^ 2)⁻¹
  set R : ℝ → ℂ := fun s => (Real.tanh s : ℂ)
  have hq (s : ℝ) : HasDerivAt Q (-2 * Q s * R s) s := hasDerivAt_inv_ofReal_cosh_sq s
  have hT : HasDerivAt R (Q t) t :=
    (Real.hasDerivAt_tanh t).ofReal_comp.congr_deriv (by simp only [Q]; push_cast; rw [one_div])
  have hqt : q ∈ Metric.ball 0 1 := mem_ball_zero_iff.2 (norm_inv_ofReal_cosh_sq_lt_one ht)
  have hwq : HasDerivAt (fun s => w (Q s)) (deriv w q * (-2 * q * T)) t :=
    (hw _ hqt).differentiableAt.hasDerivAt.comp t (hq t)
  have hw'q : HasDerivAt (fun s => deriv w (Q s)) (deriv^[2] w q * (-2 * q * T)) t := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hw.deriv _ hqt).differentiableAt.hasDerivAt.comp t (hq t)
  -- Near `t` the first derivative is `K p V` with `V = σ T w(Q) - 2 Q T w'(Q)`.
  have hd1 : deriv (fun s : ℝ => p s * (K * w (Q s))) =ᶠ[𝓝 t]
      fun s => K * (p s * (σ * R s * w (Q s) - 2 * Q s * R s * deriv w (Q s))) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s hs =>
      (hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq σ K hw hs).deriv
  rw [hd1.deriv_eq]
  exact (((hasDerivAt_two_mul_cosh_cpow σ t).mul ((((hT.const_mul σ).mul hwq).sub
    ((((hq t).const_mul 2).mul hT).mul hw'q)))).const_mul K).deriv.trans
    (by simp only [Pi.mul_apply, Pi.sub_apply, Q, R, q, T]; ring)

/-- **`Φ_λ` solves the Jacobi equation**: `L Φ_λ = -(λ² + ρ²) Φ_λ` with `ρ = α + β + 1`, at every
`t ≠ 0` and for all complex `α`, `β`, `λ`. At the junk values `iλ ∈ {1, 2, …}` both sides are
`0`. -/
theorem jacobiOperator_harishChandraSeries (α β lam : ℂ) {t : ℝ} (ht : t ≠ 0) :
    jacobiOperator α β (harishChandraSeries α β lam) t =
      -(lam ^ 2 + (α + β + 1) ^ 2) * harishChandraSeries α β lam t := by
  -- `Φ_λ(s) = p(s) Γ(c) F(q(s))` with `p(s) = (2 cosh s)^σ`, `q(s) = cosh⁻² s`.
  set F := regularizedGaussHGFun ((α + β + 1 - I * lam) / 2) ((α - β + 1 - I * lam) / 2)
    (1 - I * lam)
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 1) := analyticOnNhd_regularizedGaussHGFun _ _ _
  have hΦ : harishChandraSeries α β lam = fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^
      (I * lam - (α + β + 1)) * (Gamma (1 - I * lam) * F ((Real.cosh s : ℂ) ^ 2)⁻¹) :=
    funext (harishChandraSeries_def α β lam)
  -- Gauss's equation at `q = cosh⁻² t`, `tanh² = 1 - cosh⁻²` and `coth · tanh = 1`.
  have hode := regularizedGaussHGFun_ode ((α + β + 1 - I * lam) / 2) ((α - β + 1 - I * lam) / 2)
    (1 - I * lam) (norm_inv_ofReal_cosh_sq_lt_one ht)
  have hT2 : (Real.tanh t : ℂ) ^ 2 = 1 - ((Real.cosh t : ℂ) ^ 2)⁻¹ := by
    norm_cast
    rw [← one_div, ← Real.one_sub_tanh_sq]
    ring
  have hC : (Real.coth t : ℂ) * Real.tanh t = 1 := by
    rw [← ofReal_mul, Real.coth_eq_cosh_div_sinh, Real.tanh_eq_sinh_div_cosh,
      div_mul_div_cancel₀ (Real.sinh_ne_zero.mpr ht), div_self (Real.cosh_pos t).ne', ofReal_one]
  rw [jacobiOperator_def, hΦ, deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq _ _ hF ht,
    (hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq _ _ hF ht).deriv]
  set p := ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1))
  set q := ((Real.cosh t : ℂ) ^ 2)⁻¹
  set T := (Real.tanh t : ℂ)
  linear_combination (4 * Gamma (1 - I * lam) * p * q) * hode +
    Gamma (1 - I * lam) * p * (F q * I ^ 2 * lam ^ 2 - 2 * F q * I * α * lam - F q * I * lam +
      F q * α ^ 2 + F q * α - F q * β ^ 2 - F q * β - 4 * deriv F q * I * q * lam +
      4 * deriv F q * q * α + 6 * deriv F q * q + 4 * deriv^[2] F q * q ^ 2) * hT2 +
    Gamma (1 - I * lam) * p * (2 * α + 1) *
      (F q * I * lam - F q * α - F q * β - F q - 2 * deriv F q * q) * hC +
    F q * Gamma (1 - I * lam) * lam ^ 2 * p * I_sq

/-- **Leading behaviour of `Φ_λ`**: `Φ_λ(t) e^{(ρ - iλ) t} → 1` as `t → ∞`, with `ρ = α + β + 1`,
for `iλ ∉ {1, 2, …}`. -/
theorem tendsto_harishChandraSeries (α β lam : ℂ) (hlam : ∀ k : ℕ, I * lam ≠ k + 1) :
    Filter.Tendsto
      (fun t : ℝ => harishChandraSeries α β lam t * exp ((α + β + 1 - I * lam) * t))
      Filter.atTop (𝓝 1) := by
  set w := α + β + 1 - I * lam
  have hc : Gamma (1 - I * lam) ≠ 0 :=
    Gamma_ne_zero fun k hk => hlam k (by linear_combination -hk)
  -- `cosh⁻² t → 0`, so the Gauss factor tends to `Γ(c) 𝐅(a, b; c; 0) = 1`.
  have hq : Filter.Tendsto (fun t : ℝ => ((Real.cosh t : ℂ) ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop).ofReal).pow 2
    simpa only [Function.comp_apply, ofReal_inv, inv_pow, ofReal_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h
  have hF := ((analyticAt_regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
    ((α - β + 1 - I * lam) / 2) (1 - I * lam) (by simp)).continuousAt.tendsto.comp hq).const_mul
    (Gamma (1 - I * lam))
  -- `e^t / (2 cosh t) = (1 + tanh t)/2 → 1`.
  have hr : Filter.Tendsto (fun t : ℝ => ((Real.exp t / (2 * Real.cosh t) : ℝ) : ℂ) ^ w)
      Filter.atTop (𝓝 1) := by
    have h : Filter.Tendsto (fun t : ℝ => Real.exp t / (2 * Real.cosh t)) Filter.atTop (𝓝 1) := by
      have h := (Real.tendsto_tanh_atTop.const_add 1).div_const 2
      norm_num only at h
      refine h.congr fun t => ?_
      rw [Real.one_add_tanh, div_div, mul_comm]
    simpa only [ofReal_one, one_cpow, Function.comp_def] using
      ((continuousAt_cpow_const (b := w) (by simp)).tendsto.comp h.ofReal)
  have h := hr.mul hF
  rw [Function.comp_def, regularizedGaussHGFun_zero, mul_inv_cancel₀ hc, mul_one] at h
  refine h.congr fun t => ?_
  -- `(2 cosh t)^{iλ - ρ} e^{w t} = (e^t / (2 cosh t))^w`.
  have hpos : 0 < 2 * Real.cosh t := mul_pos two_pos (Real.cosh_pos t)
  have hexp : ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) * exp (w * t) =
      ((Real.exp t / (2 * Real.cosh t) : ℝ) : ℂ) ^ w := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos (Real.exp_pos t) hpos).ne'),
      ← ofReal_log hpos.le, ← ofReal_log (div_pos (Real.exp_pos t) hpos).le,
      Real.log_div (Real.exp_pos t).ne' hpos.ne', Real.log_exp, ← exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp, harishChandraSeries_def]
  ring

end Complex
