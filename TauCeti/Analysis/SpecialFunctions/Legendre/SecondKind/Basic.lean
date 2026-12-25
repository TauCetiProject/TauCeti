/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The Legendre function of the second kind

For `t > 1` and `-1 < re ν`, the Legendre function of the second kind of degree `ν` is given by
Heine's integral
`Q_ν(t) = ∫₀^∞ (t + √(t² - 1) cosh u) ^ (-(ν + 1)) du`,
where the base is a real number `> 1` and the power is the principal complex power. In the
normalization of Gross–Zagier, the Green function of the hyperbolic Laplacian is
`g_s(z, z') = -2 Q_{s-1}(1 + |z - z'|² / (2 y y'))`, so `Q_{s - 1}` with `1 < re s` is the case
used for automorphic Green kernels.

## Main declarations

* `Complex.legendreQ ν t` — Heine's integral `Q_ν(t)`, the Legendre function of the second kind,
  with `Complex.legendreQ_def` unfolding it.
* `Complex.integrableOn_legendreQ_integrand` — the defining integral converges for `-1 < re ν`
  and `1 < t`.
* `Complex.hasDerivAt_legendreQ`, `Complex.analyticOnNhd_legendreQ` — `ν ↦ Q_ν(t)` is
  holomorphic on `-1 < re ν`, with derivative `-∫₀^∞ log(base) · base ^ (-(ν + 1)) du`.
* `Complex.legendreQ_zero` — `Q₀(t) = ½ log((t + 1) / (t - 1))`.
* `Complex.legendreQ_one` — `Q₁(t) = t Q₀(t) - 1`.
* `Complex.add_one_mul_legendreQ_add_one` — the three-term recurrence
  `(ν + 1) Q_{ν+1}(t) = (2ν + 1) t Q_ν(t) - ν Q_{ν-1}(t)` for `0 < re ν`.
* `Complex.legendreQ_eq_regularizedGaussHGFun` — the hypergeometric form
  `Q_ν(t) = Γ(ν + 1)² / (2 Γ(2ν + 2)) · z ^ (ν + 1) · ₂F₁(ν + 1, ν + 1; 2ν + 2; z)` with
  `z = 2 / (1 + t)`, stated with the regularized Gauss function.
* `Complex.norm_legendreQ_le` — the bound
  `‖Q_ν(t)‖ ≤ (2 / √(t² - 1)) ^ (re ν + 1) / (re ν + 1)`, depending on `ν` only through `re ν`.
* `Complex.norm_legendreQ_le_rpow_mul_norm_legendreQ_zero` — the geometric decay in the degree
  `‖Q_ν(t)‖ ≤ (t + √(t² - 1)) ^ (-re ν) ‖Q₀(t)‖` for `0 ≤ re ν`.
* `Complex.isBigO_legendreQ_rpow_atTop`, `Complex.tendsto_cpow_mul_legendreQ_atTop` — the decay
  `Q_ν(t) = O(t ^ (-(re ν + 1)))` at infinity, and its sharp form
  `t ^ (ν + 1) Q_ν(t) → 2 ^ ν Γ(ν + 1)² / Γ(2ν + 2)`.
* `Complex.isBigO_legendreQ_rpow_Ici` — the same decay uniformly on `[t₀, ∞)` for every `1 < t₀`.
* `Complex.tendsto_legendreQ_sub_half_log_div_nhdsGT_one`,
  `Complex.tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one` — the expansion at `t = 1` with its
  constant term, `Q_ν(t) = ½ log((t + 1) / (t - 1)) - (ψ(ν + 1) - ψ(1)) + o(1)` as `t → 1⁺`,
  where `ψ` is the digamma function; equivalently `Q_ν(t) - Q₀(t) → -(ψ(ν + 1) - ψ(1))`.
* `Complex.isBigO_legendreQ_add_half_log_nhdsGT_one` — its consequence, the logarithmic
  singularity `Q_ν(t) = -½ log (t - 1) + O(1)` as `t → 1⁺`.
* `Complex.contDiffAt_legendreQ`, `Complex.legendreQ_ode` — `t ↦ Q_ν(t)` is smooth on `(1, ∞)`
  and satisfies Legendre's equation `(1 - t²) Q_ν'' - 2 t Q_ν' + ν (ν + 1) Q_ν = 0` there.

Together, `legendreQ_zero`, `legendreQ_one` and the recurrence at natural `ν` determine `Q_n(t)`
for every natural number `n` in terms of `Q₀(t) = ½ log((t + 1) / (t - 1))`.

## Implementation notes

The definition is intended for `1 < t` and `-1 < re ν`, where the integral converges absolutely,
and every theorem assumes these conditions (the degree is fixed in `legendreQ_zero` and
`legendreQ_one`). Outside this range `legendreQ` is either the junk value `0` of a non-integrable
Bochner integral or an integral without the classical meaning.

The hypergeometric form follows from Euler's integral `Complex.eulerIntegral` for
`₂F₁(s, s; 2s; z)` under the substitution `x = eᵘ / (eᵘ + (t - 1) / √(t² - 1))`, which carries
`ℝ` onto `(0, 1)` and turns Euler's integrand into `z ^ (-s)` times Heine's integrand; Heine's
integrand is even, so the integral over `ℝ` is twice `Q_ν(t)`.

The recurrence and the value `Q₁` come from integrating the derivative of
`sinh u · (t + √(t² - 1) cosh u) ^ (-s)`; at `s = 1` the boundary term at infinity is
`1 / √(t² - 1)` rather than `0`, which is why `Q₁` is not the case `ν = 0` of the recurrence.

The bound `norm_legendreQ_le` compares the base with `√(t² - 1) eᵘ / 2`, which gives the decay
`O(t ^ (-(re ν + 1)))` at infinity. Its sharp form follows from the hypergeometric form, since
`t · 2 / (1 + t) → 2` and the regularized Gauss function is continuous at `0` with value
`1 / Γ(2ν + 2)`.

Near `t = 1` the mass of Heine's integrand escapes to `u → ∞`, so the limit of
`Q_ν(t) - Q₀(t)` is computed after the substitution `w = r (t + √(t² - 1) cosh u)` with
`r = t - √(t² - 1)`. It carries `(0, ∞)` onto `(1, ∞)` for every `t`, and
`Q_ν(t) - Q₀(t) = ∫_{w > 1} ((w / r) ^ (-(ν + 1)) - (w / r)⁻¹) / √((w - 1)(w - r²)) dw`.
As `t → 1⁺`, `r → 1⁻`; the integrand is dominated uniformly in `r` by a multiple of
`w ^ (-1 - m / 2) √(w / (w - 1))` with `m = min 1 (re ν + 1)`, and its limit
`(w ^ (-(ν + 1)) - w⁻¹) / (w - 1)` integrates to `-(ψ(ν + 1) + γ)` by Gauss' integral
`Complex.digamma_add_eulerMascheroniConstant_eq_integral`.

Legendre's equation is proved for the hypergeometric form, which is holomorphic in `t`: with
`m = 2 / (1 + t)`, Legendre's operator applied to `Γ(ν + 1)² / 2 · m ^ (ν + 1) · 𝐅(m)`, where
`𝐅 = 𝐅(ν + 1, ν + 1; 2ν + 2; ·)`, is `-Γ(ν + 1)² / 2 · m ^ (ν + 2)` times Gauss's hypergeometric
operator applied to `𝐅` (`Complex.regularizedGaussHGFun_ode`).

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter II, §2, (2.5)–(2.8), and §5, the display after (5.7).
* *NIST Digital Library of Mathematical Functions*, §14.5 (special values), §14.8 (behavior at
  singularities), §14.10 (recurrence relations) and §14.12 (integral representations).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-- The Legendre function of the second kind `Q_ν(t)`, given by Heine's integral
`∫₀^∞ (t + √(t² - 1) cosh u) ^ (-(ν + 1)) du` with the principal power of the positive base.
It is meaningful for `1 < t` and `-1 < re ν`, where the integral converges absolutely; outside
this range the value carries no meaning. The Gross–Zagier function `Q_{s-1}(t)` is
`legendreQ (s - 1) t`. -/
def legendreQ (ν : ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1))

/-- Unfolds `Complex.legendreQ` to Heine's integral. -/
theorem legendreQ_def (ν : ℂ) (t : ℝ) :
    legendreQ ν t =
      ∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1)) :=
  (rfl)

/-- At `t = 1` Heine's integrand is the constant `1`, whose integral over `(0, ∞)` diverges, so
`Q_ν(1)` is the junk value `0`. -/
@[simp]
theorem legendreQ_one_right (ν : ℂ) : legendreQ ν 1 = 0 := by
  simp [legendreQ_def, MeasureTheory.measureReal_def]

variable {t : ℝ}

private lemma sqrt_sq_sub_one_pos (ht : 1 < t) : 0 < √(t ^ 2 - 1) :=
  Real.sqrt_pos.2 (by nlinarith)

private lemma sq_sqrt_sq_sub_one (ht : 1 < t) : √(t ^ 2 - 1) ^ 2 = t ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

private lemma one_lt_base (ht : 1 < t) (u : ℝ) : 1 < t + √(t ^ 2 - 1) * Real.cosh u := by
  have := mul_nonneg (Real.sqrt_nonneg (t ^ 2 - 1)) (Real.cosh_pos u).le
  linarith

private lemma base_pos (ht : 1 < t) (u : ℝ) : 0 < t + √(t ^ 2 - 1) * Real.cosh u :=
  zero_lt_one.trans (one_lt_base ht u)

/-- The base grows like `e ^ u`: it is at least `√(t² - 1) / 2 · e ^ u`. -/
private lemma mul_exp_le_base (ht : 1 < t) (u : ℝ) :
    √(t ^ 2 - 1) / 2 * Real.exp u ≤ t + √(t ^ 2 - 1) * Real.cosh u := by
  have hb := Real.sqrt_nonneg (t ^ 2 - 1)
  nlinarith [Real.exp_le_two_mul_cosh u]

private lemma base_rpow_neg_le (ht : 1 < t) {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) :
    (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-σ) ≤
      (√(t ^ 2 - 1) / 2) ^ (-σ) * Real.exp (-σ * u) := by
  have hb := sqrt_sq_sub_one_pos ht
  calc (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-σ)
      ≤ (√(t ^ 2 - 1) / 2 * Real.exp u) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (mul_exp_le_base ht u) (by linarith)
    _ = (√(t ^ 2 - 1) / 2) ^ (-σ) * Real.exp (-σ * u) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u]

private lemma integrableOn_base_rpow_neg (ht : 1 < t) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u => (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-σ)) (Ioi 0) := by
  refine Integrable.mono'
    ((exp_neg_integrableOn_Ioi 0 hσ).const_mul ((√(t ^ 2 - 1) / 2) ^ (-σ))) ?_ ?_
  · exact ((by fun_prop : Continuous fun u => t + √(t ^ 2 - 1) * Real.cosh u).rpow_const
      fun u => Or.inl (base_pos ht u).ne').aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (base_pos ht u).le _)]
    exact base_rpow_neg_le ht hσ.le u

private lemma continuous_cpow_base (ht : 1 < t) (s : ℂ) :
    Continuous fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s :=
  (continuous_ofReal.comp (by fun_prop)).cpow continuous_const fun u =>
    ofReal_mem_slitPlane.2 (base_pos ht u)

private lemma norm_cpow_base (ht : 1 < t) (s : ℂ) (u : ℝ) :
    ‖((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s‖ =
      (t + √(t ^ 2 - 1) * Real.cosh u) ^ s.re :=
  norm_cpow_eq_rpow_re_of_pos (base_pos ht u) s

private lemma integrableOn_cpow_neg (ht : 1 < t) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_base_rpow_neg ht hs)
    (continuous_cpow_base ht _).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_cpow_base ht, neg_re]

/-- Heine's integral for `Q_ν(t)` converges absolutely when `-1 < re ν` and `1 < t`. -/
theorem integrableOn_legendreQ_integrand {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    IntegrableOn (fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1)))
      (Ioi 0) :=
  integrableOn_cpow_neg ht (by simp; linarith)

/-- The log-weighted integrand `log b · b ^ (-m)` is at most `(2 / m) b ^ (-(m / 2))`, where
`b = t + √(t² - 1) cosh u`. -/
private lemma log_mul_base_rpow_neg_le (ht : 1 < t) {m : ℝ} (hm : 0 < m) (u : ℝ) :
    Real.log (t + √(t ^ 2 - 1) * Real.cosh u) * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-m) ≤
      2 / m * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-(m / 2)) := by
  have hc := one_lt_base ht u
  calc Real.log (t + √(t ^ 2 - 1) * Real.cosh u) * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-m)
      ≤ (t + √(t ^ 2 - 1) * Real.cosh u) ^ (m / 2) / (m / 2) *
        (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-m) :=
        mul_le_mul_of_nonneg_right (Real.log_le_rpow_div (by linarith) (by linarith))
          (Real.rpow_nonneg (by linarith) _)
    _ = 2 / m * ((t + √(t ^ 2 - 1) * Real.cosh u) ^ (m / 2) *
        (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-m)) := by field_simp
    _ = 2 / m * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-(m / 2)) := by
        rw [← Real.rpow_add (by linarith), show m / 2 + -m = -(m / 2) by ring]

/-- The domination of the degree derivative of Heine's integrand used for `hasDerivAt_legendreQ`:
`‖log c · c ^ (-(w + 1))‖ ≤ (2 / δ) c ^ (-(δ / 2))` for the base `c ≥ 1` and `δ ≤ re (w + 1)`. -/
private lemma norm_log_mul_cpow_base_le (ht : 1 < t) {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hw : δ ≤ (w + 1).re) (u : ℝ) :
    ‖-((Real.log (t + √(t ^ 2 - 1) * Real.cosh u) : ℂ) *
      ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(w + 1)))‖ ≤
      2 / δ * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-(δ / 2)) := by
  have hc := one_lt_base ht u
  rw [norm_neg, norm_mul, norm_cpow_base ht, norm_real,
    Real.norm_of_nonneg (Real.log_nonneg hc.le), neg_re]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc.le (neg_le_neg hw))
    (Real.log_nonneg hc.le)).trans (log_mul_base_rpow_neg_le ht hδ u)

/-- The degree derivative of Heine's integral:
`∂_ν Q_ν(t) = -∫₀^∞ log(t + √(t² - 1) cosh u) (t + √(t² - 1) cosh u) ^ (-(ν + 1)) du`
for `-1 < re ν` and `1 < t`. -/
theorem hasDerivAt_legendreQ {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    HasDerivAt (legendreQ · t)
      (-∫ u in Ioi (0 : ℝ), (Real.log (t + √(t ^ 2 - 1) * Real.cosh u) : ℂ) *
        ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1))) ν := by
  set δ := (ν.re + 1) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hlog (u : ℝ) : Complex.log (t + √(t ^ 2 - 1) * Real.cosh u : ℝ) =
      (Real.log (t + √(t ^ 2 - 1) * Real.cosh u) : ℂ) :=
    (ofReal_log (base_pos ht u).le).symm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (w : ℂ) (u : ℝ) => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(w + 1)))
    (F' := fun (w : ℂ) (u : ℝ) => -((Real.log (t + √(t ^ 2 - 1) * Real.cosh u) : ℂ) *
      ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(w + 1))))
    (x₀ := ν) (bound := fun u => 2 / δ * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-(δ / 2)))
    (Metric.ball_mem_nhds ν hδ0)
    (Eventually.of_forall fun w => (continuous_cpow_base ht _).aestronglyMeasurable)
    (integrableOn_legendreQ_integrand hν ht)
    (((continuous_ofReal.comp ((by fun_prop : Continuous fun u =>
      t + √(t ^ 2 - 1) * Real.cosh u).log fun u => (base_pos ht u).ne')).mul
      (continuous_cpow_base ht _)).neg.aestronglyMeasurable) ?_
    ((integrableOn_base_rpow_neg ht (by linarith)).const_mul _) ?_
  · rw [integral_neg] at key
    exact key.2
  · refine ae_of_all _ fun u w hw => norm_log_mul_cpow_base_le ht hδ0 ?_ u
    have hw' : |w.re - ν.re| < δ :=
      calc |w.re - ν.re| = |(w - ν).re| := by rw [sub_re]
        _ ≤ ‖w - ν‖ := abs_re_le_norm _
        _ < δ := by rwa [Metric.mem_ball, dist_eq] at hw
    rw [add_re, one_re]
    linarith [(abs_lt.1 hw').1]
  · refine ae_of_all _ fun u w _ => ?_
    have hf : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) w := ((hasDerivAt_id' w).add_const 1).neg
    refine (hf.const_cpow (c := ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ))
      (Or.inl (ofReal_ne_zero.2 (base_pos ht u).ne'))).congr_deriv ?_
    rw [hlog]
    ring

/-- For `1 < t`, the degree map `ν ↦ Q_ν(t)` is complex differentiable at every `ν` with
`-1 < re ν`. -/
theorem differentiableAt_legendreQ {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    DifferentiableAt ℂ (legendreQ · t) ν :=
  (hasDerivAt_legendreQ hν ht).differentiableAt

/-- For `1 < t`, the degree map `ν ↦ Q_ν(t)` is holomorphic on the half-plane `-1 < re ν`. -/
theorem analyticOnNhd_legendreQ (ht : 1 < t) :
    AnalyticOnNhd ℂ (legendreQ · t) {ν | -1 < ν.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hν => (differentiableAt_legendreQ hν ht).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

/-- An antiderivative of `1 / (t + √(t² - 1) cosh u)`. -/
private lemma hasDerivAt_log_sub_log (ht : 1 < t) (u : ℝ) :
    HasDerivAt (fun u => Real.log (√(t ^ 2 - 1) * Real.exp u + (t - 1)) -
        Real.log (√(t ^ 2 - 1) * Real.exp u + (t + 1)))
      ((t + √(t ^ 2 - 1) * Real.cosh u)⁻¹) u := by
  have hb := sqrt_sq_sub_one_pos ht
  have hb2 := sq_sqrt_sq_sub_one ht
  have h1 : 0 < √(t ^ 2 - 1) * Real.exp u + (t - 1) := by positivity
  have h2 : 0 < √(t ^ 2 - 1) * Real.exp u + (t + 1) := by positivity
  have hd (a : ℝ) : HasDerivAt (fun u => √(t ^ 2 - 1) * Real.exp u + a)
      (√(t ^ 2 - 1) * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).const_mul _).add_const a
  refine ((hd _).log h1.ne').sub ((hd _).log h2.ne') |>.congr_deriv ?_
  have hc := base_pos ht u
  rw [Real.cosh_eq, Real.exp_neg] at hc ⊢
  field_simp
  linear_combination 2 * hb2

/-- `Q₀(t) = ½ log((t + 1) / (t - 1))` for `1 < t`. -/
theorem legendreQ_zero (ht : 1 < t) :
    legendreQ 0 t = (Real.log ((t + 1) / (t - 1)) / 2 : ℝ) := by
  have hb := sqrt_sq_sub_one_pos ht
  have hb2 := sq_sqrt_sq_sub_one ht
  have hint : IntegrableOn (fun u => (t + √(t ^ 2 - 1) * Real.cosh u)⁻¹) (Ioi 0) := by
    simpa [Real.rpow_neg_one] using integrableOn_base_rpow_neg ht one_pos
  have htop : Tendsto (fun u => √(t ^ 2 - 1) * Real.exp u + (t + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.const_mul_atTop hb)
  have hlim : Tendsto (fun u => Real.log (√(t ^ 2 - 1) * Real.exp u + (t - 1)) -
      Real.log (√(t ^ 2 - 1) * Real.exp u + (t + 1))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.const_div_atTop 2))
    rw [Real.log_one] at h
    refine h.congr' (Eventually.of_forall fun u => ?_)
    have h2 : 0 < √(t ^ 2 - 1) * Real.exp u + (t + 1) := by positivity
    have h1 : 0 < √(t ^ 2 - 1) * Real.exp u + (t - 1) := by
      nlinarith [Real.exp_pos u]
    simp only [Function.comp_apply]
    rw [← Real.log_div h1.ne' h2.ne']
    congr 1
    field_simp
    ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_log_sub_log ht u) hint hlim
  have hsq : (t + 1) / (t - 1) =
      ((√(t ^ 2 - 1) + (t + 1)) / (√(t ^ 2 - 1) + (t - 1))) ^ 2 := by
    have : 0 < √(t ^ 2 - 1) + (t - 1) := by linarith
    field_simp
    linear_combination 2 * hb2
  have hp : 0 < √(t ^ 2 - 1) + (t - 1) := by linarith
  rw [legendreQ, zero_add]
  simp_rw [cpow_neg_one, ← ofReal_inv]
  rw [integral_complex_ofReal, hval, Real.exp_zero, mul_one, hsq, Real.log_pow,
    Real.log_div (by positivity) hp.ne']
  push_cast
  ring

/-- The derivative of `sinh u · (t + √(t² - 1) cosh u) ^ (-s)`, written in the three powers
`-(s - 1)`, `-s` and `-(s + 1)` of the base. -/
private lemma hasDerivAt_sinh_mul_cpow (ht : 1 < t) (s : ℂ) (u : ℝ) :
    HasDerivAt
      (fun u : ℝ => (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s))
      ((√(t ^ 2 - 1) : ℂ)⁻¹ *
        ((1 - s) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1)) +
          (2 * s - 1) * t * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s) -
          s * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s + 1)))) u := by
  have hb0 : (√(t ^ 2 - 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_sq_sub_one_pos ht).ne'
  have hb2 : (√(t ^ 2 - 1) : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := by
    exact_mod_cast sq_sqrt_sq_sub_one ht
  have hcs : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq u
  have hC0 : ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (base_pos ht u).ne'
  have hc : HasDerivAt (fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ))
      ((√(t ^ 2 - 1) * Real.sinh u : ℝ) : ℂ) u :=
    (((Real.hasDerivAt_cosh u).const_mul _).const_add t).ofReal_comp
  have hcp := (hasStrictDerivAt_cpow_const (c := -s)
    (ofReal_mem_slitPlane.2 (base_pos ht u))).hasDerivAt.comp u hc
  refine ((Real.hasDerivAt_sinh u).ofReal_comp.mul hcp).congr_deriv ?_
  simp only [Function.comp_apply]
  set C := ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) with hC
  have e1 : C ^ (-s) = C * C ^ (-(s + 1)) := by
    conv_lhs => rw [show -s = 1 + -(s + 1) by ring]
    rw [cpow_add _ _ hC0, cpow_one]
  have e2 : C ^ (-(s - 1)) = C ^ 2 * C ^ (-(s + 1)) := by
    conv_lhs => rw [show -(s - 1) = 2 + -(s + 1) by ring]
    rw [cpow_add _ _ hC0, cpow_two]
  have e3 : C ^ (-s - 1) = C ^ (-(s + 1)) := by
    rw [show -s - 1 = -(s + 1) by ring]
  rw [e1, e2, e3, eq_inv_mul_iff_mul_eq₀ hb0]
  set P := C ^ (-(s + 1))
  simp only [hC, ofReal_add, ofReal_mul]
  linear_combination (P * s * (√(t ^ 2 - 1) : ℂ) ^ 2) * hcs + (P * s) * hb2

/-- Integrating the derivative of `sinh u · (t + √(t² - 1) cosh u) ^ (-s)` over `(0, ∞)`, when
the product tends to `L` at infinity. -/
private lemma integral_sinh_mul_cpow_deriv (ht : 1 < t) {s L : ℂ} (hs : 0 < s.re)
    (h1 : IntegrableOn (fun u : ℝ =>
      (1 - s) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1))) (Ioi 0))
    (hL : Tendsto (fun u : ℝ =>
      (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) atTop (𝓝 L)) :
    (1 - s) * (∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1))) +
        (2 * s - 1) * t *
          (∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) -
        s * (∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s + 1))) =
      √(t ^ 2 - 1) * L := by
  have hb0 : (√(t ^ 2 - 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_sq_sub_one_pos ht).ne'
  have h2 := (integrableOn_cpow_neg ht hs).const_mul ((2 * s - 1) * t)
  have h3 := (integrableOn_cpow_neg ht (s := s + 1) (by simp; linarith)).const_mul s
  have h12 : IntegrableOn (fun u : ℝ =>
      (1 - s) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(s - 1)) +
        (2 * s - 1) * t * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) (Ioi 0) :=
    h1.add h2
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_sinh_mul_cpow ht s u) ((h12.sub h3).const_mul _) hL
  rw [integral_const_mul, integral_sub h12 h3, integral_add h1 h2] at hval
  simp only [integral_const_mul, Real.sinh_zero, ofReal_zero, zero_mul, sub_zero] at hval
  rw [← hval]
  field_simp

/-- `Q₁(t) = t Q₀(t) - 1` for `1 < t`. -/
theorem legendreQ_one (ht : 1 < t) : legendreQ 1 t = t * legendreQ 0 t - 1 := by
  have hb := sqrt_sq_sub_one_pos ht
  have hg : ContinuousAt
      (fun y : ℝ => (1 - y ^ 2) / (2 * t * y + √(t ^ 2 - 1) * (1 + y ^ 2))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hb.ne')
  have hreal : Tendsto (fun u => Real.sinh u / (t + √(t ^ 2 - 1) * Real.cosh u)) atTop
      (𝓝 (√(t ^ 2 - 1))⁻¹) := by
    have h := hg.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
    have h0 : (1 - (0 : ℝ) ^ 2) / (2 * t * 0 + √(t ^ 2 - 1) * (1 + 0 ^ 2)) =
        (√(t ^ 2 - 1))⁻¹ := by simp
    rw [h0] at h
    refine h.congr' (Eventually.of_forall fun u => ?_)
    have hc := base_pos ht u
    simp only [Function.comp_apply]
    rw [Real.sinh_eq, Real.exp_neg]
    rw [Real.cosh_eq, Real.exp_neg] at hc ⊢
    field_simp
  have hL : Tendsto (fun u : ℝ =>
      (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(1 : ℂ))) atTop
      (𝓝 ((√(t ^ 2 - 1))⁻¹ : ℝ)) := by
    refine ((continuous_ofReal.tendsto _).comp hreal).congr fun u => ?_
    rw [Function.comp_apply, cpow_neg_one]
    push_cast
    ring
  have h := integral_sinh_mul_cpow_deriv ht (s := 1) (by simp) (by simp) hL
  have hb' : (√(t ^ 2 - 1) : ℂ) * (((√(t ^ 2 - 1))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [ofReal_inv]
    exact mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')
  rw [legendreQ, legendreQ, zero_add]
  linear_combination -h - hb'

/-- The three-term recurrence `(ν + 1) Q_{ν+1}(t) = (2ν + 1) t Q_ν(t) - ν Q_{ν-1}(t)` for
`0 < re ν` and `1 < t`. -/
theorem add_one_mul_legendreQ_add_one {ν : ℂ} (hν : 0 < ν.re) (ht : 1 < t) :
    (ν + 1) * legendreQ (ν + 1) t =
      (2 * ν + 1) * t * legendreQ ν t - ν * legendreQ (ν - 1) t := by
  have hσ : 1 < (ν + 1).re := by simp; linarith
  have hlim : Tendsto (fun u => (√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re) *
      Real.exp (-(((ν + 1).re - 1) * u))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by linarith : 0 < (ν + 1).re - 1))).const_mul
        ((√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re))
  have hL : Tendsto (fun u : ℝ =>
      (Real.sinh u : ℂ) * ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [norm_mul, norm_real, norm_cpow_base ht, neg_re,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hu)]
    calc Real.sinh u * (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-(ν + 1).re)
        ≤ Real.exp u * ((√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re) *
          Real.exp (-(ν + 1).re * u)) :=
          mul_le_mul (by rw [Real.sinh_eq]; linarith [Real.exp_pos u, Real.exp_pos (-u)])
            (base_rpow_neg_le ht (by linarith) u)
            (Real.rpow_nonneg (base_pos ht u).le _) (Real.exp_pos u).le
      _ = (√(t ^ 2 - 1) / 2) ^ (-(ν + 1).re) * Real.exp (-(((ν + 1).re - 1) * u)) := by
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
  have h1 := (integrableOn_cpow_neg ht (s := ν + 1 - 1) (by simpa using hν)).const_mul
    (1 - (ν + 1))
  have h := integral_sinh_mul_cpow_deriv ht (s := ν + 1) (by linarith) h1 hL
  rw [legendreQ, legendreQ, legendreQ, show -(ν - 1 + 1) = -(ν + 1 - 1) by ring]
  linear_combination -h

/-! ### The hypergeometric form -/

/-- The substitution `x = eᵘ / (eᵘ + K)` with `K = (t - 1) / √(t² - 1)`, which carries `ℝ` onto
`(0, 1)` and Heine's integrand to Euler's integrand for `₂F₁(s, s; 2s; 2 / (1 + t))`. -/
private def eulerSubst (t u : ℝ) : ℝ :=
  Real.exp u / (Real.exp u + (t - 1) / √(t ^ 2 - 1))

private lemma eulerSubst_const_pos (ht : 1 < t) : 0 < (t - 1) / √(t ^ 2 - 1) :=
  div_pos (by linarith) (sqrt_sq_sub_one_pos ht)

private lemma hasDerivAt_eulerSubst (ht : 1 < t) (u : ℝ) :
    HasDerivAt (eulerSubst t) (eulerSubst t u * (1 - eulerSubst t u)) u := by
  have hK := eulerSubst_const_pos ht
  refine ((Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).add_const _)
    (by positivity)).congr_deriv ?_
  simp only [eulerSubst]
  field_simp

private lemma image_eulerSubst (ht : 1 < t) : eulerSubst t '' univ = Ioo 0 1 := by
  have hb := sqrt_sq_sub_one_pos ht
  have hK := eulerSubst_const_pos ht
  ext x
  simp only [image_univ, mem_range, mem_Ioo, eulerSubst]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨Real.log ((t - 1) / √(t ^ 2 - 1) * x / (1 - x)), ?_⟩
    rw [Real.exp_log (by positivity)]
    field_simp
    ring

private lemma eulerSubst_mem_Ioo (ht : 1 < t) (u : ℝ) : eulerSubst t u ∈ Ioo 0 1 :=
  image_eulerSubst ht ▸ mem_image_of_mem _ (mem_univ u)

private lemma injective_eulerSubst (ht : 1 < t) : Function.Injective (eulerSubst t) := by
  have hK := eulerSubst_const_pos ht
  intro u v h
  simp only [eulerSubst] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact Real.exp_injective (mul_left_cancel₀ hK.ne' (by linarith))

/-- The real identity behind the substitution: with `x = eulerSubst t u` and `z = 2 / (1 + t)`,
`z x (1 - x) = (t + √(t² - 1) cosh u)⁻¹ (1 - z x)`. -/
private lemma eulerSubst_mul_one_sub_eulerSubst (ht : 1 < t) (u : ℝ) :
    2 / (1 + t) * eulerSubst t u * (1 - eulerSubst t u) =
      (t + √(t ^ 2 - 1) * Real.cosh u)⁻¹ * (1 - 2 / (1 + t) * eulerSubst t u) := by
  have hb := sqrt_sq_sub_one_pos ht
  have hb2 := sq_sqrt_sq_sub_one ht
  have hC := base_pos ht u
  rw [Real.cosh_eq, Real.exp_neg] at hC
  rw [eulerSubst, Real.cosh_eq, Real.exp_neg]
  field_simp
  linear_combination (t - 1) * hb2

/-- Under `x = eulerSubst t u`, the Jacobian `x (1 - x)` times Euler's integrand for
`₂F₁(s, s; 2s; z)`, `z = 2 / (1 + t)`, is `z ^ (-s)` times Heine's integrand. -/
private lemma eulerIntegrand_eulerSubst (ht : 1 < t) (s : ℂ) (u : ℝ) :
    ((eulerSubst t u * (1 - eulerSubst t u) : ℝ) : ℂ) *
      ((eulerSubst t u : ℂ) ^ (s - 1) * (1 - (eulerSubst t u : ℂ)) ^ (2 * s - s - 1) *
        (1 - ((2 / (1 + t) : ℝ) : ℂ) * eulerSubst t u) ^ (-s)) =
      (((2 / (1 + t) : ℝ) : ℂ) ^ s)⁻¹ *
        ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s) := by
  have hC := base_pos ht u
  have key := eulerSubst_mul_one_sub_eulerSubst ht u
  set x := eulerSubst t u
  set z : ℝ := 2 / (1 + t) with hz_def
  have hx0 : 0 < x := (eulerSubst_mem_Ioo ht u).1
  have hx1 : 0 < 1 - x := sub_pos.2 (eulerSubst_mem_Ioo ht u).2
  have hz0 : 0 < z := by rw [hz_def]; positivity
  have hw : 0 < 1 - z * x := by
    have : z < 1 := by rw [hz_def, div_lt_one (by linarith)]; linarith
    have : x < 1 := by linarith
    nlinarith
  have keyC : (z : ℂ) ^ s * (x : ℂ) ^ s * ((1 - x : ℝ) : ℂ) ^ s =
      (((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s)⁻¹ * ((1 - z * x : ℝ) : ℂ) ^ s := by
    have := congrArg (fun r : ℝ => (r : ℂ) ^ s) key
    rwa [ofReal_mul (z * x), ofReal_mul_cpow (by positivity), ofReal_mul z,
      ofReal_mul_cpow hz0.le, ofReal_mul _ (1 - z * x),
      ofReal_mul_cpow (by positivity), ofReal_inv,
      inv_cpow_ofReal_nonneg hC.le] at this
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  have hyC : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx1.ne'
  have hzs : (z : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hz0.ne'))
  have hws : ((1 - z * x : ℝ) : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hw.ne'))
  have hCs : ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hC.ne'))
  rw [show 2 * s - s - 1 = s - 1 by ring,
    show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - z * x = ((1 - z * x : ℝ) : ℂ) by push_cast; ring,
    cpow_sub _ _ hxC, cpow_sub _ _ hyC, cpow_one, cpow_one, cpow_neg, cpow_neg]
  rw [ofReal_mul]
  -- Replace the powers and casts by atoms, so that `field_simp` does not rewrite inside the casts
  -- and the goal becomes a rational identity in `keyC`.
  generalize (x : ℂ) ^ s = X at keyC ⊢
  generalize ((1 - x : ℝ) : ℂ) ^ s = Y at keyC ⊢
  generalize ((1 - z * x : ℝ) : ℂ) ^ s = W at keyC hws ⊢
  generalize (z : ℂ) ^ s = Z at keyC hzs ⊢
  generalize ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ s = D at keyC hCs ⊢
  generalize (x : ℂ) = X₀ at hxC ⊢
  generalize ((1 - x : ℝ) : ℂ) = Y₀ at hyC ⊢
  have keyD : Z * X * Y * D = W := by rw [keyC]; field_simp
  field_simp
  linear_combination keyD

/-- Heine's integrand is even in `u`, so its integral over `ℝ` is twice that over `(0, ∞)`. -/
private lemma integral_cpow_neg_eq_two_mul {s : ℂ}
    (hint : Integrable fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)) :
    ∫ u, ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s) =
      2 * ∫ u in Ioi (0 : ℝ), ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s) := by
  have h := integral_comp_neg_Ioi 0
    fun u : ℝ => ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-s)
  simp only [Real.cosh_neg, neg_zero] at h
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, ← h, two_mul]

/-- The hypergeometric form of Heine's integral: for `-1 < re ν` and `1 < t`, with
`z = 2 / (1 + t)`,
`Q_ν(t) = Γ(ν + 1)² / 2 · z ^ (ν + 1) · regularizedGaussHGFun (ν + 1) (ν + 1) (2ν + 2) z`,
where `regularizedGaussHGFun a b c z = ₂F₁(a, b; c; z) / Γ(c)` is the regularized Gauss
function. Equivalently,
`Q_ν(t) = Γ(ν + 1)² / (2 Γ(2ν + 2)) · z ^ (ν + 1) · ₂F₁(ν + 1, ν + 1; 2ν + 2; z)`. -/
theorem legendreQ_eq_regularizedGaussHGFun {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    legendreQ ν t = Gamma (ν + 1) ^ 2 / 2 * ((2 / (1 + t) : ℝ) : ℂ) ^ (ν + 1) *
      regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1)) ((2 / (1 + t) : ℝ) : ℂ) := by
  have hs : 0 < (ν + 1).re := by simp; linarith
  have hsc : (ν + 1).re < (2 * (ν + 1)).re := by simp; linarith
  have hz0 : 0 < 2 / (1 + t) := div_pos two_pos (by linarith)
  have hz1 : 2 / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hzs : ((2 / (1 + t) : ℝ) : ℂ) ^ (ν + 1) ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hz0.ne'))
  have hG := Gamma_ne_zero_of_re_pos hs
  rw [regularizedGaussHGFun_eq_eulerIntegral _ hs hsc
    (by rw [norm_real, Real.norm_of_nonneg hz0.le]; exact hz1), eulerIntegral_def]
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ (ν + 1 - 1) *
    (1 - (x : ℂ)) ^ (2 * (ν + 1) - (ν + 1) - 1) *
      (1 - ((2 / (1 + t) : ℝ) : ℂ) * x) ^ (-(ν + 1))
  have hgi : IntegrableOn g (Ioo 0 1) :=
    (intervalIntegrable_eulerIntegrand (ν + 1) hs hsc (by
      rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
      linarith)).1.mono_set Ioo_subset_Ioc_self
  have hderiv (u : ℝ) (_ : u ∈ univ) :=
    (hasDerivAt_eulerSubst ht u).hasDerivWithinAt (s := univ)
  have hpt (u : ℝ) : |eulerSubst t u * (1 - eulerSubst t u)| • g (eulerSubst t u) =
      (((2 / (1 + t) : ℝ) : ℂ) ^ (ν + 1))⁻¹ *
        ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1)) := by
    have hx := eulerSubst_mem_Ioo ht u
    rw [abs_of_pos (mul_pos hx.1 (sub_pos.2 hx.2)), real_smul]
    exact eulerIntegrand_eulerSubst ht (ν + 1) u
  have hint : Integrable fun u : ℝ =>
      ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-(ν + 1)) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv
      (injective_eulerSubst ht).injOn g).1 (by rwa [image_eulerSubst ht])
    rw [integrableOn_univ] at h
    simpa only [hpt, ← mul_assoc, mul_inv_cancel₀ hzs, one_mul] using
      h.const_mul (((2 / (1 + t) : ℝ) : ℂ) ^ (ν + 1))
  have hJ : ∫ x in (0 : ℝ)..1, g x =
      (((2 / (1 + t) : ℝ) : ℂ) ^ (ν + 1))⁻¹ * (2 * legendreQ ν t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← image_eulerSubst ht, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        hderiv (injective_eulerSubst ht).injOn, Measure.restrict_univ]
    simp_rw [hpt]
    rw [integral_const_mul, integral_cpow_neg_eq_two_mul hint, legendreQ]
  rw [hJ, show 2 * (ν + 1) - (ν + 1) = ν + 1 by ring]
  field_simp

/-! ### Asymptotics -/

/-- An explicit bound for Heine's integral: for `-1 < re ν` and `1 < t`,
`‖Q_ν(t)‖ ≤ (2 / √(t² - 1)) ^ (re ν + 1) / (re ν + 1)`. It depends on `ν` only through `re ν`, and
gives the decay `Q_ν(t) = O(t ^ (-(re ν + 1)))` at infinity. -/
theorem norm_legendreQ_le {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    ‖legendreQ ν t‖ ≤ (2 / √(t ^ 2 - 1)) ^ (ν.re + 1) / (ν.re + 1) := by
  have hσ : 0 < ν.re + 1 := by linarith
  have hb := sqrt_sq_sub_one_pos ht
  refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hσ).const_mul
    ((√(t ^ 2 - 1) / 2) ^ (-(ν.re + 1)))) (ae_of_all _ fun u => ?_)).trans_eq ?_
  · rw [norm_cpow_base ht, neg_re, add_re, one_re]
    exact base_rpow_neg_le ht hσ.le u
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    field_simp

/-- **Geometric decay in the degree**: for `0 ≤ re ν` and `1 < t`,
`‖Q_ν(t)‖ ≤ (t + √(t² - 1)) ^ (-re ν) ‖Q₀(t)‖`. Heine's base `t + √(t² - 1) cosh u` is at least
`t + √(t² - 1)`, so the integrand of `Q_ν` is at most `(t + √(t² - 1)) ^ (-re ν)` times that of
`Q₀`. -/
theorem norm_legendreQ_le_rpow_mul_norm_legendreQ_zero {ν : ℂ} (hν : 0 ≤ ν.re) (ht : 1 < t) :
    ‖legendreQ ν t‖ ≤ (t + √(t ^ 2 - 1)) ^ (-ν.re) * ‖legendreQ 0 t‖ := by
  have hρ : 0 < t + √(t ^ 2 - 1) := by positivity
  -- `Q₀(t)` is the integral of the positive function `b ^ (-1)`, `b` the base
  have hQ0 : ‖legendreQ 0 t‖ = ∫ u in Ioi 0, (t + √(t ^ 2 - 1) * Real.cosh u) ^ (-1 : ℝ) := by
    have h (u : ℝ) : ((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) ^ (-((0 : ℂ) + 1)) =
        (((t + √(t ^ 2 - 1) * Real.cosh u) ^ (-1 : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow (base_pos ht u).le]
      norm_num
    rw [legendreQ_def, funext h, integral_complex_ofReal, norm_real, Real.norm_of_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun u _ => Real.rpow_nonneg (base_pos ht u).le _)]
  rw [hQ0, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ((integrableOn_base_rpow_neg ht one_pos).const_mul _)
    (ae_of_all _ fun u => ?_))
  -- `b ^ (-(re ν + 1)) = b ^ (-re ν) b ^ (-1)` and `b ^ (-re ν) ≤ (t + √(t² - 1)) ^ (-re ν)`
  have hb : t + √(t ^ 2 - 1) ≤ t + √(t ^ 2 - 1) * Real.cosh u := by
    nlinarith [Real.one_le_cosh u, Real.sqrt_nonneg (t ^ 2 - 1)]
  dsimp only
  rw [norm_cpow_base ht, show (-(ν + 1)).re = -ν.re + -1 by simp; ring,
    Real.rpow_add (base_pos ht u)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hρ hb (by linarith))
    (Real.rpow_nonneg (base_pos ht u).le _)

/-- `Q_ν(t) = O(t ^ (-(re ν + 1)))` as `t → ∞`, for `-1 < re ν`. -/
theorem isBigO_legendreQ_rpow_atTop {ν : ℂ} (hν : -1 < ν.re) :
    (legendreQ ν ·) =O[atTop] fun t : ℝ => t ^ (-(ν.re + 1)) := by
  have hσ : 0 < ν.re + 1 := by linarith
  refine IsBigO.of_bound (4 ^ (ν.re + 1) / (ν.re + 1)) ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  have ht0 : 0 < t := by linarith
  have hs : t / 2 ≤ √(t ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
  have key : (2 / √(t ^ 2 - 1)) ^ (ν.re + 1) ≤ 4 ^ (ν.re + 1) * t ^ (-(ν.re + 1)) := by
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) ht0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hσ.le
    rw [div_le_div_iff₀ (by linarith) ht0]
    linarith
  calc ‖legendreQ ν t‖ ≤ (2 / √(t ^ 2 - 1)) ^ (ν.re + 1) / (ν.re + 1) :=
        norm_legendreQ_le hν (by linarith)
    _ ≤ 4 ^ (ν.re + 1) * t ^ (-(ν.re + 1)) / (ν.re + 1) := by gcongr
    _ = 4 ^ (ν.re + 1) / (ν.re + 1) * ‖t ^ (-(ν.re + 1))‖ := by
        rw [Real.norm_of_nonneg (by positivity)]
        ring

/-- The exact decay of `Q_ν` at infinity: for `-1 < re ν`,
`t ^ (ν + 1) Q_ν(t) → 2 ^ ν Γ(ν + 1)² / Γ(2ν + 2)` as `t → ∞`. The limit is nonzero, so the
order `t ^ (-(re ν + 1))` of `isBigO_legendreQ_rpow_atTop` cannot be improved. -/
theorem tendsto_cpow_mul_legendreQ_atTop {ν : ℂ} (hν : -1 < ν.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (ν + 1) * legendreQ ν t) atTop
      (𝓝 (2 ^ ν * Gamma (ν + 1) ^ 2 / Gamma (2 * (ν + 1)))) := by
  have hz : Tendsto (fun t : ℝ => 2 / (1 + t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have htz : Tendsto (fun t : ℝ => t * (2 / (1 + t))) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub hz
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
    ring
  have hF : Tendsto (fun t : ℝ => regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1))
      ((2 / (1 + t) : ℝ) : ℂ)) atTop (𝓝 (Gamma (2 * (ν + 1)))⁻¹) := by
    have h := (analyticAt_regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1))
      (z := 0) (by simp)).continuousAt.tendsto.comp ((continuous_ofReal.tendsto 0).comp hz)
    rw [regularizedGaussHGFun_zero] at h
    exact h
  have hp : Tendsto (fun t : ℝ => ((t * (2 / (1 + t)) : ℝ) : ℂ) ^ (ν + 1)) atTop
      (𝓝 (2 ^ (ν + 1))) := by
    have h := (continuousAt_cpow_const (b := ν + 1)
      (ofReal_mem_slitPlane.2 two_pos)).tendsto.comp ((continuous_ofReal.tendsto 2).comp htz)
    exact h
  have hlim : 2 ^ ν * Gamma (ν + 1) ^ 2 / Gamma (2 * (ν + 1)) =
      Gamma (ν + 1) ^ 2 / 2 * 2 ^ (ν + 1) * (Gamma (2 * (ν + 1)))⁻¹ := by
    rw [cpow_add _ _ two_ne_zero, cpow_one]
    ring
  rw [hlim]
  refine ((hp.const_mul _).mul hF).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  rw [legendreQ_eq_regularizedGaussHGFun hν ht, ofReal_mul,
    ofReal_mul_cpow (by linarith)]
  ring

/-! ### The constant term at `t = 1` -/

/-- For `1 < t`, the point `t - √(t² - 1)` is positive. -/
private lemma sub_sqrt_sq_sub_one_pos (ht : 1 < t) : 0 < t - √(t ^ 2 - 1) := by
  have h := sq_sqrt_sq_sub_one ht
  nlinarith [sqrt_sq_sub_one_pos ht]

/-- For `1 < t`, the point `t - √(t² - 1)` is less than `1`. -/
private lemma sub_sqrt_sq_sub_one_lt_one (ht : 1 < t) : t - √(t ^ 2 - 1) < 1 := by
  have h := sq_sqrt_sq_sub_one ht
  nlinarith [sqrt_sq_sub_one_pos ht]

/-- The points `t ∓ √(t² - 1)` are reciprocal. -/
private lemma sub_sqrt_mul_add_sqrt (ht : 1 < t) :
    (t - √(t ^ 2 - 1)) * (t + √(t ^ 2 - 1)) = 1 := by
  linear_combination -sq_sqrt_sq_sub_one ht

/-- Heine's substitution `w = r (t + √(t² - 1) cosh u)` with `r = t - √(t² - 1)`, which
carries `u ∈ (0, ∞)` onto `w ∈ (1, ∞)` with `du = dw / √((w - 1)(w - r²))`. The lower endpoint
of the new integral no longer depends on `t`. -/
private lemma integral_base_eq_integral_Ioi_one (ht : 1 < t) (φ : ℝ → ℂ) :
    ∫ u in Ioi (0 : ℝ), φ (t + √(t ^ 2 - 1) * Real.cosh u) =
      ∫ w in Ioi (1 : ℝ), φ (w / (t - √(t ^ 2 - 1))) /
        (√((w - 1) * (w - (t - √(t ^ 2 - 1)) ^ 2)) : ℂ) := by
  have hε := sqrt_sq_sub_one_pos ht
  have hr := sub_sqrt_sq_sub_one_pos ht
  have hrt := sub_sqrt_mul_add_sqrt ht
  set ε := √(t ^ 2 - 1)
  set r := t - ε
  have hκ : 0 < r * ε := mul_pos hr hε
  set f : ℝ → ℝ := fun u ↦ 1 + r * ε * (Real.cosh u - 1) with hf
  have himage : f '' Ioi 0 = Ioi 1 := by
    ext w
    simp only [hf, mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have := Real.one_lt_cosh.2 hu.ne'
      nlinarith
    · intro hw
      have h1 : 1 < 1 + (w - 1) / (r * ε) := lt_add_of_pos_right _ (div_pos (by linarith) hκ)
      refine ⟨Real.arcosh (1 + (w - 1) / (r * ε)), Real.arcosh_pos h1, ?_⟩
      rw [Real.cosh_arcosh h1.le]
      field_simp
      ring
  have hinj : InjOn f (Ioi 0) := fun a ha b hb hab ↦
    Real.cosh_strictMonoOn.injOn (mem_Ici.2 (le_of_lt ha)) (mem_Ici.2 (le_of_lt hb))
      (by simpa [hf, hκ.ne'] using hab)
  have hderiv (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (r * ε * Real.sinh u) (Ioi 0) u :=
    (((Real.hasDerivAt_cosh u).sub_const 1).const_mul (r * ε) |>.const_add 1).hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu
  have hfu : f u / r = t + ε * Real.cosh u := by
    rw [div_eq_iff hr.ne', hf]
    linear_combination -hrt
  -- `(w - 1)(w - r²) = (r ε sinh u)²`, using `1 - r² = 2 r ε` and `cosh² u - 1 = sinh² u`
  have hsq : √((f u - 1) * (f u - r ^ 2)) = r * ε * Real.sinh u := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), hf]
    linear_combination (r * ε * (Real.cosh u - 1)) * hrt -
      (r * ε) ^ 2 * Real.cosh_sq u
  rw [hfu, hsq, abs_of_pos (by positivity), real_smul,
    mul_div_cancel₀ _ (ofReal_ne_zero.2 (by positivity))]

/-- The integrand of `Q_ν(t) - Q₀(t)` after Heine's substitution, with `r = t - √(t² - 1)`:
`((w / r) ^ (-(ν + 1)) - (w / r)⁻¹) / √((w - 1)(w - r²))` on `1 < w`. -/
private def nearOneKernel (ν : ℂ) (r w : ℝ) : ℂ :=
  (((w / r : ℝ) : ℂ) ^ (-(ν + 1)) - ((w / r : ℝ) : ℂ)⁻¹) / (√((w - 1) * (w - r ^ 2)) : ℂ)

private lemma legendreQ_sub_legendreQ_zero_eq_integral {ν : ℂ} (hν : -1 < ν.re) (ht : 1 < t) :
    legendreQ ν t - legendreQ 0 t =
      ∫ w in Ioi (1 : ℝ), nearOneKernel ν (t - √(t ^ 2 - 1)) w := by
  rw [legendreQ, legendreQ, ← integral_sub (integrableOn_legendreQ_integrand hν ht)
    (integrableOn_legendreQ_integrand (by simp) ht)]
  simpa only [zero_add, cpow_neg_one, nearOneKernel] using
    integral_base_eq_integral_Ioi_one ht fun b ↦ (b : ℂ) ^ (-(ν + 1)) - (b : ℂ)⁻¹

/-- For `1 / 2 ≤ r ≤ 1`, the kernel is bounded by `‖ν‖ (4 / m) w ^ (-1 - m / 2) √(w / (w - 1))`
with `m = min 1 (re ν + 1)`: integrable near `w = 1` and at infinity, uniformly in `r`. -/
private lemma norm_nearOneKernel_le {ν : ℂ} (hν : -1 < ν.re) {r w : ℝ} (hr : 1 / 2 ≤ r)
    (hr1 : r ≤ 1) (hw : 1 < w) :
    ‖nearOneKernel ν r w‖ ≤
      ‖ν‖ * (4 / min 1 (ν.re + 1)) * (w ^ (-1 - min 1 (ν.re + 1) / 2) * √(w / (w - 1))) := by
  set m := min 1 (ν.re + 1)
  have hm : 0 < m := lt_min one_pos (by linarith)
  have hr0 : 0 < r := by linarith
  have hw0 : 0 < w := by linarith
  have hc : w ≤ w / r := le_div_self hw0.le hr0 hr1
  have hc1 : 1 < w / r := hw.trans_le hc
  have hw1 : 0 < w - 1 := by linarith
  have hwr : 0 < w - r ^ 2 := by nlinarith
  -- the numerator, by the bound on the integrand of Gauss' integral for digamma
  have hnum : ‖((w / r : ℝ) : ℂ) ^ (-(ν + 1)) - ((w / r : ℝ) : ℂ)⁻¹‖ ≤
      ‖ν‖ * (2 / m) * w ^ (-1 - m / 2) * (2 * (w - r ^ 2)) := by
    have h := norm_inv_sub_cpow_neg_div_sub_one_le (s := ν + 1) hm (min_le_left _ _)
      (by rw [add_re, one_re]; exact min_le_right _ _) hc1.le
    have hc0 : 0 < w / r - 1 := by linarith
    have hd : ‖((w / r : ℝ) : ℂ) - 1‖ = w / r - 1 := by
      norm_cast
      exact Real.norm_of_nonneg hc0.le
    have hpow : (w / r) ^ (-1 - m / 2) ≤ w ^ (-1 - m / 2) :=
      Real.rpow_le_rpow_of_nonpos hw0 hc (by linarith)
    have hsub : w / r - 1 ≤ 2 * (w - r ^ 2) := by
      rw [div_sub_one hr0.ne', div_le_iff₀ hr0]
      nlinarith
    calc ‖((w / r : ℝ) : ℂ) ^ (-(ν + 1)) - ((w / r : ℝ) : ℂ)⁻¹‖
        = ‖(((w / r : ℝ) : ℂ)⁻¹ - ((w / r : ℝ) : ℂ) ^ (-(ν + 1))) / (((w / r : ℝ) : ℂ) - 1)‖ *
          (w / r - 1) := by rw [norm_div, hd, div_mul_cancel₀ _ hc0.ne', norm_sub_rev]
      _ ≤ ‖ν‖ * (2 / m) * (w / r) ^ (-1 - m / 2) * (w / r - 1) := by
          gcongr
          simpa using h
      _ ≤ ‖ν‖ * (2 / m) * w ^ (-1 - m / 2) * (2 * (w - r ^ 2)) := by gcongr
  have hden : 0 < √((w - 1) * (w - r ^ 2)) := Real.sqrt_pos.2 (mul_pos hw1 hwr)
  -- `w - r² ≤ √((w - 1)(w - r²)) √(w / (w - 1))`, as both sides squared compare `w - r² ≤ w`
  have hkey : w - r ^ 2 ≤ √((w - 1) * (w - r ^ 2)) * √(w / (w - 1)) := by
    rw [← Real.sqrt_mul (mul_pos hw1 hwr).le, Real.le_sqrt hwr.le
      (by positivity), mul_comm, ← mul_assoc, div_mul_cancel₀ _ hw1.ne']
    nlinarith
  rw [nearOneKernel, norm_div, norm_real, Real.norm_of_nonneg hden.le, div_le_iff₀ hden]
  refine hnum.trans ?_
  calc ‖ν‖ * (2 / m) * w ^ (-1 - m / 2) * (2 * (w - r ^ 2))
      ≤ ‖ν‖ * (2 / m) * w ^ (-1 - m / 2) *
        (2 * (√((w - 1) * (w - r ^ 2)) * √(w / (w - 1)))) := by gcongr
    _ = _ := by ring

private lemma nearOneKernel_one {ν : ℂ} {w : ℝ} (hw : 1 < w) :
    nearOneKernel ν 1 w = -(((w : ℂ)⁻¹ - (w : ℂ) ^ (-(ν + 1))) / ((w : ℂ) - 1)) := by
  rw [nearOneKernel, one_pow, ← sq, Real.sqrt_sq (by linarith), div_one, ofReal_sub, ofReal_one,
    ← neg_div, neg_sub]

private lemma tendsto_nearOneKernel {ν : ℂ} {w : ℝ} (hw : 1 < w) :
    Tendsto (fun r ↦ nearOneKernel ν r w) (𝓝[<] 1) (𝓝 (nearOneKernel ν 1 w)) := by
  have hq : ContinuousAt (fun r : ℝ ↦ ((w / r : ℝ) : ℂ)) 1 :=
    continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id one_ne_zero)
  have hq1 : ((w / 1 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by simp; linarith)
  have hden : ContinuousAt (fun r : ℝ ↦ ((√((w - 1) * (w - r ^ 2)) : ℝ) : ℂ)) 1 := by fun_prop
  refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
  refine ((hq.cpow continuousAt_const hq1).sub (hq.inv₀ (slitPlane_ne_zero hq1))).div hden ?_
  rw [one_pow, ← sq, Real.sqrt_sq (by linarith), ofReal_ne_zero]
  linarith

/-- The integral of the kernel tends to its value at `r = 1` as `r → 1⁻`, by dominated
convergence. -/
private lemma tendsto_integral_nearOneKernel {ν : ℂ} (hν : -1 < ν.re) :
    Tendsto (fun r ↦ ∫ w in Ioi (1 : ℝ), nearOneKernel ν r w) (𝓝[<] 1)
      (𝓝 (∫ w in Ioi (1 : ℝ), nearOneKernel ν 1 w)) := by
  have hm : 0 < min 1 (ν.re + 1) := lt_min one_pos (by linarith)
  refine tendsto_integral_filter_of_dominated_convergence (fun w : ℝ ↦ ‖ν‖ *
      (4 / min 1 (ν.re + 1)) * (w ^ (-1 - min 1 (ν.re + 1) / 2) * √(w / (w - 1))))
    (Eventually.of_forall fun r ↦ (by unfold nearOneKernel; fun_prop : Measurable
      (nearOneKernel ν r)).aestronglyMeasurable) ?_
    ((TauCeti.integrableOn_rpow_mul_sqrt_div_sub_one_iff.2 (by linarith)).const_mul _) ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact norm_nearOneKernel_le hν hr.1.le hr.2.le hw
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact tendsto_nearOneKernel hw

/-- The constant term of `Q_ν(t)` relative to `Q₀(t)` at `t = 1`: for `-1 < re ν`,
`Q_ν(t) - Q₀(t) → -(ψ(ν + 1) - ψ(1))` as `t → 1⁺`, where `ψ = Γ′ / Γ` is the digamma function.
-/
theorem tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one {ν : ℂ} (hν : -1 < ν.re) :
    Tendsto (fun t : ℝ ↦ legendreQ ν t - legendreQ 0 t) (𝓝[>] 1)
      (𝓝 (-(digamma (ν + 1) - digamma 1))) := by
  have hr : Tendsto (fun t : ℝ ↦ t - √(t ^ 2 - 1)) (𝓝[>] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun t : ℝ ↦ t - √(t ^ 2 - 1)) 1 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_sqrt_sq_sub_one_lt_one ht
  have hval : ∫ w in Ioi (1 : ℝ), nearOneKernel ν 1 w = -(digamma (ν + 1) - digamma 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ nearOneKernel_one hw, integral_neg,
      ← digamma_add_eulerMascheroniConstant_eq_integral (by simp; linarith), digamma_one]
    ring
  rw [← hval]
  refine ((tendsto_integral_nearOneKernel hν).comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (legendreQ_sub_legendreQ_zero_eq_integral hν ht).symm

/-- The Legendre function `Q_ν(t)` near `t = 1`, with its constant term: for `-1 < re ν`,
`Q_ν(t) = ½ log((t + 1) / (t - 1)) - (ψ(ν + 1) - ψ(1)) + o(1)` as `t → 1⁺`, where
`ψ = Γ′ / Γ` is the digamma function. With `ν = s - 1` this is the expansion
`Q_{s-1}(t) = ½ log((t + 1) / (t - 1)) - (Γ′/Γ(s) - Γ′/Γ(1)) + o(1)` of Gross–Zagier. -/
theorem tendsto_legendreQ_sub_half_log_div_nhdsGT_one {ν : ℂ} (hν : -1 < ν.re) :
    Tendsto (fun t : ℝ ↦ legendreQ ν t - (Real.log ((t + 1) / (t - 1)) / 2 : ℝ)) (𝓝[>] 1)
      (𝓝 (-(digamma (ν + 1) - digamma 1))) := by
  refine (tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one hν).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [legendreQ_zero ht]

/-- The logarithmic singularity of `Q_ν` at `t = 1`: for `-1 < re ν`,
`Q_ν(t) = -½ log (t - 1) + O(1)` as `t → 1⁺`. -/
theorem isBigO_legendreQ_add_half_log_nhdsGT_one {ν : ℂ} (hν : -1 < ν.re) :
    (fun t : ℝ => legendreQ ν t + (Real.log (t - 1) / 2 : ℝ)) =O[𝓝[>] 1] fun _ => (1 : ℝ) := by
  have hlog : ContinuousAt (fun t : ℝ => ((Real.log (t + 1) / 2 : ℝ) : ℂ)) 1 :=
    continuous_ofReal.continuousAt.comp
      (((continuousAt_id.add continuousAt_const).log (by norm_num)).div_const 2)
  refine (((tendsto_legendreQ_sub_half_log_div_nhdsGT_one hν).add
    (hlog.tendsto.mono_left nhdsWithin_le_nhds)).isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht1 : 0 < t - 1 := sub_pos.2 ht
  rw [Real.log_div (by linarith) ht1.ne']
  push_cast
  ring

/-! ### Legendre's equation -/

section LegendreEquation

variable {ν : ℂ}

/-- The hypergeometric form `Γ(ν + 1)² / 2 · m ^ (ν + 1) · 𝐅(ν + 1, ν + 1; 2ν + 2; m)`,
`m = 2 / (1 + τ)`, of `Q_ν`, holomorphic in `τ` wherever `m` lies in the slit unit disk. -/
private def legendreQHG (ν τ : ℂ) : ℂ :=
  Gamma (ν + 1) ^ 2 / 2 * (2 / (1 + τ)) ^ (ν + 1) *
    regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1)) (2 / (1 + τ))

private lemma eventually_legendreQHG_domain {τ : ℂ}
    (h : 1 + τ ≠ 0 ∧ 2 / (1 + τ) ∈ slitPlane ∧ ‖2 / (1 + τ)‖ < 1) :
    ∀ᶠ τ' in 𝓝 τ, 1 + τ' ≠ 0 ∧ 2 / (1 + τ') ∈ slitPlane ∧ ‖2 / (1 + τ')‖ < 1 := by
  have hL : ContinuousAt (fun τ : ℂ => 1 + τ) τ := by fun_prop
  have h1 : ∀ᶠ τ' in 𝓝 τ, 1 + τ' ≠ 0 := hL.eventually_ne h.1
  have hc : ContinuousAt (fun τ : ℂ => 2 / (1 + τ)) τ := by fun_prop (disch := exact h.1)
  have hU : slitPlane ∩ Metric.ball (0 : ℂ) 1 ∈ 𝓝 (2 / (1 + τ)) :=
    (isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds ⟨h.2.1, mem_ball_zero_iff.2 h.2.2⟩
  filter_upwards [h1, hc.eventually_mem hU] with τ' h1 h2
  exact ⟨h1, h2.1, mem_ball_zero_iff.1 h2.2⟩

private lemma hasDerivAt_two_div_one_add {τ : ℂ} (h : 1 + τ ≠ 0) :
    HasDerivAt (fun τ : ℂ => 2 / (1 + τ)) (-2 / (1 + τ) ^ 2) τ := by
  refine ((hasDerivAt_const τ (2 : ℂ)).fun_div ((hasDerivAt_id' τ).const_add 1) h).congr_deriv
    ?_
  ring

/-- The hypergeometric form of `Q_ν` is holomorphic wherever `2 / (1 + τ)` lies in the slit unit
disk. -/
private lemma analyticAt_legendreQHG (ν : ℂ) {τ : ℂ}
    (h : 1 + τ ≠ 0 ∧ 2 / (1 + τ) ∈ slitPlane ∧ ‖2 / (1 + τ)‖ < 1) :
    AnalyticAt ℂ (legendreQHG ν) τ := by
  have hφ : AnalyticAt ℂ (fun τ : ℂ => 2 / (1 + τ)) τ :=
    analyticAt_const.div (analyticAt_const.add analyticAt_id) h.1
  exact (analyticAt_const.mul (hφ.cpow analyticAt_const h.2.1)).mul
    ((analyticAt_regularizedGaussHGFun _ _ _ h.2.2).comp (f := fun τ : ℂ => 2 / (1 + τ)) hφ)

/-- Legendre's equation for the hypergeometric form of `Q_ν`, from Gauss's equation. -/
private lemma legendreQHG_ode (ν : ℂ) {τ : ℂ}
    (h : 1 + τ ≠ 0 ∧ 2 / (1 + τ) ∈ slitPlane ∧ ‖2 / (1 + τ)‖ < 1) :
    (1 - τ ^ 2) * deriv^[2] (legendreQHG ν) τ - 2 * τ * deriv (legendreQHG ν) τ +
      ν * (ν + 1) * legendreQHG ν τ = 0 := by
  -- `legendreQHG ν` is `p · (𝐅 ∘ φ)` with `φ τ = 2 / (1 + τ)` and
  -- `p τ = Γ(ν + 1)² / 2 · φ τ ^ (ν + 1)`.
  set c := Gamma (ν + 1) ^ 2 / 2
  have hφa : AnalyticAt ℂ (fun τ : ℂ => 2 / (1 + τ)) τ :=
    analyticAt_const.div (analyticAt_const.add analyticAt_id) h.1
  have hpa : AnalyticAt ℂ (fun τ : ℂ => c * (2 / (1 + τ)) ^ (ν + 1)) τ :=
    analyticAt_const.mul (hφa.cpow analyticAt_const h.2.1)
  have hFa := analyticAt_regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1)) h.2.2
  -- `p` has logarithmic derivative `-(ν + 1) / (1 + τ)`, which gives `p′` and `p′′`.
  have hp : ∀ᶠ τ' in 𝓝 τ, HasDerivAt (fun τ : ℂ => c * (2 / (1 + τ)) ^ (ν + 1))
      (c * (2 / (1 + τ')) ^ (ν + 1) * (-(ν + 1) / (1 + τ'))) τ' := by
    filter_upwards [eventually_legendreQHG_domain h] with τ' h'
    refine (((hasDerivAt_two_div_one_add h'.1).cpow_const h'.2.1).const_mul c).congr_deriv ?_
    rw [cpow_sub _ _ (div_ne_zero two_ne_zero h'.1), cpow_one]
    field_simp [h'.1]
  have hℓ : HasDerivAt (fun τ : ℂ => -(ν + 1) / (1 + τ)) ((ν + 1) / (1 + τ) ^ 2) τ := by
    refine ((hasDerivAt_const τ (-(ν + 1))).fun_div ((hasDerivAt_id' τ).const_add 1) h.1
      ).congr_deriv ?_
    ring
  have hp2 := TauCeti.hasDerivAt_deriv_of_eventually_hasDerivAt_mul hp hℓ
  -- The first and second derivatives of `φ`.
  have hφ : deriv (fun τ : ℂ => 2 / (1 + τ)) =ᶠ[𝓝 τ] fun τ => -2 / (1 + τ) ^ 2 :=
    (eventually_legendreQHG_domain h).mono fun τ' h' => (hasDerivAt_two_div_one_add h'.1).deriv
  have hφ2 : HasDerivAt (fun τ : ℂ => -2 / (1 + τ) ^ 2) (4 / (1 + τ) ^ 3) τ := by
    refine ((hasDerivAt_const τ (-2 : ℂ)).fun_div (((hasDerivAt_id' τ).const_add 1).fun_pow 2)
      (pow_ne_zero 2 h.1)).congr_deriv ?_
    field_simp [h.1]
    ring
  have hQ : legendreQHG ν = fun τ => c * (2 / (1 + τ)) ^ (ν + 1) *
      regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1)) (2 / (1 + τ)) := rfl
  rw [Function.iterate_succ_apply', Function.iterate_one, hQ,
    (hpa.hasDerivAt_deriv_mul_comp hφa hFa).deriv,
    (hpa.deriv_mul_comp_eventuallyEq hφa hFa).self_of_nhds]
  beta_reduce
  rw [hp2.deriv, hp.self_of_nhds.deriv, hφ.deriv_eq, hφ.self_of_nhds, hφ2.deriv]
  have hG := regularizedGaussHGFun_ode (ν + 1) (ν + 1) (2 * (ν + 1)) h.2.2
  rw [Function.iterate_succ_apply', Function.iterate_one] at hG
  set F := regularizedGaussHGFun (ν + 1) (ν + 1) (2 * (ν + 1))
  -- With the values of `F, F', F''` at `m = 2 / (1 + τ)` and of `m ^ (ν + 1)` as atoms, Legendre's
  -- operator is `-Γ(ν + 1)² / 2 · m ^ (ν + 2)` times Gauss's operator.
  generalize F (2 / (1 + τ)) = F₀ at hG ⊢
  generalize deriv F (2 / (1 + τ)) = F₁ at hG ⊢
  generalize deriv (deriv F) (2 / (1 + τ)) = F₂ at hG ⊢
  generalize (2 / (1 + τ)) ^ (ν + 1) = p
  linear_combination (norm := skip) (-c * p * (2 / (1 + τ))) * hG
  field_simp [h.1]
  ring

/-- At a real point `t > 1`, the point `2 / (1 + t)` lies in the slit unit disk. -/
private lemma legendreQHG_domain_ofReal (ht : 1 < t) :
    1 + (t : ℂ) ≠ 0 ∧ 2 / (1 + (t : ℂ)) ∈ slitPlane ∧ ‖2 / (1 + (t : ℂ))‖ < 1 := by
  have h2 : 2 / (1 + (t : ℂ)) = ((2 / (1 + t) : ℝ) : ℂ) := by push_cast; ring
  have hpos : 0 < 2 / (1 + t) := div_pos two_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : 1 + t ≠ 0)
  · rw [h2]
    exact ofReal_mem_slitPlane.2 hpos
  · rw [h2, norm_real, Real.norm_of_nonneg hpos.le]
    exact (div_lt_one (by linarith)).2 (by linarith)

private lemma analyticAt_legendreQHG_ofReal (ν : ℂ) (ht : 1 < t) :
    AnalyticAt ℂ (legendreQHG ν) t :=
  analyticAt_legendreQHG ν (legendreQHG_domain_ofReal ht)

private lemma legendreQ_eventuallyEq_legendreQHG (hν : -1 < ν.re) (ht : 1 < t) :
    legendreQ ν =ᶠ[𝓝 t] fun t' : ℝ => legendreQHG ν t' := by
  filter_upwards [lt_mem_nhds ht] with t' ht'
  rw [legendreQ_eq_regularizedGaussHGFun hν ht', legendreQHG]
  push_cast
  ring

/-- For `-1 < re ν`, the Legendre function `Q_ν` is smooth on `(1, ∞)`: it is the restriction of
a holomorphic function, its hypergeometric form. -/
theorem contDiffAt_legendreQ (n : WithTop ℕ∞) (hν : -1 < ν.re) (ht : 1 < t) :
    ContDiffAt ℝ n (legendreQ ν) t :=
  (((analyticAt_legendreQHG_ofReal ν ht).contDiffAt.restrict_scalars ℝ).comp t
    ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq
    (legendreQ_eventuallyEq_legendreQHG hν ht)

/-- **Legendre's equation** for `Q_ν` (DLMF 14.2.2 with `μ = 0`): for `-1 < re ν` and `t > 1`,
`(1 - t²) Q_ν''(t) - 2 t Q_ν'(t) + ν (ν + 1) Q_ν(t) = 0`. -/
theorem legendreQ_ode (hν : -1 < ν.re) (ht : 1 < t) :
    (1 - t ^ 2) * deriv^[2] (legendreQ ν) t - 2 * t * deriv (legendreQ ν) t +
      ν * (ν + 1) * legendreQ ν t = 0 := by
  -- On `(1, ∞)` the derivatives of `Q_ν` are those of its holomorphic hypergeometric form.
  have he := legendreQ_eventuallyEq_legendreQHG hν ht
  obtain ⟨h₁, h₂⟩ :=
    (analyticAt_legendreQHG_ofReal ν ht).hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
  rw [Function.iterate_succ_apply', Function.iterate_one, he.deriv.deriv_eq, he.deriv_eq,
    h₁.deriv, h₂.deriv, he.self_of_nhds]
  simpa using legendreQHG_ode ν (legendreQHG_domain_ofReal ht)

end LegendreEquation

/-! ### Uniform decay on half-lines -/

/-- **Uniform decay of `Q_ν` away from `t = 1`**: for `-1 < re ν` and `1 < t₀`,
`Q_ν(t) = O(t ^ (-(re ν + 1)))` uniformly on `[t₀, ∞)`. This strengthens
`Complex.isBigO_legendreQ_rpow_atTop` from a neighbourhood of `∞` to the whole half-line. -/
theorem isBigO_legendreQ_rpow_Ici {ν : ℂ} {t₀ : ℝ} (hν : -1 < ν.re) (ht₀ : 1 < t₀) :
    legendreQ ν =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-(ν.re + 1)) :=
  (isBigO_legendreQ_rpow_atTop hν).isBigO_principal_Ici_of_continuousOn
    (fun t ht ↦ (contDiffAt_legendreQ 0 hν (ht₀.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (by linarith [ht.out] : (0 : ℝ) < t).ne')).continuousWithinAt)
    fun t ht ↦ norm_ne_zero_iff.2 (Real.rpow_pos_of_pos (by linarith [ht.out]) _).ne'

end Complex
