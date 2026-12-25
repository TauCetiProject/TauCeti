/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.BackwardEquation
import TauCeti.Probability.OrnsteinUhlenbeck.Commutation
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# Nelson's hypercontractivity

Let `γ` be the standard Gaussian law on `EuclideanSpace ℝ ι` and `P_t` the Ornstein–Uhlenbeck
semigroup. For `t > 0` and `p > 1` the operator `P_t` is a contraction not only of `L^p(γ)`, but
from `L^p(γ)` to `L^q(γ)` for some exponents `q > p`:

  `‖P_t f‖_q ≤ ‖f‖_p` if `t ≥ 0`, `p ≥ 1` and `q - 1 ≤ e^(2t) (p - 1)`.

In positive dimension the exponent is the best possible
(`TauCeti.Probability.exists_eLpNorm_ouSemigroup_gt`).

The proof is Gross's. For a `C²` function `f` between two positive constants with bounded
derivatives, and `q (s) = 1 + e^(2s) (p - 1)`, the derivative of `log ‖P_s f‖_(q (s))` in `s` is, by
the backward equation, a combination of the entropy of `(P_s f)^(q (s))` and of
`∫ (P_s f)^(q (s) - 1) L P_s f dγ`. The logarithmic Sobolev inequality makes it nonpositive. A
smooth function `g` with compact support satisfies `|P_t g| ≤ P_t √(g² + ε²)`, and `√(g² + ε²)` is
such a function `f`; let `ε → 0`. Smooth functions with compact support are dense in `L^p(γ)`, and
Fatou's lemma gives the general case.

## Main statements

* `TauCeti.Probability.eLpNorm_ouSemigroup_le`: Nelson's hypercontractivity.
* `TauCeti.Probability.two_mul_entropy_rpow_le_integral_rpow_mul_ouGenerator`: the logarithmic
  Sobolev inequality for powers, `2 (q - 1) Ent (u ^ q) ≤ - q² ∫ u ^ (q - 1) L u dγ`, for `u ≥ 0`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, arXiv:2105.10386 (2021), Theorem 11.23.
* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 8.9 and Example 8.13.
* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

/-! ### The logarithmic Sobolev inequality for powers -/

section Static

variable {u : EuclideanSpace ℝ ι → ℝ} {a b K : ℝ} {k : ℕ}

/-- The product of a power of a function between two positive constants and an integrable function
is integrable. -/
private theorem integrable_rpow_mul {v : EuclideanSpace ℝ ι → ℝ} (hu : Continuous u) (ha : 0 < a)
    (hab : ∀ x, u x ∈ Icc a b) (hv : Integrable v γ) (r : ℝ) :
    Integrable (fun x ↦ u x ^ r * v x) γ := by
  refine hv.bdd_mul (c := max (a ^ r) (b ^ r))
    (hu.rpow_const fun x ↦ .inl (ha.trans_le (hab x).1).ne').aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha.trans_le (hab x).1).le _)]
  simpa using Real.rpow_le_max_mul_rpow ha zero_le_one (by simpa using (hab x).1)
    (by simpa using (hab x).2) r

/-- Powers of a function of polynomial growth with a positive lower bound have polynomial
growth. -/
private theorem exists_norm_rpow_le (ha : 0 < a) (hau : ∀ x, a ≤ u x)
    (hK : ∀ x, ‖u x‖ ≤ K * (1 + ‖x‖) ^ k) (r : ℝ) :
    ∃ (C : ℝ) (m : ℕ), ∀ x, ‖u x ^ r‖ ≤ C * (1 + ‖x‖) ^ m := by
  refine ⟨a ^ r + (1 + K) ^ ⌈r⌉₊, k * ⌈r⌉₊, fun x ↦ ?_⟩
  have hux : 0 < u x := ha.trans_le (hau x)
  have hx1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have hKx := hK x
  rw [Real.norm_of_nonneg hux.le] at hKx
  have hK0 : 0 ≤ K := by
    by_contra hK0
    nlinarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hux.le r), add_mul, pow_mul, ← mul_pow]
  rcases le_total r 0 with hr | hr
  · refine (Real.rpow_le_rpow_of_nonpos ha (hau x) hr).trans
      ((le_mul_of_one_le_right (Real.rpow_nonneg ha.le _) (one_le_pow₀ (n := ⌈r⌉₊) hx1)).trans ?_)
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc u x ^ r ≤ ((1 + K) * (1 + ‖x‖) ^ k) ^ r :=
          Real.rpow_le_rpow hux.le (by nlinarith) hr
      _ ≤ ((1 + K) * (1 + ‖x‖) ^ k) ^ (⌈r⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (Nat.le_ceil r)
      _ = _ := Real.rpow_natCast _ _

/-- For a continuous function `u` of polynomial growth with a positive lower bound, `u ^ q` and
`u ^ q log u` are integrable. -/
private theorem integrable_rpow_and_rpow_mul_log (hu : Continuous u) (ha : 0 < a)
    (hau : ∀ x, a ≤ u x) (hK : ∀ x, ‖u x‖ ≤ K * (1 + ‖x‖) ^ k) (q : ℝ) :
    Integrable (fun x ↦ u x ^ q) γ ∧ Integrable (fun x ↦ u x ^ q * Real.log (u x)) γ := by
  have hpos (x) : 0 < u x := ha.trans_le (hau x)
  have hcont : Continuous fun x ↦ u x ^ q := hu.rpow_const fun x ↦ .inl (hpos x).ne'
  obtain ⟨C, m, hC⟩ := exists_norm_rpow_le ha hau hK q
  have hlog (x) : ‖Real.log (u x)‖ ≤ (|Real.log a| + K) * (1 + ‖x‖) ^ k := by
    have hux := hK x
    rw [Real.norm_of_nonneg (hpos x).le] at hux
    have h := le_mul_of_one_le_right (abs_nonneg (Real.log a))
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)) : 1 ≤ (1 + ‖x‖) ^ k)
    rw [add_mul, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [Real.log_le_log ha (hau x), neg_abs_le (Real.log a), hpos x]
    · linarith [Real.log_le_self (hpos x).le, abs_nonneg (Real.log a)]
  exact ⟨IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow hcont.aestronglyMeasurable hC,
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      (hcont.mul (hu.log fun x ↦ (hpos x).ne')).aestronglyMeasurable
      (TauCeti.norm_mul_le_mul_one_add_norm_pow_add hC hlog)⟩

/-- The inequality `two_mul_entropy_rpow_le_integral_rpow_mul_ouGenerator` for functions with a
positive lower bound. -/
private theorem two_mul_entropy_rpow_le_of_pos {q : ℝ} (hq : 1 ≤ q) (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (fderiv ℝ u)) (ha : 0 < a) (hau : ∀ x, a ≤ u x)
    (hK : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K * (1 + ‖x‖) ^ k) :
    2 * (q - 1) * Measure.entropy γ (fun x ↦ u x ^ q) ≤
      -(q ^ 2 * ∫ x, u x ^ (q - 1) * ouGenerator u x ∂γ) := by
  have hpos (x) : 0 < u x := ha.trans_le (hau x)
  have hC1 : ContDiff ℝ 1 u := contDiff_one_iff_fderiv.2 ⟨hu, hu'.continuous⟩
  have hD := hu'.norm_fderiv_le_mul_one_add_norm_pow_succ hK
  have hu0 := hu.norm_le_mul_one_add_norm_pow_succ hD
  have hderiv (r : ℝ) (x) : HasFDerivAt (fun x ↦ u x ^ r) ((r * u x ^ (r - 1)) • fderiv ℝ u x) x :=
    (hu x).hasFDerivAt.rpow_const (.inl (hpos x).ne')
  obtain ⟨C₁, m₁, h₁⟩ := exists_norm_rpow_le ha hau hu0 (q - 2)
  obtain ⟨hint, hintlog⟩ := integrable_rpow_and_rpow_mul_log hu.continuous ha hau hu0 q
  have hLS := (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ ι)).entropy_rpow_le hC1 hpos
    (q := q)
    (IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      ((hu.continuous.rpow_const fun x ↦ .inl (hpos x).ne').mul
        ((hC1.continuous_fderiv one_ne_zero).norm.pow 2)).aestronglyMeasurable
      (TauCeti.norm_mul_le_mul_one_add_norm_pow_add h₁ (fun x ↦ by
        simpa only [norm_pow, norm_norm, mul_pow, ← pow_mul] using
          pow_le_pow_left₀ (norm_nonneg _) (hD x) 2)))
    hint hintlog
  -- Green's formula for `u ^ (q - 1)` and `u`.
  have h2 := integral_mul_ouGenerator (f := fun x ↦ u x ^ (q - 1)) (C₁ := |q - 1| * C₁ *
      (‖fderiv ℝ u 0‖ + K)) (m₁ := m₁ + (k + 1)) (fun x ↦ (hderiv _ x).differentiableAt)
    (fun x ↦ by
      rw [(hderiv _ x).fderiv, show q - 1 - 1 = q - 2 by ring, mul_smul, norm_smul, mul_assoc,
        mul_assoc, ← mul_assoc C₁]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [norm_smul]
      simpa only [norm_mul, norm_norm] using TauCeti.norm_mul_le_mul_one_add_norm_pow_add h₁
        (v := fun x ↦ ‖fderiv ℝ u x‖) (fun x ↦ (norm_norm _).trans_le (hD x)) x) hu' hK
  have h3 (x) : ⟪∇ (fun x ↦ u x ^ (q - 1)) x, ∇ u x⟫ =
      (q - 1) * (u x ^ (q - 2) * ‖fderiv ℝ u x‖ ^ 2) := by
    rw [gradient, (hderiv _ x).fderiv, map_smul, real_inner_smul_left, ← gradient,
      real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv, mul_assoc,
      show q - 1 - 1 = q - 2 by ring]
  simp_rw [h3, integral_const_mul] at h2
  rw [h2]
  linarith [mul_le_mul_of_nonneg_left hLS (by linarith : 0 ≤ 2 * (q - 1))]

/-- The function `u + ε` has the derivatives of `u` and a positive lower bound. -/
private theorem two_mul_entropy_rpow_add_const_le {q ε : ℝ} (hq : 1 ≤ q)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (fderiv ℝ u)) (hu0 : ∀ x, 0 ≤ u x)
    (hK : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K * (1 + ‖x‖) ^ k) (hε : 0 < ε) :
    2 * (q - 1) * Measure.entropy γ (fun x ↦ (u x + ε) ^ q) ≤
      -(q ^ 2 * ∫ x, (u x + ε) ^ (q - 1) * ouGenerator u x ∂γ) := by
  classical
  have hfd : fderiv ℝ (fun x ↦ u x + ε) = fderiv ℝ u := funext fun x ↦ fderiv_add_const ε
  have hL : ouGenerator (fun x ↦ u x + ε) = ouGenerator u := by
    ext x
    rw [ouGenerator_eq_sum, ouGenerator_eq_sum, hfd]
  rw [← hL]
  exact two_mul_entropy_rpow_le_of_pos hq (hu.add_const ε) (by rwa [hfd]) hε
    (fun x ↦ le_add_of_nonneg_left (hu0 x))
    (fun x ↦ by rw [← norm_fderiv_fderiv, hfd, norm_fderiv_fderiv]; exact hK x)

/-- **The logarithmic Sobolev inequality for powers.** For `q ≥ 1` and a nonnegative twice
differentiable function `u` whose second derivative grows at most polynomially, the entropy of
`u ^ q` under the standard Gaussian law `γ` satisfies
`2 (q - 1) Ent (u ^ q) ≤ - q² ∫ u ^ (q - 1) L u dγ`, where `L` is the Ornstein–Uhlenbeck
generator. -/
theorem two_mul_entropy_rpow_le_integral_rpow_mul_ouGenerator {q : ℝ} (hq : 1 ≤ q)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (fderiv ℝ u)) (hu0 : ∀ x, 0 ≤ u x)
    (hK : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K * (1 + ‖x‖) ^ k) :
    2 * (q - 1) * Measure.entropy γ (fun x ↦ u x ^ q) ≤
      -(q ^ 2 * ∫ x, u x ^ (q - 1) * ouGenerator u x ∂γ) := by
  have hfd : fderiv ℝ (fun x ↦ u x + 1) = fderiv ℝ u := funext fun x ↦ fderiv_add_const 1
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  -- Let `ε → 0` in the inequality for `u + ε`; both sides are dominated by the case `ε = 1`.
  have hD := hu'.norm_fderiv_le_mul_one_add_norm_pow_succ hK
  have h1 := (hu.add_const 1).norm_le_mul_one_add_norm_pow_succ (by rwa [hfd])
  have h1' (x) : 1 ≤ u x + 1 := le_add_of_nonneg_left (hu0 x)
  have hc (r : ℝ) (hr : 0 ≤ r) (ε : ℝ) : Continuous fun x ↦ (u x + ε) ^ r :=
    (hu.continuous.add_const ε).rpow_const fun _ ↦ .inr hr
  have hlim (r : ℝ) (hr : 0 ≤ r) (x) :
      Tendsto (fun ε ↦ (u x + ε) ^ r) (𝓝[>] 0) (𝓝 (u x ^ r)) := by
    have h : Continuous fun ε ↦ (u x + ε) ^ r := by fun_prop (disch := exact .inr hr)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨hint, hintlog⟩ :=
    integrable_rpow_and_rpow_mul_log (hu.add_const 1).continuous one_pos h1' h1 q
  obtain ⟨C, m, hC⟩ := exists_norm_rpow_le one_pos h1' h1 (q - 1)
  have hent := Measure.tendsto_entropy_of_dominated (μ := γ) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε x ↦ (u x + ε) ^ q) (fun x ↦ (u x + 1) ^ q)
    (.of_forall fun ε ↦ (hc q (by linarith) ε).aestronglyMeasurable)
    (hε.mono fun ε hε ↦ .of_forall fun x ↦ Real.rpow_nonneg (add_nonneg (hu0 x) hε.1.le) _)
    (hε.mono fun ε hε ↦ .of_forall fun x ↦ Real.rpow_le_rpow (add_nonneg (hu0 x) hε.1.le)
      (by linarith [hε.2]) (by linarith)) hint
    (by
      simp_rw [Real.log_rpow (zero_lt_one.trans_le (h1' _)), mul_left_comm]
      exact hintlog.const_mul q)
    (.of_forall (hlim q (by linarith)))
  have hgen := tendsto_integral_filter_of_dominated_convergence (μ := γ) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε x ↦ (u x + ε) ^ (q - 1) * ouGenerator u x)
    (fun x ↦ ‖(u x + 1) ^ (q - 1) * ouGenerator u x‖)
    (.of_forall fun ε ↦ (hc _ (sub_nonneg.2 hq) ε).aestronglyMeasurable.mul
      (measurable_ouGenerator u).aestronglyMeasurable)
    (hε.mono fun ε hε ↦ .of_forall fun x ↦ by
      have hx := add_nonneg (hu0 x) hε.1.le
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [h1' x]) _)]
      gcongr
      exact hε.2.le)
    (IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      ((hc _ (sub_nonneg.2 hq) 1).aestronglyMeasurable.mul
        (measurable_ouGenerator u).aestronglyMeasurable)
      (TauCeti.norm_mul_le_mul_one_add_norm_pow_add hC (norm_ouGenerator_le hD hK))).norm
    (.of_forall fun x ↦ (hlim _ (sub_nonneg.2 hq) x).mul_const _)
  exact le_of_tendsto_of_tendsto (hent.const_mul _) (hgen.const_mul _).neg
    (hε.mono fun ε hε ↦ two_mul_entropy_rpow_add_const_le hq hu hu' hu0 hK hε.1)

end Static

/-! ### The norms along the semigroup -/

/-- Nelson's exponent `q (s) = 1 + e^(2s) (p - 1)`. -/
private noncomputable def nelsonExponent (p s : ℝ) : ℝ := 1 + Real.exp (2 * s) * (p - 1)

/-- The integral `∫ (P_s f)^(q (s)) dγ`, with the integrand written as an exponential. -/
private noncomputable def powerFlow (p : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (nelsonExponent p s * Real.log (ouSemigroup s f x)) ∂γ

/-- The functions to which the differentiation in time is applied: `C²`, between two positive
constants, with bounded derivatives and bounded image under the generator. -/
private structure IsTest (f : EuclideanSpace ℝ ι → ℝ) (a b C : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  pos : 0 < a
  mem_Icc : ∀ x, f x ∈ Icc a b
  norm_fderiv_le : ∀ x, ‖fderiv ℝ f x‖ ≤ C
  norm_iteratedFDeriv_le : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C
  abs_ouGenerator_le : ∀ x, |ouGenerator f x| ≤ C

private theorem hasDerivAt_nelsonExponent (p s : ℝ) :
    HasDerivAt (nelsonExponent p) (2 * (nelsonExponent p s - 1)) s := by
  have h := ((((hasDerivAt_id s).const_mul 2).exp).mul_const (p - 1)).const_add 1
  refine h.congr_deriv ?_
  simp only [nelsonExponent, id]
  ring

private theorem one_le_nelsonExponent {p : ℝ} (hp : 1 ≤ p) (s : ℝ) : 1 ≤ nelsonExponent p s :=
  le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hp))

private theorem nelsonExponent_mono {p : ℝ} (hp : 1 ≤ p) : Monotone (nelsonExponent p) :=
  fun s t hst ↦ by
    have := sub_nonneg.2 hp
    simp only [nelsonExponent]
    gcongr

section Test

variable {f : EuclideanSpace ℝ ι → ℝ} {a b C p : ℝ}

private theorem IsTest.differentiable (hf : IsTest f a b C) : Differentiable ℝ f :=
  hf.contDiff.differentiable two_ne_zero

private theorem IsTest.differentiable_fderiv (hf : IsTest f a b C) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.contDiff.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero

private theorem IsTest.ouSemigroup_mem_Icc (hf : IsTest f a b C) (s : ℝ) (x : EuclideanSpace ℝ ι) :
    ouSemigroup s f x ∈ Icc a b :=
  TauCeti.Probability.ouSemigroup_mem_Icc hf.contDiff.continuous.aemeasurable hf.mem_Icc

private theorem IsTest.abs_ouSemigroup_ouGenerator_le (hf : IsTest f a b C)
    (s : ℝ) (x : EuclideanSpace ℝ ι) :
    |ouSemigroup s (ouGenerator f) x| ≤ C := by
  rw [ouSemigroup_def]
  simpa using norm_integral_le_of_norm_le_const (μ := ouKernel s x)
    (f := ouGenerator f) (ae_of_all _ hf.abs_ouGenerator_le)

private theorem IsTest.stronglyMeasurable_ouSemigroup_ouGenerator (hf : IsTest f a b C) (s : ℝ) :
    StronglyMeasurable (ouSemigroup s (ouGenerator f)) := by
  rw [funext (ouSemigroup_def s (ouGenerator f))]
  exact hf.contDiff.continuous_ouGenerator.stronglyMeasurable.integral_kernel

private theorem IsTest.continuous_ouSemigroup (hf : IsTest f a b C) (s : ℝ) :
    Continuous (ouSemigroup s f) :=
  (differentiable_ouSemigroup hf.differentiable (m := 0) (C := C)
    (fun x ↦ by simpa using hf.norm_fderiv_le x) s).continuous

private theorem IsTest.ouSemigroup_pos (hf : IsTest f a b C) (s : ℝ) (x : EuclideanSpace ℝ ι) :
    0 < ouSemigroup s f x :=
  hf.pos.trans_le (hf.ouSemigroup_mem_Icc s x).1

private theorem IsTest.abs_log_ouSemigroup_le (hf : IsTest f a b C)
    (s : ℝ) (x : EuclideanSpace ℝ ι) :
    |Real.log (ouSemigroup s f x)| ≤ max |Real.log a| |Real.log b| :=
  abs_le_max_abs_abs (Real.log_le_log hf.pos (hf.ouSemigroup_mem_Icc s x).1)
    (Real.log_le_log (hf.ouSemigroup_pos s x) (hf.ouSemigroup_mem_Icc s x).2)

private theorem IsTest.continuous_potential (hf : IsTest f a b C) (s : ℝ) :
    Continuous fun x ↦ nelsonExponent p s * Real.log (ouSemigroup s f x) :=
  continuous_const.mul ((hf.continuous_ouSemigroup s).log fun x ↦ (hf.ouSemigroup_pos s x).ne')

private theorem IsTest.norm_exp_potential_le (hf : IsTest f a b C)
    (hp : 1 ≤ p) {s T : ℝ} (hs : s ≤ T)
    (x : EuclideanSpace ℝ ι) :
    ‖Real.exp (nelsonExponent p s * Real.log (ouSemigroup s f x))‖ ≤
      Real.exp (nelsonExponent p T * max |Real.log a| |Real.log b|) := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  have h := one_le_nelsonExponent hp s
  rw [abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul (nelsonExponent_mono hp hs) (hf.abs_log_ouSemigroup_le s x) (abs_nonneg _)
    (by linarith [one_le_nelsonExponent hp T])

private theorem IsTest.integrable_exp_potential (hf : IsTest f a b C) (hp : 1 ≤ p) (s : ℝ) :
    Integrable (fun x ↦ Real.exp (nelsonExponent p s * Real.log (ouSemigroup s f x))) γ :=
  .of_bound (hf.continuous_potential s).rexp.aestronglyMeasurable _
    (ae_of_all _ (hf.norm_exp_potential_le hp le_rfl))

private theorem IsTest.powerFlow_pos (hf : IsTest f a b C) (hp : 1 ≤ p) (s : ℝ) :
    0 < powerFlow p f s :=
  integral_exp_pos (hf.integrable_exp_potential hp s)

private theorem IsTest.continuous_powerFlow (hf : IsTest f a b C) (hp : 1 ≤ p) :
    Continuous (powerFlow p f) :=
  continuous_iff_continuousAt.2 fun s₀ ↦ by
  refine continuousAt_of_dominated
    (.of_forall fun s ↦ (hf.integrable_exp_potential hp s).aestronglyMeasurable) ?_
    (integrable_const (Real.exp (nelsonExponent p (s₀ + 1) * max |Real.log a| |Real.log b|)))
    (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [Iio_mem_nhds (lt_add_one s₀)] with s hs using
      ae_of_all _ (hf.norm_exp_potential_le hp hs.le)
  · have h : Continuous fun s ↦ ouSemigroup s f x :=
      continuous_ouSemigroup_apply hf.contDiff.continuous (k := 0) (D := max |a| |b|)
        (fun y ↦ by simpa using abs_le_max_abs_abs (hf.mem_Icc y).1 (hf.mem_Icc y).2) x
    have hq : Continuous (nelsonExponent p) := by unfold nelsonExponent; fun_prop
    exact (hq.mul (h.log fun s ↦ (hf.ouSemigroup_pos s x).ne')).rexp.continuousAt

/-- Differentiation of `∫ (P_s f)^(q (s)) dγ` under the integral sign. -/
private theorem IsTest.hasDerivAt_powerFlow (hf : IsTest f a b C)
    (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (powerFlow p f)
      (∫ x, Real.exp (nelsonExponent p s * Real.log (ouSemigroup s f x)) *
        (2 * (nelsonExponent p s - 1) * Real.log (ouSemigroup s f x) + nelsonExponent p s *
          (ouSemigroup s (ouGenerator f) x / ouSemigroup s f x)) ∂γ) s := by
  set K := max |Real.log a| |Real.log b|
  set Q := nelsonExponent p (s + 1)
  have hQ : 1 ≤ Q := one_le_nelsonExponent hp _
  have hG {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ ι) :
      HasDerivAt (fun r ↦ nelsonExponent p r * Real.log (ouSemigroup r f x))
        (2 * (nelsonExponent p r - 1) * Real.log (ouSemigroup r f x) + nelsonExponent p r *
          (ouSemigroup r (ouGenerator f) x / ouSemigroup r f x)) r :=
    (hasDerivAt_nelsonExponent p r).mul ((hasDerivAt_ouSemigroup hf.contDiff (C := C) (m := 0)
      (fun x ↦ by simpa using hf.norm_iteratedFDeriv_le x) hr x).log (hf.ouSemigroup_pos r x).ne')
  have hd := fun x (r : ℝ) (hr : r ∈ Ioo 0 (s + 1)) ↦ (hG hr.1 x).exp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 (s + 1))
    (bound := fun _ ↦ Real.exp (Q * K) * (2 * (Q - 1) * K + Q * (C / a)))
    (Ioo_mem_nhds hs (lt_add_one s))
    (.of_forall fun r ↦ (hf.integrable_exp_potential hp r).aestronglyMeasurable)
    (hf.integrable_exp_potential hp s) ?_ (ae_of_all _ fun x r hr ↦ ?_)
    (integrable_const _) (ae_of_all _ fun x r hr ↦ hd x r hr)).2
  · have hu := hf.continuous_ouSemigroup s
    have hu0 (x) := (hf.ouSemigroup_pos s x).ne'
    have hL := hf.stronglyMeasurable_ouSemigroup_ouGenerator s
    exact ((hf.continuous_potential s).rexp.stronglyMeasurable.mul
      ((continuous_const.mul (hu.log hu0)).stronglyMeasurable.add
        ((hL.div hu.stronglyMeasurable).const_mul _))).aestronglyMeasurable
  · have hq := one_le_nelsonExponent hp r
    have hqQ : nelsonExponent p r ≤ Q := nelsonExponent_mono hp hr.2.le
    have hu := hf.ouSemigroup_mem_Icc r x
    have hu0 := hf.ouSemigroup_pos r x
    have ha := hf.pos
    have hC : 0 ≤ C := (norm_nonneg _).trans (hf.norm_fderiv_le x)
    rw [norm_mul]
    refine mul_le_mul (hf.norm_exp_potential_le hp hr.2.le x) ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) (hf.abs_log_ouSemigroup_le r x) (norm_nonneg _) (by linarith)
    · rw [norm_mul, Real.norm_of_nonneg (by linarith), norm_div, Real.norm_of_nonneg hu0.le]
      refine mul_le_mul hqQ ?_ (by positivity) (by linarith)
      exact div_le_div₀ hC (hf.abs_ouSemigroup_ouGenerator_le r x) ha hu.1

/-- A factor `exp r` with `r ≤ 0` does not increase the norm. The space is a variable, because the
instance search for the space of bilinear forms, where this is used, does not succeed. -/
private theorem norm_exp_smul_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℝ}
    (hr : r ≤ 0) (v : G) : ‖Real.exp r • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hr)

/-- The logarithmic Sobolev inequality for powers of `P_s f`. -/
private theorem IsTest.two_mul_entropy_rpow_ouSemigroup_le (hf : IsTest f a b C) {q s : ℝ}
    (hq : 1 ≤ q) (hs : 0 ≤ s) :
    2 * (q - 1) * Measure.entropy γ (fun x ↦ ouSemigroup s f x ^ q) ≤
      -(q ^ 2 * ∫ x, ouSemigroup s f x ^ (q - 1) * ouSemigroup s (ouGenerator f) x ∂γ) := by
  have hf1 (x) : ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ 0 := by simpa using hf.norm_fderiv_le x
  have hf2 (x) : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ 0 := by
    simpa using hf.norm_iteratedFDeriv_le x
  have hD2 := hasFDerivAt_fderiv_ouSemigroup hf.differentiable hf.differentiable_fderiv hf2 s
  simp_rw [← ouGenerator_ouSemigroup hf.differentiable hf.differentiable_fderiv hf2 hs]
  refine two_mul_entropy_rpow_le_integral_rpow_mul_ouGenerator hq (K := C) (k := 0)
    (differentiable_ouSemigroup hf.differentiable hf1 s) (fun x ↦ (hD2 x).differentiableAt)
    (fun x ↦ (hf.ouSemigroup_pos s x).le) fun x ↦ ?_
  have hbound : ‖∫ y, fderiv ℝ (fderiv ℝ f) y ∂ouKernel s x‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := ouKernel s x)
      (f := fderiv ℝ (fderiv ℝ f)) (C := C)
      (ae_of_all _ fun y ↦ (norm_fderiv_fderiv f y).trans_le (hf.norm_iteratedFDeriv_le y))
  rw [← norm_fderiv_fderiv, (hD2 x).fderiv, pow_zero, mul_one]
  exact (norm_exp_smul_le (G := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (by linarith) _).trans hbound

/-- The logarithmic Sobolev inequality bounds the derivative of `∫ (P_s f)^(q (s)) dγ`. -/
private theorem IsTest.nelsonExponent_mul_integral_le (hf : IsTest f a b C) (hp : 1 ≤ p) {s : ℝ}
    (hs : 0 ≤ s) :
    nelsonExponent p s * ∫ x, Real.exp (nelsonExponent p s * Real.log (ouSemigroup s f x)) *
        (2 * (nelsonExponent p s - 1) * Real.log (ouSemigroup s f x) + nelsonExponent p s *
          (ouSemigroup s (ouGenerator f) x / ouSemigroup s f x)) ∂γ ≤
      2 * (nelsonExponent p s - 1) * (powerFlow p f s * Real.log (powerFlow p f s)) := by
  have hq := one_le_nelsonExponent hp s
  have hpow (x) : Real.exp (nelsonExponent p s * Real.log (ouSemigroup s f x)) =
      ouSemigroup s f x ^ nelsonExponent p s := by
    rw [Real.rpow_def_of_pos (hf.ouSemigroup_pos s x), mul_comm]
  simp only [powerFlow, hpow]
  set q := nelsonExponent p s
  set u := ouSemigroup s f
  have hupos (x) : 0 < u x := hf.ouSemigroup_pos s x
  have hst := hf.two_mul_entropy_rpow_ouSemigroup_le hq hs
  have hlog : Integrable (fun x ↦ Real.log (u x)) γ :=
    .of_bound ((hf.continuous_ouSemigroup s).log fun x ↦ (hupos x).ne').aestronglyMeasurable _
      (ae_of_all _ (hf.abs_log_ouSemigroup_le s))
  have hLi : Integrable (ouSemigroup s (ouGenerator f)) γ :=
    .of_bound (hf.stronglyMeasurable_ouSemigroup_ouGenerator s).aestronglyMeasurable C
      (ae_of_all _ (hf.abs_ouSemigroup_ouGenerator_le s))
  have hi (r : ℝ) {v : EuclideanSpace ℝ ι → ℝ} (hv : Integrable v γ) :
      Integrable (fun x ↦ u x ^ r * v x) γ :=
    integrable_rpow_mul (hf.continuous_ouSemigroup s) hf.pos (hf.ouSemigroup_mem_Icc s) hv r
  have hsplit : q * ∫ x, u x ^ q * (2 * (q - 1) * Real.log (u x) + q *
      (ouSemigroup s (ouGenerator f) x / u x)) ∂γ =
      2 * (q - 1) * ∫ x, u x ^ q * Real.log (u x ^ q) ∂γ +
        q ^ 2 * ∫ x, u x ^ (q - 1) * ouSemigroup s (ouGenerator f) x ∂γ := by
    simp only [Real.log_rpow (hupos _)]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi q (hlog.const_mul q)).const_mul _) ((hi (q - 1) hLi).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Real.rpow_sub_one (hupos x).ne']
    ring
  rw [hsplit]
  rw [Measure.entropy_def] at hst
  linarith

/-- Nelson's inequality for test functions, in terms of integrals:
`log ∫ (P_t f)^(q (t)) dγ / q (t)` does not increase with `t`. -/
private theorem IsTest.log_powerFlow_div_le (hf : IsTest f a b C) (hp : 1 ≤ p) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.log (powerFlow p f t) / nelsonExponent p t ≤
      Real.log (powerFlow p f 0) / nelsonExponent p 0 := by
  have hq (s) : 0 < nelsonExponent p s := zero_lt_one.trans_le (one_le_nelsonExponent hp s)
  have hd {s : ℝ} (hs : 0 < s) := ((hf.hasDerivAt_powerFlow hp hs).log
    (hf.powerFlow_pos hp s).ne').div (hasDerivAt_nelsonExponent p s) (hq s).ne'
  have hanti : AntitoneOn (fun s ↦ Real.log (powerFlow p f s) / nelsonExponent p s) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (((hf.continuous_powerFlow hp).log fun s ↦ (hf.powerFlow_pos hp s).ne').div
        (continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_nelsonExponent p s).continuousAt)
        fun s ↦ (hq s).ne').continuousOn
    · rw [interior_Ici]
      exact fun s hs ↦ (hd hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      refine ((hd hs).deriv.trans_le ?_ :)
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (sq_nonneg _)
      rw [div_mul_eq_mul_div, div_le_iff₀ (hf.powerFlow_pos hp s)]
      linarith [hf.nelsonExponent_mul_integral_le hp (le_of_lt hs)]
  exact hanti self_mem_Ici ht ht

end Test

/-! ### Nelson's theorem -/

/-- The `L^q` norm of a continuous function between two positive constants, with the integrand
written as an exponential. -/
private theorem eLpNorm_eq_ofReal_exp_log_div {u : EuclideanSpace ℝ ι → ℝ} (hu : Continuous u)
    {a b : ℝ} (ha : 0 < a) (hab : ∀ x, u x ∈ Icc a b) {q : ℝ} (hq : 0 < q) :
    eLpNorm u (ENNReal.ofReal q) γ =
      ENNReal.ofReal (Real.exp (Real.log (∫ x, Real.exp (q * Real.log (u x)) ∂γ) / q)) := by
  have hpos (x) : 0 < u x := ha.trans_le (hab x).1
  have h (x) : ‖u x‖ ^ q = Real.exp (q * Real.log (u x)) := by
    rw [Real.norm_of_nonneg (hpos x).le, Real.rpow_def_of_pos (hpos x), mul_comm]
  have hi : 0 < ∫ x, Real.exp (q * Real.log (u x)) ∂γ := by
    refine integral_exp_pos (.congr (integrable_rpow_mul hu ha hab (integrable_const 1) q)
      (ae_of_all _ fun x ↦ ?_))
    simp only [← h, mul_one, Real.norm_of_nonneg (hpos x).le]
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simpa using hq) ENNReal.ofReal_ne_top
    (.of_bound hu.aestronglyMeasurable b (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hpos x).le]; exact (hab x).2)), ENNReal.toReal_ofReal hq.le]
  simp_rw [h]
  rw [Real.rpow_def_of_pos hi, div_eq_mul_inv]

private theorem IsTest.eLpNorm_ouSemigroup_le {f : EuclideanSpace ℝ ι → ℝ} {a b C p : ℝ}
    (hf : IsTest f a b C) (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (ouSemigroup t f) (ENNReal.ofReal (nelsonExponent p t)) γ ≤
      eLpNorm f (ENNReal.ofReal p) γ := by
  have h0 : nelsonExponent p 0 = p := by simp [nelsonExponent]
  rw [eLpNorm_eq_ofReal_exp_log_div (hf.continuous_ouSemigroup t) hf.pos (hf.ouSemigroup_mem_Icc t)
      (zero_lt_one.trans_le (one_le_nelsonExponent hp t)),
    eLpNorm_eq_ofReal_exp_log_div hf.contDiff.continuous hf.pos hf.mem_Icc
      (zero_lt_one.trans_le hp)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  simpa [powerFlow, h0] using hf.log_powerFlow_div_le hp ht

/-- A `C²` function that is at least `ε > 0` and equal to `ε` outside a compact set is a test
function. -/
private theorem exists_isTest {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ}
    (hε : 0 < ε) (hle : ∀ x, ε ≤ f x) (hfc : HasCompactSupport fun x ↦ f x - ε) :
    ∃ b C, IsTest f ε b C := by
  -- `f - ε` has compact support and the derivatives of `f`.
  have hD : fderiv ℝ (fun x ↦ f x - ε) = fderiv ℝ f := funext fun x ↦ fderiv_sub_const ε
  have hDc : HasCompactSupport (fderiv ℝ f) := by
    rw [← hD]
    exact hfc.fderiv ℝ
  have hD2c : HasCompactSupport (iteratedFDeriv ℝ 2 f) := .intro hDc fun x hx ↦ by
    rw [← norm_eq_zero, ← norm_fderiv_fderiv, fderiv_of_notMem_tsupport ℝ hx]
    exact norm_zero (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
  have hLc : HasCompactSupport (ouGenerator f) := by
    classical
    refine .intro hDc fun x hx ↦ ?_
    rw [ouGenerator_eq_sum, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
    simp
  obtain ⟨b, hb⟩ := hfc.exists_bound_of_continuous (hf.continuous.sub continuous_const)
  obtain ⟨C₁, hC₁⟩ := hDc.exists_bound_of_continuous (hf.continuous_fderiv two_ne_zero)
  obtain ⟨C₂, hC₂⟩ := hD2c.exists_bound_of_continuous (hf.continuous_iteratedFDeriv le_rfl)
  obtain ⟨C₃, hC₃⟩ := hLc.exists_bound_of_continuous hf.continuous_ouGenerator
  refine ⟨ε + b, max C₁ (max C₂ C₃), hf, hε, fun x ↦ ⟨hle x, ?_⟩, fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · linarith [(Real.le_norm_self _).trans (hb x)]
  · exact (hC₁ x).trans (le_max_left _ _)
  · exact (hC₂ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₃ x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Nelson's inequality for smooth functions with compact support, from the one for
`√(g² + ε²)`. -/
private theorem eLpNorm_ouSemigroup_le_of_hasCompactSupport {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (ouSemigroup t g) (ENNReal.ofReal (nelsonExponent p t)) γ ≤
      eLpNorm g (ENNReal.ofReal p) γ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := hε
  -- The function `√(g² + ε²)` is the constant `ε` outside the support of `g`.
  obtain ⟨b, C, hf⟩ := exists_isTest (f := fun x ↦ √(g x ^ 2 + (ε : ℝ) ^ 2))
    (((hg.pow 2).add contDiff_const).sqrt fun x ↦ (by positivity)) hε'
    (fun x ↦ Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
    (hgc.comp_left (g := fun y : ℝ ↦ √(y ^ 2 + (ε : ℝ) ^ 2) - ε) (by simp [Real.sqrt_sq hε'.le]))
  have hgf (x) : ‖g x‖ ≤ √(g x ^ 2 + (ε : ℝ) ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hfg (x) : √(g x ^ 2 + (ε : ℝ) ^ 2) ≤ |g x| + ε := by
    simpa only [sq_abs, sub_le_iff_le_add] using
      (Real.sqrt_sq_add_sq_sub_mem_Icc (abs_nonneg (g x)) hε'.le).2
  calc eLpNorm (ouSemigroup t g) (ENNReal.ofReal (nelsonExponent p t)) γ
      ≤ eLpNorm (ouSemigroup t fun x ↦ √(g x ^ 2 + (ε : ℝ) ^ 2))
          (ENNReal.ofReal (nelsonExponent p t)) γ := by
        refine eLpNorm_mono_real ?_ fun x ↦ ?_
        · rw [funext (ouSemigroup_def t g)]
          exact hg.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
        · rw [ouSemigroup_def, ouSemigroup_def]
          exact norm_integral_le_of_norm_le (.of_mem_Icc _ _ hf.contDiff.continuous.aemeasurable
            (ae_of_all _ hf.mem_Icc)) (ae_of_all _ hgf)
    _ ≤ eLpNorm (fun x ↦ √(g x ^ 2 + (ε : ℝ) ^ 2)) (ENNReal.ofReal p) γ :=
        hf.eLpNorm_ouSemigroup_le hp ht
    _ ≤ eLpNorm ((fun x ↦ |g x|) + fun _ ↦ (ε : ℝ)) (ENNReal.ofReal p) γ :=
        eLpNorm_mono_real hf.contDiff.continuous.aestronglyMeasurable fun x ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact hfg x
    _ ≤ eLpNorm (fun x ↦ |g x|) (ENNReal.ofReal p) γ +
          eLpNorm (fun _ ↦ (ε : ℝ)) (ENNReal.ofReal p) γ :=
        eLpNorm_add_le (by simpa using hp)
    _ ≤ eLpNorm g (ENNReal.ofReal p) γ + ε := by
        refine add_le_add (eLpNorm_norm g hg.continuous.aestronglyMeasurable).le ?_
        rw [eLpNorm_const _ (by simpa using zero_lt_one.trans_le hp) (NeZero.ne _)]
        simp

/-- Nelson's inequality for the exponent `1 + e^(2t) (p - 1)` and `f ∈ L^p(γ)`, by density of the
smooth functions with compact support and Fatou's lemma. -/
private theorem eLpNorm_ouSemigroup_le_of_memLp {f : EuclideanSpace ℝ ι → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) γ) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (ouSemigroup t f) (ENNReal.ofReal (nelsonExponent p t)) γ ≤
      eLpNorm f (ENNReal.ofReal p) γ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  choose g hgc hg hgf using fun n : ℕ ↦
    hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp1 (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have hε : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hgL (n) : MemLp (g n) (ENNReal.ofReal p) γ :=
    (hg n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hae {h : EuclideanSpace ℝ ι → ℝ} (hh : MemLp h (ENNReal.ofReal p) γ) :
      ∀ᵐ x ∂γ, Integrable h (ouKernel t x) :=
    Measure.ae_integrable_of_integrable_comp (κ := ouKernel t) <| by
      rw [Kernel.Invariant.def (invariant_ouKernel ht)]
      exact hh.integrable hp1
  -- `P_t gₙ → P_t f` in `L^p`, so almost everywhere along a subsequence.
  have hlim : Tendsto (fun n ↦ eLpNorm (ouSemigroup t (g n) - ouSemigroup t f)
      (ENNReal.ofReal p) γ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ ↦ zero_le)
      fun n ↦ ?_
    calc _ = eLpNorm (ouSemigroup t (f - g n)) (ENNReal.ofReal p) γ := by
          rw [eLpNorm_sub_comm]
          refine eLpNorm_congr_ae ?_
          filter_upwards [hae hf, hae (hgL n)] with x h1 h2
          exact (ouSemigroup_sub h1 h2).symm
      _ ≤ _ := (eLpNorm_ouSemigroup_le_eLpNorm ht _ hp1).trans (hgf n)
  obtain ⟨φ, hφ, hφlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (zero_lt_one.trans_le hp1).ne' hlim).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (memLp_ouSemigroup ht hp1 (hgL (φ n))).aestronglyMeasurable) _
    (memLp_ouSemigroup ht hp1 hf).aestronglyMeasurable hφlim).trans ?_
  have hbound (n) : eLpNorm (ouSemigroup t (g (φ n))) (ENNReal.ofReal (nelsonExponent p t)) γ ≤
      eLpNorm f (ENNReal.ofReal p) γ + ENNReal.ofReal (1 / ((φ n : ℝ) + 1)) := by
    refine (eLpNorm_ouSemigroup_le_of_hasCompactSupport ((hg _).of_le (by simp)) (hgc _) hp
      ht).trans ?_
    calc eLpNorm (g (φ n)) (ENNReal.ofReal p) γ
        = eLpNorm (f - (f - g (φ n))) (ENNReal.ofReal p) γ := by rw [sub_sub_cancel]
      _ ≤ _ := (eLpNorm_sub_le hp1).trans (by gcongr; exact hgf _)
  refine (liminf_le_liminf (.of_forall hbound)).trans (Tendsto.liminf_eq ?_).le
  simpa using tendsto_const_nhds.add (hε.comp hφ.tendsto_atTop)

/-- **Nelson's hypercontractivity.** Let `γ` be the standard Gaussian law and `P_t` the
Ornstein–Uhlenbeck semigroup. If `t ≥ 0`, `p ≥ 1` and `q - 1 ≤ e^(2t) (p - 1)`, then
`‖P_t f‖_q ≤ ‖f‖_p` for the norms of `L^q(γ)` and `L^p(γ)`. -/
theorem eLpNorm_ouSemigroup_le {t : ℝ} (ht : 0 ≤ t) {p q : ℝ} (hp : 1 ≤ p)
    (hpq : q - 1 ≤ Real.exp (2 * t) * (p - 1)) (f : EuclideanSpace ℝ ι → ℝ) :
    eLpNorm (ouSemigroup t f) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) γ) ∞ with h | h
  · exact h ▸ le_top
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using zero_lt_one.trans_le hp
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal ?_)).trans
    (eLpNorm_ouSemigroup_le_of_memLp hp ((memLp_iff_eLpNorm_of_ne_zero hp0).2 h.lt_top) ht)
  rw [nelsonExponent]
  linarith

end TauCeti.Probability
