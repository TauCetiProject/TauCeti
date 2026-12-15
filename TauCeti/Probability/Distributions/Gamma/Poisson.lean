/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Gamma mixtures of Poisson distributions

Mixing a Poisson rate against a Gamma law produces a negative-binomial distribution. More
precisely, a Gamma mixing law of shape `r` and rate `p / (1 - p)` gives the negative-binomial law
of shape `r` and success probability `p`.

The proof compares singleton masses. The Poisson mass contributes `exp (-x) * x ^ k / k!` to
the Gamma density, changing its rate from `p / (1 - p)` to `1 / (1 - p)` and its shape from `r`
to `r + k`. Euler's Gamma integral then gives exactly the negative-binomial mass.

The file also weights a Gamma law by the likelihood of independent Poisson counts of a common
rate: the result is an explicit multiple of the Gamma law with updated shape and rate. This is the
unnormalized posterior of the Gamma–Poisson model, and it feeds the Gamma–Poisson conjugate update.

## Main results

* `TauCeti.Probability.bind_gammaMeasure_poissonMeasure` — a Gamma mixture of Poisson laws is
  negative-binomial.
* `TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal` — the same identity with
  an arbitrary positive Gamma rate and a nonnegative multiplier of the Poisson rate.
* `TauCeti.Probability.mixedPoissonMeasure_map_toNNReal_gammaMeasure` — the same identity for the
  mixed Poisson law `TauCeti.Probability.mixedPoissonMeasure`, whose mixing measure lives on the
  rates `ℝ≥0`; the Gamma law is carried there by `Real.toNNReal`.
* `Real.gammaKernel_mul_exp_mul_pow_div_factorial` — the pointwise algebra it runs on: at every
  point, `c ^ r / Γ r * x ^ (r - 1) * exp (-(c * x))` times `exp (-x) * x ^ k / k !`
  collects into `c ^ r / (Γ r * k !) * (x ^ (r + k - 1) * exp (-((c + 1) * x)))`. The identity is
  algebraic — it carries no positivity hypotheses — and the mixture below supplies the
  probabilistic reading of its two sides.
* `TauCeti.Probability.withDensity_pi_poissonMeasure_singleton_gammaMeasure` — weighting a Gamma
  law by the probability of independent Poisson counts `k` of the common rate gives an explicit
  multiple of the Gamma law with shape shifted by `∑ i, k i` and rate by the number of counts.
  This is the unnormalized posterior of the Gamma–Poisson model.
* `Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial` — the pointwise identity behind the
  weighted Gamma law: a Gamma kernel times finitely many Poisson masses shifts its shape by the
  total count and its rate by the sum of the Poisson weights.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley
  (2005), ch. 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

namespace Probability


/-- Multiplying a Gamma kernel by finitely many Poisson masses shifts its shape by the total
count and its rate by the sum of the Poisson weights. The identity holds for arbitrary real
parameters at every point, without positivity or normalization assumptions. At the origin the two
sides agree: if every count is zero they coincide, and otherwise the left side vanishes, as does
the right, since either `0 ^ (r + ∑ k - 1) = 0` or `r` is a nonpositive integer, where
`Real.Gamma` vanishes. -/
theorem _root_.Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial {ι : Type*} [Fintype ι]
    (c r : ℝ) (p : ι → ℝ) (k : ι → ℕ) (x : ℝ) :
    c ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-(c * x)) *
        (∏ i, (Real.exp (-(p i * x)) * (p i * x) ^ k i / (k i).factorial)) =
      (c ^ r / Real.Gamma r * (∏ i, p i ^ k i) / (∏ i, ((k i).factorial : ℝ))) *
        (x ^ (r + ∑ i, (k i : ℝ) - 1) * Real.exp (-((c + ∑ i, p i) * x))) := by
  rcases eq_or_ne x 0 with rfl | hx
  · by_cases hk : ∀ i, k i = 0
    · simp [hk]
    · obtain ⟨i, hi⟩ := not_forall.mp hk
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      symm
      by_cases he : r + ∑ i, (k i : ℝ) - 1 = 0
      · have hn : 0 < ∑ i, k i :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, by omega⟩
        have hr : r = -((∑ i, k i - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn]
          push_cast at he ⊢
          linarith
        simp [hr, Real.Gamma_neg_nat_eq_zero]
      · simp [Real.zero_rpow he]
  -- Combine the powers at the shifted shape, using only that the point is nonzero.
  have hpow : x ^ (r - 1) * x ^ (∑ i, k i) = x ^ (r + ∑ i, (k i : ℝ) - 1) := by
    rw [← Real.rpow_add_natCast hx]
    congr 1
    push_cast
    ring
  -- The product of exponentials adds the Poisson rates to the Gamma rate.
  have hexp : Real.exp (-(c * x)) * (∏ i, Real.exp (-(p i * x))) =
      Real.exp (-((c + ∑ i, p i) * x)) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  -- Separate the finite products; ordinary ring normalization collects the constants.
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, mul_pow,
    Finset.prod_pow_eq_pow_sum]
  calc
    _ = (c ^ r / Real.Gamma r * (∏ i, p i ^ k i) / (∏ i, ((k i).factorial : ℝ))) *
        ((x ^ (r - 1) * x ^ (∑ i, k i)) *
          (Real.exp (-(c * x)) * (∏ i, Real.exp (-(p i * x))))) := by ring
    _ = _ := by rw [hpow, hexp]

/-- Collecting `c ^ r / Γ r * x ^ (r - 1) * exp (-(c * x))` against `exp (-x) * x ^ k / k !` at
every point: the two powers of `x` and the two exponentials each combine, leaving
`x ^ (r + k - 1) * exp (-((c + 1) * x))` under the constant `c ^ r / (Γ r * k !)`.

The identity is algebraic. Nothing here is assumed positive, so neither
side need be a probability density, and the surviving constant is `c ^ r / (Γ r * k !)` rather than
the `(c + 1) ^ (r + k) / Γ (r + k)` that would normalise the `x`-dependent factor into a gamma
kernel of shape `r + k` and rate `c + 1`. The gamma--Poisson mixture below instantiates the
identity pointwise at whatever rate its gamma law carries, and it is there that the two factors
are the densities their shapes suggest. -/
-- The factors are written out rather than as `gammaPDFReal` and `poissonPMFReal`: the former
-- carries an `if 0 ≤ x` guard that is not definitional at a bound variable, and the latter is
-- indexed by `ℝ≥0`, so either would cost the consumer a congruence step under its integral.
theorem _root_.Real.gammaKernel_mul_exp_mul_pow_div_factorial (c r : ℝ) (k : ℕ) (x : ℝ) :
    c ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-(c * x)) *
        (Real.exp (-x) * x ^ k / k.factorial) =
      c ^ r / (Real.Gamma r * k.factorial) *
        (x ^ (r + (k : ℝ) - 1) * Real.exp (-((c + 1) * x))) := by
  simpa [div_div] using
    (Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial c r (fun _ : Unit => 1)
      (fun _ => k) x)

private lemma integral_poissonMass_gammaMeasure {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    ∫ x, Real.exp (-x) * x ^ k / k.factorial ∂gammaMeasure r (p / (1 - p)) =
      negativeBinomialWeightReal r p k := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hrate : 0 < p / (1 - p) := div_pos hp h1mp
  have hshape : 0 < r + (k : ℝ) := by positivity
  have hcombined : p / (1 - p) + 1 = (1 - p)⁻¹ := by
    field_simp [h1mp.ne']
    ring
  -- Collect the Poisson mass with the Gamma density on its positive support.
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr hrate]
  -- In this real-valued specialization, scalar multiplication is ordinary multiplication.
  change (∫ x in Ioi 0,
    ((p / (1 - p)) ^ r / Real.Gamma r * x ^ (r - 1) *
      Real.exp (-(p / (1 - p) * x))) *
        (Real.exp (-x) * x ^ k / k.factorial)) = _
  have hcongr := fun x (_ : x ∈ Ioi (0 : ℝ)) =>
    Real.gammaKernel_mul_exp_mul_pow_div_factorial (p / (1 - p)) r k x
  -- Euler's Gamma integral evaluates the kernel with shifted shape `r + k`.
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hshape (by positivity : 0 < p / (1 - p) + 1),
    hcombined]
  -- Normalize the remaining constants to the defining negative-binomial mass.
  rw [negativeBinomialWeightReal_eq_gamma hr.ne' k]
  have hrpow_div : (p / (1 - p)) ^ r = p ^ r / (1 - p) ^ r := by
    exact Real.div_rpow hp.le h1mp.le r
  have hrpow_add : (1 / (1 - p)⁻¹) ^ (r + (k : ℝ)) =
      (1 - p) ^ r * (1 - p) ^ k := by
    rw [one_div, inv_inv, Real.rpow_add h1mp, Real.rpow_natCast]
  rw [hrpow_div, hrpow_add]
  have hGamma : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (1 - p) ^ r ≠ 0 := (Real.rpow_pos_of_pos h1mp r).ne'
  have hGammaArg : r + (k : ℝ) = (k : ℝ) + r := by ring
  rw [hGammaArg]
  field_simp
  exact (Real.rpow_eq_pow p r).symm

/-- **A Gamma mixture of Poisson laws is negative-binomial.**

If the Poisson rate is mixed according to the Gamma law of shape `r` and rate
`p / (1 - p)`, the resulting count law is negative-binomial with shape `r` and success
probability `p`. -/
@[simp]
theorem bind_gammaMeasure_poissonMeasure {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) :
    (gammaMeasure r (p / (1 - p))).bind
        (fun lam => poissonMeasure (Real.toNNReal lam)) =
      negativeBinomialMeasure r p := by
  have hrate : 0 < p / (1 - p) := div_pos hp (sub_pos.mpr hp1)
  have hkernelMeas : Measurable (fun lam : ℝ => poissonMeasure (Real.toNNReal lam)) := by
    fun_prop
  have hkernel : AEMeasurable (fun lam : ℝ => poissonMeasure (Real.toNNReal lam))
      (gammaMeasure r (p / (1 - p))) := hkernelMeas.aemeasurable
  let _ : IsProbabilityMeasure (gammaMeasure r (p / (1 - p))) :=
    isProbabilityMeasure_gammaMeasure hr hrate
  let _ : IsProbabilityMeasure
      ((gammaMeasure r (p / (1 - p))).bind
        (fun lam => poissonMeasure (Real.toNNReal lam))) :=
    isProbabilityMeasure_bind hkernel (ae_of_all _ fun _ => inferInstance)
  let _ : IsProbabilityMeasure (negativeBinomialMeasure r p) :=
    isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1.le
  refine MeasureTheory.ext_iff_measureReal_singleton.mpr fun k => ?_
  rw [negativeBinomialMeasure_real_singleton hr.le hp hp1.le, measureReal_def,
    Measure.bind_apply (measurableSet_singleton k) hkernel]
  have hmassMeas : AEMeasurable
      (fun lam : ℝ => poissonMeasure (Real.toNNReal lam) {k})
      (gammaMeasure r (p / (1 - p))) :=
    ((Measure.measurable_coe (measurableSet_singleton k)).comp hkernelMeas).aemeasurable
  rw [← integral_toReal hmassMeas (ae_of_all _ fun lam => measure_lt_top _ _)]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton]
  rw [integral_congr_ae (by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure r (p / (1 - p))] with lam hlam
    rw [Real.coe_toNNReal lam hlam.le])]
  exact integral_poissonMass_gammaMeasure hr hp hp1 k

/-- A Gamma mixture of Poisson laws with rates multiplied by a nonnegative weight is
negative-binomial. A zero weight gives success probability one and hence a Dirac law. -/
@[simp]
theorem bind_gammaMeasure_poissonMeasure_mul_toNNReal {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (a : ℝ≥0) :
    (gammaMeasure r c).bind (fun x => poissonMeasure (a * Real.toNNReal x)) =
      negativeBinomialMeasure r (c / (c + a)) := by
  let _ := isProbabilityMeasure_gammaMeasure hr hc
  by_cases ha : a = 0
  · subst a
    simp [Measure.bind_const, hc.ne', poissonMeasure_zero,
      negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hr.le]
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
  have hp : 0 < c / (c + a) := div_pos hc (by positivity)
  have hp1 : c / (c + a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hrate : c / (c + a) / (1 - c / (c + a)) = c / a := by
    field_simp [ha'.ne', (add_pos hc ha').ne']
    ring
  calc
    _ = ((gammaMeasure r c).map (fun x => (a : ℝ) * x)).bind
        (fun x => poissonMeasure (Real.toNNReal x)) := by
      rw [Measure.bind_map (by fun_prop) (by fun_prop)]
      simp only [Real.toNNReal_mul a.coe_nonneg, Real.toNNReal_coe]
    _ = _ := by
      rw [gammaMeasure_map_const_mul ha',
        ← hrate, bind_gammaMeasure_poissonMeasure hr hp hp1]

/-- **The Gamma-mixed Poisson law is negative-binomial**, stated for
`TauCeti.Probability.mixedPoissonMeasure`: the Gamma law of shape `r` and rate `p / (1 - p)`,
carried to the rates `ℝ≥0` by `Real.toNNReal`, mixes the Poisson laws into the negative-binomial
law of shape `r` and success probability `p`. -/
theorem mixedPoissonMeasure_map_toNNReal_gammaMeasure {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hp1 : p < 1) :
    mixedPoissonMeasure ((gammaMeasure r (p / (1 - p))).map Real.toNNReal) =
      negativeBinomialMeasure r p := by
  rw [mixedPoissonMeasure_def, Measure.bind_map (by fun_prop) (by fun_prop)]
  exact bind_gammaMeasure_poissonMeasure hr hp hp1

/-- **A Gamma law weighted by a Poisson likelihood.** Weighting the Gamma law of shape `a` and
rate `c` by the probability that independent Poisson counts of common rate `x`, indexed by a
finite type `ι`, take the values `k` gives a multiple of the Gamma law of shape `a + ∑ i, k i` and
rate `c + card ι`. The multiple, which is the integral of that probability against the Gamma law,
is `c ^ a * Γ(a + ∑ i, k i) / (Γ(a) * (c + card ι) ^ (a + ∑ i, k i) * ∏ i, (k i)!)`.

Only the updated shape and rate need to be positive. -/
theorem withDensity_pi_poissonMeasure_singleton_gammaMeasure {ι : Type*} [Fintype ι] {a c : ℝ}
    (k : ι → ℕ) (ha : 0 < a + ∑ i, (k i : ℝ)) (hc : 0 < c + Fintype.card ι) :
    (gammaMeasure a c).withDensity
        (fun x ↦ Measure.pi (fun _ : ι ↦ poissonMeasure x.toNNReal) {k}) =
      ENNReal.ofReal (c ^ a * Real.Gamma (a + ∑ i, (k i : ℝ)) /
          (Real.Gamma a * (c + Fintype.card ι) ^ (a + ∑ i, (k i : ℝ)) *
            ∏ i, ((k i).factorial : ℝ))) •
        gammaMeasure (a + ∑ i, (k i : ℝ)) (c + Fintype.card ι) := by
  -- The likelihood of `k` at the rate `x` is a product of Poisson masses.
  have hlik : (fun x : ℝ ↦ Measure.pi (fun _ : ι ↦ poissonMeasure x.toNNReal) {k}) =
      fun x ↦ ENNReal.ofReal
        (∏ i, (Real.exp (-(x.toNNReal : ℝ)) * (x.toNNReal : ℝ) ^ k i / (k i).factorial)) := by
    funext x
    rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
    simp only [poissonMeasure_singleton]
  rw [hlik, gammaMeasure_eq_withDensity_ofReal, gammaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (measurable_gammaPDFReal a c).ennreal_ofReal (by fun_prop),
    ← withDensity_smul _ (measurable_gammaPDFReal _ _).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_ge x 0 with hx | hx
  · simp [gammaPDFReal, not_le.2 hx]
  -- On the positive half-line the two densities differ by the stated constant.
  rw [Real.coe_toNNReal x hx, ← ENNReal.ofReal_mul' (by positivity),
    ← ENNReal.ofReal_mul' (gammaPDFReal_nonneg ha hc x), gammaPDFReal_of_nonneg hx,
    gammaPDFReal_of_nonneg hx]
  congr 1
  have h := Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial c a (fun _ ↦ 1) k x
  simp only [one_mul, one_pow, Finset.prod_const_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  rw [h]
  have := (Real.Gamma_pos_of_pos ha).ne'
  have := (Real.rpow_pos_of_pos hc (a + ∑ i, (k i : ℝ))).ne'
  field_simp

end Probability

end TauCeti
