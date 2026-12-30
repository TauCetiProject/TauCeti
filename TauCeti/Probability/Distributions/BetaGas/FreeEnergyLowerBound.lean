/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.ConditionalProbability
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Diagonal
import TauCeti.MeasureTheory.Integral.TruncatedMoment
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Moments.Basic

/-!
# A lower bound for the beta-gas free energy

For `N` particles the beta-gas weight is `w(x) = exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
Comparing the total weight `∫⁻ w` with the product law `μ^⊗N` of a probability measure
`μ ≤ c • volume`, for a finite constant `c`, gives Gibbs' lower bound

`∫⁻ w ≥ c⁻ᴺ ∫⁻ w d(μ^⊗N) ≥ c⁻ᴺ exp (∫ log w d(μ^⊗N))`,

the second step being Jensen's inequality for the exponential. When `w` is integrable, `∫⁻ w` is
the partition function `Z_N`. Since distinct coordinates of
`μ^⊗N` are independent with law `μ`, the mean of `log w` is
`-(β / 2) (N² ∫ V dμ - N (N - 1) ∫∫ log |x - y| dμ dμ)` once `V` and the pair logarithm are
integrable. Dividing by `N²`,

`liminf N⁻² log ∫⁻ w ≥ -(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`,

and the same bound for `liminf N⁻² log Z_N` when the weights are eventually integrable. The
right side is `-(β / 2) E_V(μ)` for the weighted logarithmic energy `E_V`; it agrees with
`TauCeti.Probability.logarithmicEnergy V μ` when the kernel `logarithmicEnergyKernel V` is bounded
below by a real constant (`TauCeti.Probability.logarithmicEnergy_eq_integral_sub`). No
configurations near `μ` are constructed: the product law of `μ` plays their role.

Gibbs' bound holds on every set `A` of configurations of positive probability `p` under the
product law `P = μ^⊗N`: Jensen's inequality for the conditional law `P[· | A]` gives
`∫_A w ≥ c⁻ᴺ p exp (p⁻¹ ∫_A log w dP)`. If sets `A_N` have probability tending to one, the part
of the mean of `log w` over the complement of `A_N` is `o(N²)`: each single-particle term `V(xᵢ)`
and pair term `log |xᵢ - xⱼ|` has a fixed law, so its integral over a set of probability `q` is at
most `∫ (|f| - K)⁺ + K q` for every level `K`
(`MeasureTheory.MeasurePreserving.setIntegral_abs_comp_le`). The weights `∫_{A_N} w` therefore
have the same lower rate, and the free-energy bound is the case where `A_N` is the whole space.

## Main results

* `TauCeti.Probability.integrable_log_betaGasWeight_pi`,
  `TauCeti.Probability.integral_log_betaGasWeight_pi`: the logarithmic weight under a product law
  is integrable, with explicit mean.
* `TauCeti.Probability.pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight`,
  `TauCeti.Probability.ofReal_exp_le_pow_mul_lintegral_betaGasWeight`: Gibbs' lower bound at
  fixed `N`, on a set and on the whole space.
* `TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight`: the lower rate
  of the weight of sets that are asymptotically of full probability under the product law.
* `TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_lintegral_betaGasWeight`,
  `TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction`: the free-energy
  lower bound at speed `N²`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1: the partition function `Z_N` is defined in (2.6.3), and the
  free-energy asymptotics `N⁻² log Z_N → -(β / 2) inf E_V` are obtained at the conclusion of the
  proof of Theorem 2.6.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- The logarithmic weight agrees almost surely with its expansion into single-particle and pair
terms under a product of copies of an atomless σ-finite measure. -/
private theorem log_betaGasWeight_ae_eq {μ : Measure ℝ} [SigmaFinite μ] [NullSingletonClass μ]
    (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    (fun x ↦ Real.log (betaGasWeight n β V x)) =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      fun x ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| :=
  (Measure.ae_injective_pi fun _ : Fin n ↦ μ).mono fun _ hx ↦
    log_betaGasWeight_of_injective n β V hx

section ProductLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The expansion of the logarithmic weight is integrable under the product law, with mean
`-(β / 2) (n² ∫ V dμ - n (n - 1) ∫∫ log |x - y| dμ dμ)`. -/
private theorem integrable_and_integral_log_expansion (n : ℕ) (β : ℝ) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    Integrable (fun x : Fin n → ℝ ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|)
      (Measure.pi fun _ : Fin n ↦ μ) ∧
    ∫ x, (-(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|)
      ∂Measure.pi (fun _ : Fin n ↦ μ) =
      -(β / 2) * ((n : ℝ) ^ 2 * ∫ x, V x ∂μ -
        (n : ℝ) * ((n : ℝ) - 1) * ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) := by
  set P := Measure.pi fun _ : Fin n ↦ μ
  set I := ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ
  have hVi (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ V (x i)) P :=
    integrable_comp_eval hV
  have hLi {i j : Fin n} (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ ↦ Real.log |x i - x j|) P :=
    (measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij).integrable_comp_of_integrable hlog
  have hLint {i j : Fin n} (hij : i ≠ j) : ∫ x, Real.log |x i - x j| ∂P = I :=
    (measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij).hasLaw.integral_comp
      hlog.aestronglyMeasurable
  have hne {i j : Fin n} (hj : j ∈ Finset.Ioi i) : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have hsumV : Integrable (fun x : Fin n → ℝ ↦ ∑ i, V (x i)) P :=
    integrable_finsetSum _ fun i _ ↦ hVi i
  have hsumL : Integrable
      (fun x : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hLi (hne hj)
  refine ⟨(hsumV.const_mul _).add (hsumL.const_mul _), ?_⟩
  have hcount : ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, I = (n : ℝ) * ((n : ℝ) - 1) / 2 * I := by
    rw [← Finset.sum_finset_product (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) _ _
        (fun p ↦ by simp) (f := fun _ ↦ I), Finset.sum_const, ← Fintype.card_subtype,
      card_finStrictUpper, nsmul_eq_mul, Nat.cast_choose_two ℝ]
  rw [integral_add (hsumV.const_mul _) (hsumL.const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hVi i,
    integral_finsetSum (f := fun i (a : Fin n → ℝ) ↦ ∑ j ∈ Finset.Ioi i, Real.log |a i - a j|)
      _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hLi (hne hj)]
  have hV' (i : Fin n) : ∫ x, V (x i) ∂P = ∫ x, V x ∂μ :=
    integral_comp_eval hV.aestronglyMeasurable
  have hL' : ∑ i : Fin n, ∫ x, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| ∂P =
      ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, I := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hLi (hne hj)]
    exact Finset.sum_congr rfl fun j hj ↦ hLint (hne hj)
  simp only [hV', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hL', hcount]
  ring

/-- **Integrability of the logarithmic weight of independent particles.** For an atomless
probability measure `μ` such that `V` is `μ`-integrable and the pair logarithm is
`μ ⊗ μ`-integrable, the logarithm of the beta-gas weight of `n` independent `μ`-distributed
particles is integrable. -/
theorem integrable_log_betaGasWeight_pi [NullSingletonClass μ] (n : ℕ) (β : ℝ)
    (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    Integrable (fun x ↦ Real.log (betaGasWeight n β V x)) (Measure.pi fun _ : Fin n ↦ μ) :=
  (integrable_and_integral_log_expansion n β hV hlog).1.congr
    (log_betaGasWeight_ae_eq n β V).symm

/-- **Mean logarithmic weight of independent particles.** For an atomless probability measure
`μ` such that `V` is `μ`-integrable and the pair logarithm is `μ ⊗ μ`-integrable, the logarithm
of the beta-gas weight of `n` independent `μ`-distributed particles has mean
`-(β / 2) (n² ∫ V dμ - n (n - 1) ∫∫ log |x - y| dμ dμ)`. -/
theorem integral_log_betaGasWeight_pi [NullSingletonClass μ] (n : ℕ) (β : ℝ)
    (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    ∫ x, Real.log (betaGasWeight n β V x) ∂Measure.pi (fun _ : Fin n ↦ μ) =
      -(β / 2) * ((n : ℝ) ^ 2 * ∫ x, V x ∂μ -
        (n : ℝ) * ((n : ℝ) - 1) * ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) := by
  rw [integral_congr_ae (log_betaGasWeight_ae_eq n β V)]
  exact (integrable_and_integral_log_expansion n β hV hlog).2

/-- **Gibbs' lower bound on a set.** If a probability measure satisfies `μ ≤ c • volume` for a
finite `c`, and `V` and the pair logarithm are integrable for `μ` and `μ ⊗ μ`, then for every
set `A` of configurations, of probability `p` under `P = μ^⊗n`, the weight `∫_A w` is at least
`c⁻ⁿ p exp (p⁻¹ ∫_A log w dP)`. For `p = 0` the left side `p exp (…)` is `0`. -/
theorem pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) (n : ℕ)
    (A : Set (Fin n → ℝ)) :
    Measure.pi (fun _ : Fin n ↦ μ) A * ENNReal.ofReal (exp
      ((Measure.pi (fun _ : Fin n ↦ μ) A).toReal⁻¹ *
        ∫ x in A, Real.log (betaGasWeight n β V x) ∂Measure.pi fun _ : Fin n ↦ μ)) ≤
      c ^ n * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) := by
  rcases eq_or_ne (Measure.pi (fun _ : Fin n ↦ μ) A) 0 with hA0 | hA0
  · simp [hA0]
  have : NullSingletonClass μ :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  set P := Measure.pi fun _ : Fin n ↦ μ
  have hPA : P A ≠ ∞ := measure_ne_top P A
  have hlogw := integrable_log_betaGasWeight_pi (μ := μ) n β hV hlog
  have : IsProbabilityMeasure P[|A] := ProbabilityTheory.cond_isProbabilityMeasure hA0
  -- Jensen's inequality for the conditional law on `A`.
  have hJ := TauCeti.ofReal_exp_integral_le_lintegral_ofReal_exp (μ := P[|A])
    (hlogw.restrict.smul_measure (ENNReal.inv_ne_top.mpr hA0))
  have hint : ∫ x, Real.log (betaGasWeight n β V x) ∂P[|A] =
      (P A).toReal⁻¹ * ∫ x in A, Real.log (betaGasWeight n β V x) ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  -- The weight is positive, hence the exponential of its logarithm, almost everywhere.
  have hpos : ∀ᵐ x ∂P, Real.exp (Real.log (betaGasWeight n β V x)) = betaGasWeight n β V x :=
    (Measure.ae_injective_pi fun _ : Fin n ↦ μ).mono fun x hx ↦
      Real.exp_log (betaGasWeight_pos n β V hx)
  have hlint : ∫⁻ x, ENNReal.ofReal (exp (Real.log (betaGasWeight n β V x))) ∂P[|A] =
      (P A)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂P := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure]
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (hpos.mono fun x hx ↦ congrArg ENNReal.ofReal hx))
  rw [hint, hlint] at hJ
  -- Comparison of the product law with Lebesgue measure.
  have hP : P ≤ c ^ n • volume := by
    lift c to ℝ≥0 using hc
    rw [← ENNReal.smul_def] at hμ
    have h := Measure.pi_mono fun _ : Fin n ↦ hμ
    rw [Measure.pi_smul (fun _ ↦ c) (fun _ ↦ volume), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← volume_pi] at h
    simpa only [ENNReal.smul_def, ENNReal.coe_pow] using h
  calc P A * ENNReal.ofReal (exp ((P A).toReal⁻¹ *
        ∫ x in A, Real.log (betaGasWeight n β V x) ∂P))
      ≤ P A * ((P A)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂P) := by gcongr
    _ = ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂P := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 hPA, one_mul]
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂(c ^ n • volume) :=
        lintegral_mono' (Measure.restrict_mono le_rfl hP) le_rfl
    _ = c ^ n * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- **Gibbs' lower bound for the beta-gas weight.** If a probability measure satisfies
`μ ≤ c • volume` for a finite `c`, and `V` and the pair logarithm are integrable for `μ` and
`μ ⊗ μ`, then the total weight `∫⁻ w` of `n` particles is at least
`c⁻ⁿ exp (∫ log w d(μ^⊗n))`, that is,
`exp (-(β / 2) (n² ∫ V dμ - n (n - 1) ∫∫ log |x - y| dμ dμ)) ≤ cⁿ ∫⁻ w`. -/
theorem ofReal_exp_le_pow_mul_lintegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(β / 2) * ((n : ℝ) ^ 2 * ∫ x, V x ∂μ -
        (n : ℝ) * ((n : ℝ) - 1) * ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ))) ≤
      c ^ n * ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) := by
  have : NullSingletonClass μ :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  have h := pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight (β := β) hc hμ hV hlog n
    univ
  rwa [measure_univ, ENNReal.toReal_one, inv_one, one_mul, one_mul, setIntegral_univ,
    integral_log_betaGasWeight_pi n β hV hlog, Measure.restrict_univ] at h

/-- **Gibbs' lower bound on a set, in exponential form.** Under the hypotheses of
`TauCeti.Probability.pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight`, write
`p = P(A)` for the probability of `A` under `P = μ^⊗n`. Then
`∫_A w ≥ exp (-n log c + log p + p⁻¹ ∫_A log w dP)`, the bound `c⁻ⁿ p exp (p⁻¹ ∫_A log w dP)`
written as a single exponential. -/
private theorem ofReal_exp_le_setLIntegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) (n : ℕ)
    {A : Set (Fin n → ℝ)} (hA0 : Measure.pi (fun _ : Fin n ↦ μ) A ≠ 0) :
    ENNReal.ofReal (exp (-((n : ℝ) * Real.log c.toReal) +
        Real.log (Measure.pi (fun _ : Fin n ↦ μ) A).toReal +
          (Measure.pi (fun _ : Fin n ↦ μ) A).toReal⁻¹ *
            ∫ x in A, Real.log (betaGasWeight n β V x) ∂Measure.pi fun _ : Fin n ↦ μ)) ≤
      ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := hμ univ
    simp at h
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  set P := Measure.pi fun _ : Fin n ↦ μ
  set J := ∫ x in A, Real.log (betaGasWeight n β V x) ∂P
  have hpt : P A ≠ ∞ := measure_ne_top _ _
  set q := (P A).toReal with hq
  have hqpos : 0 < q := ENNReal.toReal_pos hA0 hpt
  have hpow : c ^ n = ENNReal.ofReal (exp ((n : ℝ) * Real.log c.toReal)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hcr, ENNReal.ofReal_pow hcr.le,
      ENNReal.ofReal_toReal hc]
  have hkey : ENNReal.ofReal (exp (-((n : ℝ) * Real.log c.toReal) + Real.log q + q⁻¹ * J)) *
      c ^ n = P A * ENNReal.ofReal (exp (q⁻¹ * J)) := by
    rw [hpow, ← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hq]
    congr 1
    rw [show -((n : ℝ) * Real.log c.toReal) + Real.log q + q⁻¹ * J +
        (n : ℝ) * Real.log c.toReal = Real.log q + q⁻¹ * J by ring,
      Real.exp_add, Real.exp_log hqpos]
  refine (ENNReal.mul_le_mul_iff_left (pow_ne_zero n hc0) (ENNReal.pow_ne_top hc)).mp ?_
  rw [hkey]
  exact (pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight hc hμ hV hlog n A).trans_eq
    (mul_comm _ _)

/-- **The logarithmic weight over a set of small probability.** For every level `K ≥ 0`, the
integral of the logarithmic weight of `n` independent `μ`-distributed particles over a set `B`
is at most `|β| n²` times the excesses of `|V|` and of the pair logarithm over `K` plus
`2 K P(B)`. -/
private theorem abs_setIntegral_log_betaGasWeight_le [NullSingletonClass μ] (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) (n : ℕ)
    (B : Set (Fin n → ℝ)) {K : ℝ} (hK : 0 ≤ K) :
    |∫ x in B, Real.log (betaGasWeight n β V x) ∂Measure.pi fun _ : Fin n ↦ μ| ≤
      |β| * (n : ℝ) ^ 2 * (∫ y, max (|V y| - K) 0 ∂μ +
        ∫ z, max (|(Real.log |z.1 - z.2|)| - K) 0 ∂μ.prod μ +
          2 * K * (Measure.pi fun _ : Fin n ↦ μ).real B) := by
  set P := Measure.pi fun _ : Fin n ↦ μ
  set tV := ∫ y, max (|V y| - K) 0 ∂μ
  set tL := ∫ z, max (|(Real.log |z.1 - z.2|)| - K) 0 ∂μ.prod μ
  set q := P.real B
  have hne {i j : Fin n} (hj : j ∈ Finset.Ioi i) : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have hVi (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ |V (x i)|) P :=
    (integrable_comp_eval hV).abs
  have hLi {i j : Fin n} (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ ↦ |(Real.log |x i - x j|)|) P :=
    ((measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij).integrable_comp_of_integrable hlog).abs
  have hbV (i : Fin n) : ∫ x in B, |V (x i)| ∂P ≤ tV + K * q :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).setIntegral_abs_comp_le hV B K
  have hbL {i j : Fin n} (hij : i ≠ j) : ∫ x in B, |(Real.log |x i - x j|)| ∂P ≤ tL + K * q :=
    (measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij).setIntegral_abs_comp_le hlog B K
  have htL : 0 ≤ tL := integral_nonneg fun _ ↦ le_max_right _ _
  have hq : 0 ≤ q := measureReal_nonneg
  -- The dominating function of the logarithmic weight.
  have hsV : Integrable (fun x : Fin n → ℝ ↦ ∑ i, |V (x i)|) P :=
    integrable_finsetSum _ fun i _ ↦ hVi i
  have hsL : Integrable
      (fun x : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, |(Real.log |x i - x j|)|) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hLi (hne hj)
  obtain ⟨H, hHdef⟩ : ∃ H : (Fin n → ℝ) → ℝ, H = fun x ↦ |β| * (n : ℝ) * ∑ i, |V (x i)| +
      |β| * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, |(Real.log |x i - x j|)| := ⟨_, rfl⟩
  have hH : Integrable H P := by
    rw [hHdef]
    exact (hsV.const_mul _).add (hsL.const_mul _)
  have hdom : ∀ᵐ x ∂P, |Real.log (betaGasWeight n β V x)| ≤ H x := by
    filter_upwards [Measure.ae_injective_pi fun _ : Fin n ↦ μ] with x hx
    rw [log_betaGasWeight_of_injective n β V hx, hHdef]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      gcongr
      · rw [abs_neg, abs_div, abs_mul, abs_two, Nat.abs_cast]
        have : 0 ≤ |β| * (n : ℝ) := by positivity
        linarith
      · exact Finset.abs_sum_le_sum_abs _ _
    · rw [abs_mul]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have hcard (i : Fin n) : ((Finset.Ioi i).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  calc |∫ x in B, Real.log (betaGasWeight n β V x) ∂P|
      ≤ ∫ x in B, |Real.log (betaGasWeight n β V x)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x in B, H x ∂P :=
        integral_mono_ae (integrable_log_betaGasWeight_pi n β hV hlog).abs.integrableOn
          hH.integrableOn (ae_restrict_of_ae hdom)
    _ = |β| * (n : ℝ) * ∑ i, ∫ x in B, |V (x i)| ∂P +
          |β| * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ x in B, |(Real.log |x i - x j|)| ∂P := by
        rw [hHdef, integral_add (hsV.const_mul _).integrableOn (hsL.const_mul _).integrableOn,
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ (hVi i).integrableOn,
          integral_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun j hj ↦
            hLi (hne hj)).integrableOn]
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦
          integral_finsetSum _ fun j hj ↦ (hLi (hne hj)).integrableOn
    _ ≤ |β| * (n : ℝ) * ∑ _i : Fin n, (tV + K * q) +
          |β| * ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (tL + K * q) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbV i) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j hj ↦ hbL (hne hj)) (abs_nonneg β))
    _ ≤ |β| * (n : ℝ) * ∑ _i : Fin n, (tV + K * q) +
          |β| * ∑ _i : Fin n, (n : ℝ) * (tL + K * q) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (abs_nonneg β))
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard i) (add_nonneg htL (mul_nonneg hK hq))
    _ = |β| * (n : ℝ) ^ 2 * (tV + tL + 2 * K * q) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The logarithmic weight off sets of asymptotically full probability is `o(N²)`.** If
measurable sets `A_N` of configurations of `N = n + 1` particles have probability tending to one
under the product laws `P_N = μ^⊗N`, then `N⁻² ∫_{A_Nᶜ} log w dP_N → 0`. -/
private theorem tendsto_setIntegral_compl_log_betaGasWeight_div [NullSingletonClass μ]
    (hV : Integrable V μ) (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    {A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ)} (hA : ∀ n, MeasurableSet (A n))
    (hq : Tendsto (fun n : ℕ ↦ (Measure.pi (fun _ : Fin (n + 1) ↦ μ) (A n)).toReal) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (∫ x in (A n)ᶜ, Real.log (betaGasWeight (n + 1) β V x)
      ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) / ((n + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  set q : ℕ → ℝ := fun n ↦ (Measure.pi (fun _ : Fin (n + 1) ↦ μ) (A n)).toReal
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlimK : Tendsto (fun K ↦ |β| * (∫ y, max (|V y| - K) 0 ∂μ +
      ∫ z, max (|(Real.log |z.1 - z.2|)| - K) 0 ∂μ.prod μ)) atTop (𝓝 0) := by
    simpa using (hV.tendsto_integral_max_abs_sub.add
      hlog.tendsto_integral_max_abs_sub).const_mul |β|
  obtain ⟨K, hK, hK0⟩ :=
    ((hlimK.eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop 0)).exists
  have hlimn : Tendsto (fun n ↦ |β| * (2 * K * (1 - q n))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).const_mul (2 * K)).const_mul |β|
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlimn.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hb := abs_setIntegral_log_betaGasWeight_le (β := β) hV hlog (n + 1) (A n)ᶜ hK0
  rw [probReal_compl_eq_one_sub (hA n), measureReal_def] at hb
  have hn' := hn₀ n hn
  have hN2 : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hN2, div_lt_iff₀ hN2]
  calc |∫ x in (A n)ᶜ, Real.log (betaGasWeight (n + 1) β V x)
        ∂Measure.pi fun _ : Fin (n + 1) ↦ μ|
      ≤ |β| * ((n + 1 : ℕ) : ℝ) ^ 2 * (∫ y, max (|V y| - K) 0 ∂μ +
          ∫ z, max (|(Real.log |z.1 - z.2|)| - K) 0 ∂μ.prod μ + 2 * K * (1 - q n)) := hb
    _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (|β| * (∫ y, max (|V y| - K) 0 ∂μ +
          ∫ z, max (|(Real.log |z.1 - z.2|)| - K) 0 ∂μ.prod μ) +
          |β| * (2 * K * (1 - q n))) := by ring
    _ < ((n + 1 : ℕ) : ℝ) ^ 2 * (ε / 2 + ε / 2) := by gcongr
    _ = ε * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring

/-- **Lower rate of the beta-gas weight on sets of asymptotically full probability.** Let a
probability measure satisfy `μ ≤ c • volume` for a finite `c`, with `V` and the pair logarithm
integrable for `μ` and `μ ⊗ μ`. If measurable sets `A_N` of configurations of `N = n + 1`
particles have probability tending to one under the product laws `μ^⊗N`, then at speed `N²` the
weights `∫_{A_N} w` have liminf rate at least `-(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`. -/
theorem le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    {A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ)} (hA : ∀ n, MeasurableSet (A n))
    (hA1 : Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin (n + 1) ↦ μ) (A n)) atTop (𝓝 1)) :
    ((-(β / 2) * (∫ x, V x ∂μ - ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (∫⁻ x in A n, ENNReal.ofReal (betaGasWeight (n + 1) β V x))) atTop := by
  have : NullSingletonClass μ :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  set I := ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ
  set P : ∀ n : ℕ, Measure (Fin (n + 1) → ℝ) := fun n ↦ Measure.pi fun _ ↦ μ
  set N : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have hN (n : ℕ) : 0 < N n := by positivity
  set q : ℕ → ℝ := fun n ↦ (P n (A n)).toReal
  have hq : Tendsto q atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hA1
    rwa [ENNReal.toReal_one] at h
  set f : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ := fun n x ↦ Real.log (betaGasWeight (n + 1) β V x)
  set T : ℕ → ℝ := fun n ↦ (∫ x in (A n)ᶜ, f n x ∂P n) / N n ^ 2
  set r : ℕ → ℝ := fun n ↦ -Real.log c.toReal / N n + Real.log (q n) / N n ^ 2 +
    (q n)⁻¹ * (-(β / 2) * (∫ x, V x ∂μ - I + I / N n) - T n)
  -- The part of the logarithmic weight off `A_N` is `o(N²)`.
  have hT : Tendsto T atTop (𝓝 0) :=
    tendsto_setIntegral_compl_log_betaGasWeight_div hV hlog hA hq
  refine TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le (r := r)
    (.of_forall fun n ↦ by positivity) ?_ ?_
  · filter_upwards [hA1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
    have hqpos : 0 < q n := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
    -- The mean of the logarithmic weight on `A_N` splits off the part on the complement.
    have hJ : ∫ x in A n, f n x ∂P n =
        N n ^ 2 * (-(β / 2) * (∫ x, V x ∂μ - I + I / N n)) - N n ^ 2 * T n := by
      have hsplit := integral_add_compl (hA n) (integrable_log_betaGasWeight_pi (μ := μ)
        (n + 1) β hV hlog)
      have hmean := integral_log_betaGasWeight_pi (μ := μ) (n + 1) β hV hlog
      have hN0 := (hN n).ne'
      simp only [T]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hN0)]
      have : ∫ x in A n, f n x ∂P n = ∫ x, f n x ∂P n - ∫ x in (A n)ᶜ, f n x ∂P n := by
        linarith
      rw [this, hmean]
      simp only [N]
      field_simp
      ring
    -- The exponent `N² r` is that of Gibbs' bound `c⁻ᴺ P(A) exp (P(A)⁻¹ ∫_A log w)` on `A_N`.
    have hrε : r n / ((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) =
        -(N n * Real.log c.toReal) + Real.log (q n) +
          (q n)⁻¹ * ∫ x in A n, f n x ∂P n := by
      have hN0 := (hN n).ne'
      have hq0 := hqpos.ne'
      have hε : ((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) = (N n ^ 2)⁻¹ := by
        simp [N]
      rw [hε, div_inv_eq_mul, hJ]
      simp only [r]
      field_simp
    rw [hrε]
    exact ofReal_exp_le_setLIntegral_betaGasWeight hc hμ hV hlog (n + 1) hn.ne'
  · -- The exponents converge to `-(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`.
    have hNtop : Tendsto N atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n ↦ -Real.log c.toReal / N n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hNtop
    have h2 : Tendsto (fun n ↦ Real.log (q n) / N n ^ 2) atTop (𝓝 0) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp hNtop)
    have h3 : Tendsto (fun n ↦ I / N n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNtop
    have h4 := (hq.inv₀ one_ne_zero).mul
      (((tendsto_const_nhds (x := -(β / 2))).mul
        ((tendsto_const_nhds (x := ∫ x, V x ∂μ - I)).add h3)).sub hT)
    have h := (h1.add h2).add h4
    simp only [inv_one, add_zero, sub_zero, one_mul, zero_add] at h
    exact h

/-- **Free-energy lower bound.** If a probability measure satisfies `μ ≤ c • volume` for a finite
`c`, and `V` and the pair logarithm are integrable for `μ` and `μ ⊗ μ`, then at speed `N²` the
total beta-gas weight `∫⁻ w` of `N = n + 1` particles has liminf rate
`liminf N⁻² log ∫⁻ w` at least `-(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`. -/
theorem le_liminf_coe_inv_sq_mul_log_lintegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    ((-(β / 2) * (∫ x, V x ∂μ - ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (betaGasWeight (n + 1) β V x))) atTop := by
  simpa only [Measure.restrict_univ] using
    le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight (β := β) hc hμ hV hlog
      (A := fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ) (by simp)

/-- **Free-energy lower bound for the partition function.** Under the hypotheses of
`TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_lintegral_betaGasWeight`, when the weights are
integrable for all large particle numbers the partition functions `Z_N` of `N = n + 1` particles
satisfy `liminf N⁻² log Z_N ≥ -(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`. -/
theorem le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hw : ∀ᶠ n in atTop, Integrable (betaGasWeight (n + 1) β V)) :
    ((-(β / 2) * (∫ x, V x ∂μ - ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop := by
  refine (le_liminf_coe_inv_sq_mul_log_lintegral_betaGasWeight hc hμ hV hlog).trans_eq
    (liminf_congr (hw.mono fun n hn ↦ ?_))
  rw [ofReal_betaGasPartitionFunction _ _ _ hn]

end ProductLaw

end TauCeti.Probability
