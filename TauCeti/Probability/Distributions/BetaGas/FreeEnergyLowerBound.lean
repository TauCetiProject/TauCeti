/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Independence.InfinitePi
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

## Main results

* `MeasureTheory.Measure.pi_le_pow_card_smul_volume`: products of measures below `c • volume`.
* `TauCeti.Probability.integrable_log_betaGasWeight_pi`,
  `TauCeti.Probability.integral_log_betaGasWeight_pi`: the logarithmic weight under a product law
  is integrable, with explicit mean.
* `TauCeti.Probability.ofReal_exp_le_pow_mul_lintegral_betaGasWeight`: Gibbs' lower bound at
  fixed `N`.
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
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- A product of copies of a measure below `c • volume`, for a finite `c`, lies below
`c ^ card ι • volume`. -/
theorem pi_le_pow_card_smul_volume {ι α : Type*} [Fintype ι] [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) :
    Measure.pi (fun _ : ι ↦ μ) ≤ c ^ Fintype.card ι • volume := by
  lift c to ℝ≥0 using hc
  rw [← ENNReal.smul_def] at hμ
  have h := Measure.pi_mono fun _ : ι ↦ hμ
  rw [Measure.pi_smul (fun _ ↦ c) (fun _ ↦ volume), Finset.prod_const, Finset.card_univ,
    ← volume_pi] at h
  simpa only [ENNReal.smul_def, ENNReal.coe_pow] using h

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- The logarithmic weight agrees almost surely with its expansion into single-particle and pair
terms under a product of copies of an atomless σ-finite measure. -/
private theorem log_betaGasWeight_ae_eq {μ : Measure ℝ} [SigmaFinite μ] [NullSingletonClass μ]
    (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    (fun x ↦ Real.log (betaGasWeight n β V x)) =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      fun x ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| :=
  (ae_injective_pi fun _ : Fin n ↦ μ).mono fun _ hx ↦ log_betaGasWeight_of_injective n β V hx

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
  set P := Measure.pi fun _ : Fin n ↦ μ
  set F : (Fin n → ℝ) → ℝ := fun x ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
    β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|
  obtain ⟨hF, hFint⟩ := integrable_and_integral_log_expansion n β hV hlog
  -- The weight is `exp F` almost surely.
  have hwF : (fun x ↦ betaGasWeight n β V x) =ᵐ[P] fun x ↦ Real.exp (F x) := by
    filter_upwards [log_betaGasWeight_ae_eq n β V, ae_injective_pi fun _ : Fin n ↦ μ]
      with x hFx hx
    exact (Real.exp_log (betaGasWeight_pos n β V hx)).symm.trans
      (congrArg Real.exp hFx)
  -- Comparison of the product law with Lebesgue measure.
  have hP : P ≤ c ^ n • volume := by
    simpa using Measure.pi_le_pow_card_smul_volume (ι := Fin n) hc hμ
  have hcomp : ∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂P ≤
      c ^ n * ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂P
        = ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) ∂P :=
          lintegral_congr_ae (hwF.mono fun x hx ↦ congrArg ENNReal.ofReal hx.symm)
      _ ≤ _ := lintegral_mono' hP le_rfl
  refine le_trans ?_ hcomp
  rw [← hFint]
  exact TauCeti.ofReal_exp_integral_le_lintegral_ofReal_exp hF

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
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := hμ univ
    simp at h
  set I := ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ
  set E := ∫ x, V x ∂μ - I
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  let r (n : ℕ) : ℝ := -(β / 2) * E + (-(β / 2) * I - Real.log c.toReal) / ((n + 1 : ℕ) : ℝ)
  refine TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le (r := r)
    (.of_forall fun n ↦ by positivity) (.of_forall fun n ↦ ?_)
    (Tendsto.add_div_natCast_add_one tendsto_const_nhds _)
  have hb := ofReal_exp_le_pow_mul_lintegral_betaGasWeight (β := β) hc hμ hV hlog (n + 1)
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := by positivity
  have hrε : r n / ((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) = N ^ 2 * r n := by
    rw [NNReal.coe_inv, div_inv_eq_mul, mul_comm]
    simp [N]
  rw [hrε]
  have hpow : c ^ (n + 1) = ENNReal.ofReal (Real.exp (N * Real.log c.toReal)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hcr, ENNReal.ofReal_pow hcr.le,
      ENNReal.ofReal_toReal hc]
  have hkey : ENNReal.ofReal (Real.exp (N ^ 2 * r n)) * c ^ (n + 1) =
      ENNReal.ofReal (Real.exp (-(β / 2) * (N ^ 2 * ∫ x, V x ∂μ - N * (N - 1) * I))) := by
    rw [hpow, ← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [r, E]
    field_simp
    ring
  have hcpow : c ^ (n + 1) ≠ 0 := pow_ne_zero _ hc0
  have hcpow' : c ^ (n + 1) ≠ ∞ := ENNReal.pow_ne_top hc
  refine (ENNReal.mul_le_mul_iff_left hcpow hcpow').mp ?_
  rw [hkey]
  exact hb.trans_eq (mul_comm _ _)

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
