/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.Probability.Distributions.Semicircle.LogPotential
import TauCeti.Probability.Distributions.Semicircle.Moments

/-!
# A lower bound for the beta-gas free energy

For `N` particles the beta-gas weight is `w(x) = exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
Comparing the partition function `Z_N = ∫ w` with the product law `μ^⊗N` of a probability
measure `μ ≤ c • volume` gives Gibbs' lower bound

`Z_N ≥ c⁻ᴺ ∫ w d(μ^⊗N) ≥ c⁻ᴺ exp (∫ log w d(μ^⊗N))`,

the second step being Jensen's inequality for the exponential. Since distinct coordinates of
`μ^⊗N` are independent with law `μ`, the mean of `log w` is
`-(β / 2) (N² ∫ V dμ - N (N - 1) ∫∫ log |x - y| dμ dμ)` once `V` and the pair logarithm are
integrable. Dividing by `N²`,

`liminf N⁻² log Z_N ≥ -(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`,

which is `-(β / 2) E_V(μ)` for the weighted logarithmic energy `E_V`. No configurations near `μ`
are constructed: the product law of `μ` plays their role. For the Gaussian potential
`V x = x ^ 2 / 2` the semicircle law, whose energy is `3 / 4`, gives
`liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)`.

## Main results

* `TauCeti.Probability.log_betaGasWeight_of_injective`: the logarithm of the weight off
  collisions.
* `TauCeti.Probability.ae_injective_pi`: the particles of a product of atomless laws are
  almost surely distinct.
* `TauCeti.Probability.integral_log_betaGasWeight_pi`: the mean logarithmic weight under a
  product law.
* `TauCeti.Probability.ofReal_exp_le_pow_mul_lintegral_betaGasWeight`: Gibbs' lower bound at
  fixed `N`.
* `TauCeti.Probability.le_liminf_log_lintegral_betaGasWeight`,
  `TauCeti.Probability.le_liminf_log_betaGasPartitionFunction`: the free-energy lower bound at
  speed `N²`.
* `TauCeti.Probability.le_liminf_log_betaGasPartitionFunction_sq_div_two`: the Gaussian case,
  with the semicircle law.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and the limit (2.6.3) of the free energy.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- Away from collisions, the logarithm of the beta-gas weight is the potential term plus `β`
times the sum of the pair logarithms. -/
theorem log_betaGasWeight_of_injective (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    Real.log (betaGasWeight n β V x) =
      -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| := by
  have hpos (i j : Fin n) (hj : j ∈ Finset.Ioi i) : 0 < |x i - x j| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hx h))
  have hne (i : Fin n) : ∀ j ∈ Finset.Ioi i, |x i - x j| ^ β ≠ 0 :=
    fun j hj ↦ (rpow_pos_of_pos (hpos i j hj) β).ne'
  rw [betaGasWeight_def, Real.log_mul (exp_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hne i)),
    Real.log_exp, Real.log_prod fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hne i)]
  refine congrArg (fun t ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) + t) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod (hne i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ Real.log_rpow (hpos i j hj) β

/-- Under a product of copies of a probability measure without atoms, the coordinates are
almost surely distinct. -/
theorem ae_injective_pi {α ι : Type*} [MeasurableSpace α] [MeasurableEq α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂Measure.pi fun _ : ι ↦ μ, Function.Injective x := by
  have hdiag : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 :=
    (measure_eq_zero_iff_ae_notMem.mp (Measure.prod_graph_eq_zero measurable_id)).mono
      fun _ hz h ↦ hz h.symm
  have hpair (i j : ι) : ∀ᵐ x ∂Measure.pi fun _ : ι ↦ μ, x i = x j → i = j := by
    by_cases hij : i = j
    · exact .of_forall fun _ _ ↦ hij
    · filter_upwards [(measurePreserving_eval_pair (fun _ : ι ↦ μ)
        hij).quasiMeasurePreserving.ae hdiag] with x hx h
      exact absurd h hx
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hpair i)] with x hx
  exact fun i j ↦ hx i j

/-- Monotonicity of finite products of copies of a measure. -/
private theorem pi_fin_le_pi {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [SigmaFinite μ]
    [SigmaFinite ν] (h : μ ≤ ν) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ μ) ≤ Measure.pi fun _ : Fin n ↦ ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm.map_eq]
    exact Measure.map_mono (Measure.prod_mono h ih) (MeasurableEquiv.measurable _)

section ProductLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The logarithmic weight agrees almost surely with its expansion into single-particle and pair
terms under a product of copies of an atomless law. -/
private theorem log_betaGasWeight_ae_eq [NullSingletonClass μ] (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    (fun x ↦ Real.log (betaGasWeight n β V x)) =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      fun x ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| :=
  (ae_injective_pi μ).mono fun _ hx ↦ log_betaGasWeight_of_injective n β V hx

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
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp
      hV.aestronglyMeasurable).mpr hV
  have hLi {i j : Fin n} (hij : i ≠ j) :
      Integrable (fun x : Fin n → ℝ ↦ Real.log |x i - x j|) P :=
    ((measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij).integrable_comp
      hlog.aestronglyMeasurable).mpr hlog
  have hLint {i j : Fin n} (hij : i ≠ j) : ∫ x, Real.log |x i - x j| ∂P = I := by
    have hmp := measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij
    have h := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hlog.aestronglyMeasurable :
        AEStronglyMeasurable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|)
          (P.map fun x : Fin n → ℝ ↦ (x i, x j)))
    rw [hmp.map_eq] at h
    exact h.symm
  have hne {i j : Fin n} (hj : j ∈ Finset.Ioi i) : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have hsumV : Integrable (fun x : Fin n → ℝ ↦ ∑ i, V (x i)) P :=
    integrable_finsetSum _ fun i _ ↦ hVi i
  have hsumL : Integrable
      (fun x : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hLi (hne hj)
  refine ⟨(hsumV.const_mul _).add (hsumL.const_mul _), ?_⟩
  have hcount : ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, I = (n : ℝ) * ((n : ℝ) - 1) / 2 * I := by
    have h2 := Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi (fun _ _ : Fin n ↦ I)
      fun _ _ ↦ rfl
    have hl : ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, I = (n : ℝ) * ((n : ℝ) - 1) * I := by
      rcases n with _ | n
      · simp
      · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    rw [hl, two_nsmul] at h2
    linarith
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
`μ ≤ c • volume`, and `V` and the pair logarithm are integrable for `μ` and `μ ⊗ μ`, then the
total weight of `n` particles is at least `c⁻ⁿ exp (∫ log w d(μ^⊗n))`, that is,
`exp (-(β / 2) (n² ∫ V dμ - n (n - 1) ∫∫ log |x - y| dμ dμ)) ≤ cⁿ ∫ w`. -/
theorem ofReal_exp_le_pow_mul_lintegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(β / 2) * ((n : ℝ) ^ 2 * ∫ x, V x ∂μ -
        (n : ℝ) * ((n : ℝ) - 1) * ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ))) ≤
      c ^ n * ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) := by
  have : NullSingletonClass μ :=
    ⟨fun x ↦ le_antisymm ((hμ {x}).trans (by simp)) bot_le⟩
  set P := Measure.pi fun _ : Fin n ↦ μ
  set F : (Fin n → ℝ) → ℝ := fun x ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
    β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|
  obtain ⟨hF, hFint⟩ := integrable_and_integral_log_expansion n β hV hlog
  -- The weight is `exp F` almost surely.
  have hwF : (fun x ↦ betaGasWeight n β V x) =ᵐ[P] fun x ↦ Real.exp (F x) := by
    filter_upwards [ae_injective_pi μ] with x hx
    have hFx : F x = Real.log (betaGasWeight n β V x) :=
      (log_betaGasWeight_of_injective n β V hx).symm
    rw [hFx, Real.exp_log (betaGasWeight_pos n β V hx)]
  -- Comparison of the product law with Lebesgue measure.
  have hP : P ≤ c ^ n • volume := by
    lift c to ℝ≥0 using hc
    have h := pi_fin_le_pi hμ n
    rw [← ENNReal.smul_def, Measure.pi_smul (fun _ ↦ c) (fun _ ↦ volume), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← volume_pi] at h
    simpa only [ENNReal.smul_def, ENNReal.coe_pow] using h
  have hcomp : ∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂P ≤
      c ^ n * ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂P
        = ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) ∂P :=
          lintegral_congr_ae (hwF.mono fun x hx ↦ congrArg ENNReal.ofReal hx.symm)
      _ ≤ _ := lintegral_mono' hP le_rfl
  refine le_trans ?_ hcomp
  by_cases htop : ∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂P = ∞
  · rw [htop]
    exact le_top
  -- Jensen's inequality for the exponential.
  have hexp : Integrable (fun x ↦ Real.exp (F x)) P :=
    ⟨(continuous_exp.comp_aestronglyMeasurable hF.aestronglyMeasurable),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le)).2
        (lt_top_iff_ne_top.2 htop)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (.of_forall fun _ ↦ (exp_pos _).le), ← hFint]
  exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le continuous_exp.continuousOn
    isClosed_univ (.of_forall fun _ ↦ mem_univ _) hF hexp)

/-- **Free-energy lower bound.** If a probability measure satisfies `μ ≤ c • volume`, and `V`
and the pair logarithm are integrable for `μ` and `μ ⊗ μ`, then at speed `N²` the total
beta-gas weight of `N = n + 1` particles has liminf rate at least
`-(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`. -/
theorem le_liminf_log_lintegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : μ ≤ c • volume)
    (hV : Integrable V μ)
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
  refine TauCeti.ENNReal.le_liminf_coe_inv_sq_mul_log_of_ofReal_exp_le (r := r) (fun n ↦ ?_)
    (Tendsto.add_div_natCast_add_one tendsto_const_nhds _)
  have hb := ofReal_exp_le_pow_mul_lintegral_betaGasWeight (β := β) hc hμ hV hlog (n + 1)
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := by positivity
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
  calc ENNReal.ofReal (Real.exp (N ^ 2 * r n))
      = ENNReal.ofReal (Real.exp (N ^ 2 * r n)) * c ^ (n + 1) / c ^ (n + 1) :=
        (ENNReal.mul_div_cancel_right hcpow hcpow').symm
    _ = ENNReal.ofReal (Real.exp (-(β / 2) * (N ^ 2 * ∫ x, V x ∂μ - N * (N - 1) * I))) /
          c ^ (n + 1) := by rw [hkey]
    _ ≤ _ := ENNReal.div_le_of_le_mul' hb

/-- **Free-energy lower bound for the partition function.** Under the hypotheses of
`TauCeti.Probability.le_liminf_log_lintegral_betaGasWeight`, when the weights are integrable the
partition functions `Z_N` of `N = n + 1` particles satisfy
`liminf N⁻² log Z_N ≥ -(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`. -/
theorem le_liminf_log_betaGasPartitionFunction {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : μ ≤ c • volume)
    (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hw : ∀ n, Integrable (betaGasWeight (n + 1) β V)) :
    ((-(β / 2) * (∫ x, V x ∂μ - ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop := by
  have heq (n : ℕ) : ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V) =
      ∫⁻ x, ENNReal.ofReal (betaGasWeight (n + 1) β V x) := by
    rw [betaGasPartitionFunction_def, ofReal_integral_eq_lintegral_ofReal (hw n)
      (.of_forall (betaGasWeight_nonneg _ _ _))]
  simpa only [heq] using le_liminf_log_lintegral_betaGasWeight hc hμ hV hlog

end ProductLaw

/-- **Gaussian free-energy lower bound.** For the quadratic potential `V x = x ^ 2 / 2` and
`0 < β`, the partition functions of `N = n + 1` particles satisfy
`liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)`; here `3 / 4` is the logarithmic energy of the standard
semicircle law (`TauCeti.Probability.logarithmicEnergy_semicircleReal_zero_one`). -/
theorem le_liminf_log_betaGasPartitionFunction_sq_div_two (hβ : 0 < β) :
    ((-(β / 2) * (3 / 4) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal
          (betaGasPartitionFunction (n + 1) β fun x ↦ x ^ 2 / 2))) atTop := by
  have h := le_liminf_log_betaGasPartitionFunction (β := β) (V := fun x : ℝ ↦ x ^ 2 / 2)
    (μ := semicircleReal 0 1) ENNReal.ofReal_ne_top (semicircleReal_le_smul_volume 0 one_pos)
    ((integrable_pow_semicircleReal 0 1 2).div_const 2)
    (integrable_log_abs_sub_prod_semicircleReal 0 1)
    fun n ↦ integrable_betaGasWeight_quadratic (n + 1) hβ
  rw [integral_div, integral_sq_semicircleReal_zero,
    integral_log_abs_sub_prod_semicircleReal_zero_one] at h
  convert h using 3
  norm_num

end TauCeti.Probability
