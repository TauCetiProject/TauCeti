/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic

/-!
# Large deviation lower bounds for beta-gas empirical measures

For `N` particles the beta-gas weight is `w(x) = exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
This file proves the lower-bound half of the large deviation estimates at speed `N²` for the law
of the empirical measure `L_N` under the unnormalized gas (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1), at every probability measure `μ` with a bounded density: every neighbourhood `U`
of `μ` satisfies

`liminf N⁻² log ∫_{L_N ∈ U} w ≥ -(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`.

The configurations near `μ` are sampled rather than constructed. If `μ ≤ c • volume`, the
Lebesgue integral of `w` over a set `A` is at least `c⁻ᴺ` times its integral against the product
law `P = μ^⊗N`, and Jensen's inequality for the conditional law `P[· | A]` bounds the latter below
by `P(A) exp (P(A)⁻¹ ∫_A log w dP)`. For `A = {L_N ∈ U}` the empirical measure of the sample
concentrates at `μ`, so `P(A) → 1`
(`TauCeti.Probability.tendsto_pi_empiricalMeasureOfFintype_preimage_nhds`). The mean of `log w`
over the whole space is `-(β / 2) (N² ∫ V dμ - N (N - 1) ∫∫ log |x - y| dμ dμ)`
(`TauCeti.Probability.integral_log_betaGasWeight_pi`), and the part over the complement of `A`
is `o(N²)`: each single-particle term `V(xᵢ)` and pair term `log |xᵢ - xⱼ|` has a fixed law, so
its integral over a set of probability `q` is at most `∫ (|f| - K)⁺ + K q` for every level `K`.

The case `A` = everything is the free-energy lower bound of
`TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound`. Reaching an arbitrary measure of
finite energy needs an approximation by measures with bounded densities whose energies converge,
which is not done here.

## Main results

* `TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight`: the lower rate
  of the weight of sets that are asymptotically of full probability under the product law.
* `TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds`: the local lower bound at a measure
  with a bounded density, in terms of its weighted logarithmic energy.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and its proof, pp. 73–79.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- The integral of `|g ∘ φ|` over a set `B` is at most the excess `∫ (|g| - K)⁺` of `|g|` over
the level `K` plus `K` times the mass of `B`, when `φ` carries `P` to the law of `g`. -/
private theorem setIntegral_abs_comp_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure E} {φ : Ω → E}
    (hφ : MeasurePreserving φ P ν) {g : E → ℝ} (hg : Integrable g ν) (B : Set Ω) (K : ℝ) :
    ∫ x in B, |g (φ x)| ∂P ≤ ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
  have : IsFiniteMeasure ν := hφ.map_eq ▸ inferInstance
  have hgφ : Integrable (fun x ↦ g (φ x)) P := hφ.integrable_comp_of_integrable hg
  have hex : Integrable (fun y ↦ max (|g y| - K) 0) ν :=
    (hg.abs.sub (integrable_const K)).sup (integrable_zero _ _ _)
  have hexφ : Integrable (fun x ↦ max (|g (φ x)| - K) 0) P :=
    hφ.integrable_comp_of_integrable hex
  calc ∫ x in B, |g (φ x)| ∂P
      ≤ ∫ x in B, (max (|g (φ x)| - K) 0 + K) ∂P :=
        setIntegral_mono hgφ.abs.integrableOn (hexφ.add (integrable_const K)).integrableOn
          fun x ↦ by linarith [le_max_left (|g (φ x)| - K) 0]
    _ = ∫ x in B, max (|g (φ x)| - K) 0 ∂P + K * P.real B := by
        rw [integral_add hexφ.integrableOn (integrable_const K), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ x, max (|g (φ x)| - K) 0 ∂P + K * P.real B :=
        add_le_add_left (setIntegral_le_integral hexφ (.of_forall fun x ↦ le_max_right _ _)) _
    _ = ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
        rw [show ∫ x, max (|g (φ x)| - K) 0 ∂P = ∫ y, max (|g y| - K) 0 ∂ν from
          hφ.hasLaw.integral_comp hex.aestronglyMeasurable]

/-- The excess `∫ (|g| - K)⁺` of an integrable function over the level `K` tends to zero as
`K → ∞`. -/
private theorem tendsto_integral_max_abs_sub {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {g : E → ℝ} (hg : Integrable g ν) :
    Tendsto (fun K : ℝ ↦ ∫ y, max (|g y| - K) 0 ∂ν) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := ν)
    (F := fun (K : ℝ) (y : E) ↦ max (|g y| - K) 0) (f := fun _ ↦ (0 : ℝ)) (fun y ↦ |g y|)
    (.of_forall fun K ↦ (hg.abs.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const) ?_ hg.abs (.of_forall fun y ↦ ?_)
  · simpa using h
  · filter_upwards [eventually_ge_atTop 0] with K hK
    refine .of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |g y|] with K hK
    exact (max_eq_right (by linarith)).symm

section ProductLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Gibbs' lower bound on a set.** If a probability measure satisfies `μ ≤ c • volume` for a
finite `c`, and `V` and the pair logarithm are integrable for `μ` and `μ ⊗ μ`, then for every
set `A` of configurations of positive probability `p` under `P = μ^⊗n`, the weight
`∫_A w` is at least `c⁻ⁿ p exp (p⁻¹ ∫_A log w dP)`. -/
private theorem pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : μ ≤ c • volume) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) (n : ℕ)
    {A : Set (Fin n → ℝ)} (hA0 : Measure.pi (fun _ : Fin n ↦ μ) A ≠ 0) :
    Measure.pi (fun _ : Fin n ↦ μ) A * ENNReal.ofReal (exp
      ((Measure.pi (fun _ : Fin n ↦ μ) A).toReal⁻¹ *
        ∫ x in A, Real.log (betaGasWeight n β V x) ∂Measure.pi fun _ : Fin n ↦ μ)) ≤
      c ^ n * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) := by
  have : NullSingletonClass μ :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  set P := Measure.pi fun _ : Fin n ↦ μ
  have hPA : P A ≠ ∞ := measure_ne_top P A
  have hlogw := integrable_log_betaGasWeight_pi (μ := μ) n β hV hlog
  have : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure hA0
  -- Jensen's inequality for the conditional law on `A`.
  have hJ := TauCeti.ofReal_exp_integral_le_lintegral_ofReal_exp (μ := P[|A])
    (hlogw.restrict.smul_measure (ENNReal.inv_ne_top.mpr hA0))
  have hint : ∫ x, Real.log (betaGasWeight n β V x) ∂P[|A] =
      (P A).toReal⁻¹ * ∫ x in A, Real.log (betaGasWeight n β V x) ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  -- The weight is positive, hence the exponential of its logarithm, almost everywhere.
  have hpos : ∀ᵐ x ∂P, Real.exp (Real.log (betaGasWeight n β V x)) = betaGasWeight n β V x :=
    (ae_injective_pi fun _ : Fin n ↦ μ).mono fun x hx ↦
      Real.exp_log (betaGasWeight_pos n β V hx)
  have hlint : ∫⁻ x, ENNReal.ofReal (exp (Real.log (betaGasWeight n β V x))) ∂P[|A] =
      (P A)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂P := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure]
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (hpos.mono fun x hx ↦ congrArg ENNReal.ofReal hx))
  rw [hint, hlint] at hJ
  calc P A * ENNReal.ofReal (exp ((P A).toReal⁻¹ *
        ∫ x in A, Real.log (betaGasWeight n β V x) ∂P))
      ≤ P A * ((P A)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂P) := by gcongr
    _ = ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂P := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 hPA, one_mul]
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) ∂(c ^ n • volume) :=
        lintegral_mono' (Measure.restrict_mono le_rfl (by
          simpa using Measure.pi_le_pow_card_smul_volume (ι := Fin n) hc hμ)) le_rfl
    _ = c ^ n * ∫⁻ x in A, ENNReal.ofReal (betaGasWeight n β V x) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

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
    setIntegral_abs_comp_le (measurePreserving_eval (fun _ : Fin n ↦ μ) i) hV B K
  have hbL {i j : Fin n} (hij : i ≠ j) : ∫ x in B, |(Real.log |x i - x j|)| ∂P ≤ tL + K * q :=
    setIntegral_abs_comp_le (measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij) hlog B K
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
    filter_upwards [ae_injective_pi fun _ : Fin n ↦ μ] with x hx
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
    simpa using ((tendsto_integral_max_abs_sub hV).add
      (tendsto_integral_max_abs_sub hlog)).const_mul |β|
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
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := hμ univ
    simp at h
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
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
    have hp0 : P n (A n) ≠ 0 := hn.ne'
    have hpt : P n (A n) ≠ ∞ := measure_ne_top _ _
    have hqpos : 0 < q n := ENNReal.toReal_pos hp0 hpt
    have hb := pi_mul_ofReal_exp_le_pow_mul_setLIntegral_betaGasWeight (β := β) hc hμ hV hlog
      (n + 1) hp0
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
    have hε : ((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) = (N n ^ 2)⁻¹ := by
      simp [N]
    have hrε : r n / ((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) =
        -(N n * Real.log c.toReal) + Real.log (q n) +
          (q n)⁻¹ * ∫ x in A n, f n x ∂P n := by
      have hN0 := (hN n).ne'
      have hq0 := hqpos.ne'
      rw [hε, div_inv_eq_mul, hJ]
      simp only [r]
      field_simp
    rw [hrε]
    have hpow : c ^ (n + 1) = ENNReal.ofReal (exp (N n * Real.log c.toReal)) := by
      rw [show N n = ((n + 1 : ℕ) : ℝ) from rfl, Real.exp_natCast_mul, Real.exp_log hcr,
        ENNReal.ofReal_pow hcr.le, ENNReal.ofReal_toReal hc]
    have hkey : ENNReal.ofReal (exp (-(N n * Real.log c.toReal) + Real.log (q n) +
          (q n)⁻¹ * ∫ x in A n, f n x ∂P n)) * c ^ (n + 1) =
        P n (A n) * ENNReal.ofReal (exp ((q n)⁻¹ * ∫ x in A n, f n x ∂P n)) := by
      rw [hpow, ← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      rw [show -(N n * Real.log c.toReal) + Real.log (q n) +
          (q n)⁻¹ * ∫ x in A n, f n x ∂P n + N n * Real.log c.toReal =
          Real.log (q n) + (q n)⁻¹ * ∫ x in A n, f n x ∂P n by ring,
        Real.exp_add, Real.exp_log hqpos]
    refine (ENNReal.mul_le_mul_iff_left (pow_ne_zero (n + 1) hc0)
      (ENNReal.pow_ne_top (n := n + 1) hc)).mp ?_
    rw [hkey]
    exact hb.trans_eq (mul_comm _ _)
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

end ProductLaw

/-- **Local lower bound at a measure with a bounded density.** Let `V` have kernel bounded below
and let a probability measure `μ ≤ c • volume`, for a finite `c`, integrate `V` and the pair
logarithm. Then every neighbourhood `U` of `μ` has, under the law of the empirical measure of the
unnormalized beta gas of `N = n + 1` particles, liminf rate at speed `N²` at least
`-(β / 2) E_V(μ)`. -/
theorem le_liminf_betaGasWeight_of_mem_nhds {μ : ProbabilityMeasure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : (μ : Measure ℝ) ≤ c • volume) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ).toMeasure)
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop := by
  have : NullSingletonClass (μ : Measure ℝ) :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (measure_eq_zero_iff_ae_notMem.mp
      (Measure.prod_graph_eq_zero (ν := μ.toMeasure) measurable_id)).mono fun _ hz h ↦ hz h.symm
  rw [logarithmicEnergy_eq_integral_sub μ ha hV hlog hne, ← EReal.coe_mul]
  rw [ProbabilityMeasure.toMeasure_prod] at hlog ⊢
  set A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ) := fun _ ↦ empiricalMeasureOfFintype ⁻¹' interior U
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (isOpen_interior.preimage continuous_empiricalMeasureOfFintype).measurableSet
  have hA1 := tendsto_pi_empiricalMeasureOfFintype_preimage_nhds μ
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  refine (le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight hc hμ hV hlog hA hA1).trans
    (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ ?_))
  rw [← withDensity_apply _ (hA n)]
  exact (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _).trans
    (measure_mono interior_subset)

end TauCeti.Probability
