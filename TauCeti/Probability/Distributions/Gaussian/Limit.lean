/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Almost sure limits of Gaussian random variables and processes

An almost sure limit of Gaussian random variables is Gaussian, and an almost sure limit (at every
index) of Gaussian processes is a Gaussian process. Neither the approximating variables nor the
limit need be centred, and the limit law may be degenerate (a Dirac mass). Gaussian processes
built as almost surely convergent random series, such as random power series with independent
Gaussian coefficients, are Gaussian by these results.

## Main statements

* `ProbabilityTheory.hasGaussianLaw_of_ae_tendsto`: if `X i` has a Gaussian law for every `i`
  and `X i → Y` almost surely along a countably generated filter, then `Y` has a Gaussian law.
* `ProbabilityTheory.isGaussianProcess_of_ae_tendsto`: if the processes `X i` are Gaussian and
  `X i t → Y t` almost surely for every index `t`, then `Y` is a Gaussian process.

## Implementation notes

For real variables, almost sure convergence implies convergence in distribution, so the
characteristic functions `exp (i t mₙ - vₙ t² / 2)` of the laws `N(mₙ, vₙ)` converge pointwise to
the characteristic function `φ` of the law of the limit. Taking absolute values at a point
`t ≠ 0` where `φ t ≠ 0` shows that the variances `vₙ` converge to some `v`. The means are bounded:
the variables are almost surely uniformly bounded along the sequence, so for some `K` each `Xₙ`
lies in `[-K, K]` with probability more than `1/2`, which by Chebyshev's inequality bounds
`|mₙ|`. Along a subsequence on which `mₙ → m`, the characteristic functions converge to that of
`N(m, v)`, which is therefore the law of the limit. The general case reduces to the real case
through continuous linear forms, and the case of processes to finite families of indices.

## References

* S. Janson, *Gaussian Hilbert Spaces*, Cambridge University Press, 1997, Chapter 1, for limits of
  Gaussian variables.
-/

public section

open MeasureTheory Filter Topology Complex

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A real Gaussian variable of variance at most `V` lying in `[-K, K]` with probability more than
`1/2` has mean at most `K + √(2V) + 1` in absolute value (Chebyshev's inequality). -/
private lemma abs_integral_le_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X P) {K V : ℝ}
    (hV : Var[X; P] ≤ V) (hK : 2⁻¹ < P {ω | |X ω| ≤ K}) :
    |P[X]| ≤ K + (√(2 * V) + 1) := by
  have := hX.isProbabilityMeasure
  set C := √(2 * V) + 1
  have hC0 : 0 < C := by positivity
  have hVC : Var[X; P] / C ^ 2 < 2⁻¹ := by
    have hV0 : 0 ≤ V := (variance_nonneg X P).trans hV
    have h2V := Real.sq_sqrt (by positivity : 0 ≤ 2 * V)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (2 * V)]
  by_contra! h
  have hsub : {ω | |X ω| ≤ K} ⊆ {ω | C ≤ |X ω - P[X]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := abs_sub_abs_le_abs_sub (P[X]) (X ω)
    rw [abs_sub_comm] at this
    linarith
  have hlt : ENNReal.ofReal (Var[X; P] / C ^ 2) < 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hVC
  exact (hK.trans_le ((measure_mono hsub).trans
    (meas_ge_le_variance_div_sq hX.memLp_two hC0))).trans hlt |>.false

/-- Almost surely convergent real Gaussian variables with bounded variances have bounded means. -/
private lemma exists_forall_abs_integral_le {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, HasGaussianLaw (X n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) {V : ℝ}
    (hV : ∀ n, Var[X n; P] ≤ V) :
    ∃ C, ∀ n, |P[X n]| ≤ C := by
  have := (hX 0).isProbabilityMeasure
  -- `A K` is the event that the whole sequence stays in `[-K, K]`.
  let A : ℕ → Set Ω := fun K ↦ {ω | ∀ n, |X n ω| ≤ K}
  have hA : Monotone A := fun K L hKL ω hω n ↦ (hω n).trans (by exact_mod_cast hKL)
  -- A convergent sequence is bounded, so almost surely the sequence lies in some `A K`.
  have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ K, A K := by
    filter_upwards [hlim] with ω h
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_norm_le
    obtain ⟨K, hK⟩ := exists_nat_ge C
    exact Set.mem_iUnion.2 ⟨K, fun n ↦ (hC _ ⟨n, rfl⟩).trans hK⟩
  have hU : P (⋃ K, A K) = 1 := by
    rw [measure_congr (ae_eq_univ.2 (ae_iff.1 hae)), measure_univ]
  obtain ⟨K, hK⟩ : ∃ K, 2⁻¹ < P (A K) :=
    ((tendsto_order.1 (tendsto_measure_iUnion_atTop hA)).1 _
      (hU ▸ ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).exists
  exact ⟨K + (√(2 * V) + 1), fun n ↦ abs_integral_le_of_hasGaussianLaw (hX n) (hV n)
    (hK.trans_le (measure_mono fun ω hω ↦ hω n))⟩

/-- If the characteristic functions of the laws `N(mₙ, vₙ)` converge pointwise to a continuous
function `φ` with `φ 0 = 1`, then the variances `vₙ` converge. -/
private lemma exists_tendsto_of_tendsto_cexp {m v : ℕ → ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφ0 : φ 0 = 1)
    (h : ∀ t : ℝ, Tendsto (fun n ↦ cexp (t * m n * I - v n * t ^ 2 / 2)) atTop (𝓝 (φ t))) :
    ∃ V, Tendsto v atTop (𝓝 V) := by
  obtain ⟨t, ht0, htφ⟩ : ∃ t : ℝ, t ≠ 0 ∧ φ t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), φ t ≠ 0 :=
      nhdsWithin_le_nhds (hφ.continuousAt.eventually_ne (by simp [hφ0]))
    exact (h1.and self_mem_nhdsWithin).exists.imp fun t ht ↦ ⟨ht.2, ht.1⟩
  have hlog : Tendsto (fun n ↦ -(v n * t ^ 2 / 2)) atTop (𝓝 (Real.log ‖φ t‖)) := by
    refine ((Real.continuousAt_log (norm_ne_zero_iff.2 htφ)).tendsto.comp
      ((continuous_norm.tendsto _).comp (h t))).congr fun n ↦ ?_
    simp [Complex.norm_exp, sq]
  refine ⟨-2 / t ^ 2 * Real.log ‖φ t‖, (hlog.const_mul _).congr fun n ↦ ?_⟩
  field_simp

/-- An almost sure limit of real Gaussian variables is Gaussian. -/
private lemma hasGaussianLaw_of_ae_tendsto_real {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, HasGaussianLaw (X n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    HasGaussianLaw Y P := by
  have := (hX 0).isProbabilityMeasure
  have hY : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hX n).aemeasurable) hlim
  have hcf : ∀ t, Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop (𝓝 (charFun (P.map Y) t)) :=
    ((tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aemeasurable.aestronglyMeasurable)
      hlim).tendstoInDistribution fun n ↦ (hX n).aemeasurable).tendsto_charFun
  set m : ℕ → ℝ := fun n ↦ P[X n]
  set v : ℕ → ℝ := fun n ↦ Var[X n; P]
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ variance_nonneg _ _
  have hlaw : ∀ n t, charFun (P.map (X n)) t = cexp (t * m n * I - v n * t ^ 2 / 2) := by
    intro n t
    rw [(hX n).map_eq_gaussianReal, charFun_gaussianReal, Real.coe_toNNReal _ (hv0 n)]
  obtain ⟨V, hV⟩ := exists_tendsto_of_tendsto_cexp (continuous_charFun (μ := P.map Y)) (by simp)
    fun t ↦ by simpa only [hlaw] using hcf t
  obtain ⟨W, hW⟩ := hV.bddAbove_range
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_le hX hlim fun n ↦ hW ⟨n, rfl⟩
  obtain ⟨M, -, φ, hφ, hM⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-C) C)
    fun n ↦ Set.mem_Icc.2 (abs_le.1 (hC n))
  have hV0 : 0 ≤ V := ge_of_tendsto' hV hv0
  have hμ : P.map Y = gaussianReal M V.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦
      tendsto_nhds_unique ((hcf t).comp hφ.tendsto_atTop) ?_)
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hV0]
    simp_rw [Function.comp_def, hlaw]
    have hm : Tendsto (fun k ↦ (m (φ k) : ℂ)) atTop (𝓝 (M : ℂ)) :=
      (continuous_ofReal.tendsto M).comp hM
    have hv : Tendsto (fun k ↦ (v (φ k) : ℂ)) atTop (𝓝 (V : ℂ)) :=
      (continuous_ofReal.tendsto V).comp (hV.comp hφ.tendsto_atTop)
    exact (((hm.const_mul (t : ℂ)).mul_const I).sub ((hv.mul_const _).div_const 2)).cexp
  exact ⟨hY, by rw [hμ]; infer_instance⟩

/-- **Almost sure limits of Gaussian random variables are Gaussian.** If `X i` has a Gaussian law
for every `i` and `X i → Y` almost surely along a nontrivial countably generated filter, then `Y`
has a Gaussian law. The variables need not be centred, and the law of `Y` may be degenerate. -/
theorem hasGaussianLaw_of_ae_tendsto {ι E : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {X : ι → Ω → E} {Y : Ω → E} (hX : ∀ i, HasGaussianLaw (X i) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun i ↦ X i ω) l (𝓝 (Y ω))) :
    HasGaussianLaw Y P := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hY : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae l (fun i ↦ (hX i).aemeasurable) hlim
  refine ⟨hY, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hY]
  refine (hasGaussianLaw_of_ae_tendsto_real
    (fun n ↦ (hX (u n)).map_of_measurable L L.continuous.measurable) ?_).isGaussian_map
  filter_upwards [hlim] with ω hω
  exact (L.continuous.tendsto _).comp (hω.comp hu)

/-- **Almost sure limits of Gaussian processes are Gaussian.** If the processes `X i` are Gaussian
and `X i t → Y t` almost surely for every index `t`, along a nontrivial countably generated filter,
then `Y` is a Gaussian process. The processes need not be centred, and the finite-dimensional laws
of `Y` may be degenerate. -/
theorem isGaussianProcess_of_ae_tendsto {ι T E : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] {X : ι → T → Ω → E} {Y : T → Ω → E}
    (hX : ∀ i, IsGaussianProcess (X i) P)
    (hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun i ↦ X i t ω) l (𝓝 (Y t ω))) :
    IsGaussianProcess Y P where
  hasGaussianLaw I := by
    refine hasGaussianLaw_of_ae_tendsto (l := l) (fun i ↦ (hX i).hasGaussianLaw I) ?_
    filter_upwards [ae_all_iff.2 fun t : I ↦ hlim t] with ω hω
    exact tendsto_pi_nhds.2 hω

end ProbabilityTheory
