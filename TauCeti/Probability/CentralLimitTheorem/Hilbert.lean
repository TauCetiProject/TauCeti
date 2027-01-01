/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Probability.Independence.IdenticallyDistributed
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Tight.Convergence
import TauCeti.MeasureTheory.Measure.Tight.FiniteDimensional
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Covariance.Map
import TauCeti.Probability.Moments.Sample.Mean

/-!
# The central limit theorem in a separable Hilbert space

Let `X 0, X 1, …` be independent, identically distributed random elements of a separable real
Hilbert space `H` with `E ‖X 0‖² < ∞` and mean `m`. The normalized sums
`n^(-1/2) (X 0 + ⋯ + X (n - 1) - n m)` converge in distribution to the centred Gaussian measure on
`H` with the covariance of `X 0`. The covariance may be degenerate.

The second moment of the image of a normalized sum under a continuous linear map `T` is at most
that of `T (X 0 - m)`. With `T` the identity, and with `T` the projections onto the orthogonal
complements of an increasing sequence of finite-dimensional subspaces with dense union, Chebyshev's
inequality shows that the laws of the normalized sums are tight
(`TauCeti.isTightMeasureSet_iff_forall_exists_finiteDimensional`). By the central limit theorem on
the real line their characteristic functions converge to `t ↦ exp (-Cov(t, t) / 2)`, and for tight
families this implies weak convergence. In particular the limit exists: the theorem provides, for
every law with finite second moment, a Gaussian measure with the same covariance.

Square-integrable random elements take almost all their values in a separable closed subspace.
Therefore tightness and the existence of the limit hold in every real Hilbert space `H`.
Separability of `H` is assumed only where the Gaussian limit is given in advance.

## Main results

* `MeasureTheory.MemLp.isTightMeasureSet_range_map_inv_sqrt_smul_sum_sub`: the laws of the
  normalized sums are tight under pairwise independence.
* `MeasureTheory.MemLp.exists_isGaussian_tendstoInDistribution_inv_sqrt_smul_sum_sub`: the sums
  after normalization converge in distribution to a centred Gaussian with the covariance of `X 0`.
* `TauCeti.tendstoInDistribution_inv_sqrt_smul_sum_sub_hilbert`: the central limit theorem, for any
  given random element whose law is the centred Gaussian measure with the covariance of `X 0`.
* `TauCeti.IsIndependentIdenticallyDistributed.tendstoInDistribution_hilbert_clt`: the same for a
  sample from a law `ν`, with the limit given by its covariance operator.
* `TauCeti.exists_isGaussian_covarianceBilin_eq`: every probability measure on `H` has the
  covariance of a centred Gaussian measure.

## References

* T. Hsing, R. Eubank, *Theoretical Foundations of Functional Data Analysis, with an Introduction
  to Linear Operators*, Wiley, 2015, Theorems 7.7.5 and 7.7.6, pp. 209–210.
* B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
  `CKSD/Nonparametric/HighDimensional/HilbertCLT.lean`, whose proof is followed here.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace TauCeti

variable {Ω Ω' H : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] {X : ℕ → Ω → H}

omit [IsProbabilityMeasure P] [CompleteSpace H] in
private theorem aemeasurable_inv_sqrt_smul_sum_sub (hX : MemLp (X 0) 2 P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) P :=
  (((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    ((hident k).memLp_iff.2 hX).aestronglyMeasurable).sub
      aestronglyMeasurable_const).const_smul _).aemeasurable

/-- The second moment of the image of a normalized sum under a continuous linear map `T` is at most
that of `T (X 0 - E X 0)`, with equality for `n ≥ 1`. -/
private theorem memLp_and_integral_norm_sq_le (hX : MemLp (X 0) 2 P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (T : H →L[ℝ] H) (n : ℕ) :
    MemLp (fun ω ↦ T ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))) 2 P ∧
      ∫ ω, ‖T ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))‖ ^ 2 ∂P ≤
        ∫ ω, ‖T (X 0 ω - P[X 0])‖ ^ 2 ∂P := by
  have hc : Continuous fun x ↦ T (x - P[X 0]) := by fun_prop
  have hY (k : ℕ) : IdentDistrib (fun ω ↦ T (X k ω - P[X 0])) (fun ω ↦ T (X 0 ω - P[X 0])) P P :=
    (hident k).comp hc.measurable
  have h0 : MemLp (fun ω ↦ T (X 0 ω - P[X 0])) 2 P := T.comp_memLp' (hX.sub (memLp_const _))
  have hYL (k : ℕ) : MemLp (fun ω ↦ T (X k ω - P[X 0])) 2 P := (hY k).memLp_iff.2 h0
  have hmean (k : ℕ) : ∫ ω, T (X k ω - P[X 0]) ∂P = 0 := by
    have hi := hX.integrable one_le_two
    rw [(hY k).integral_eq,
      T.integral_comp_comm (φ := fun ω ↦ X 0 ω - P[X 0]) (hi.sub (integrable_const _)),
      integral_sub hi (integrable_const _)]
    simp
  have heq (ω : Ω) : T ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) =
      (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, T (X k ω - P[X 0]) := by
    simp [Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [heq]
  refine ⟨(memLp_finsetSum _ fun k _ ↦ hYL k).const_smul _, ?_⟩
  simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt n.cast_nonneg]
  rw [integral_const_mul, integral_norm_sum_sq_of_pairwise_indepFun (fun k _ ↦ hYL k)
    (fun k _ ↦ hmean k) fun i _ j _ hij ↦ (hindep hij).comp hc.measurable hc.measurable,
    Finset.sum_congr rfl fun k _ ↦ (hY k).norm.pow.integral_eq, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) (inv_mul_le_one)

/-- Chebyshev's inequality for the image of a normalized sum under a continuous linear map. -/
private theorem map_setOf_lt_norm_le (hX : MemLp (X 0) 2 P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (T : H →L[ℝ] H) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    P.map (fun ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))
        {x | r < ‖T x‖} ≤ ENNReal.ofReal ((∫ ω, ‖T (X 0 ω - P[X 0])‖ ^ 2 ∂P) / r ^ 2) := by
  obtain ⟨hL, hle⟩ := memLp_and_integral_norm_sq_le hX hindep hident T n
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_inv_sqrt_smul_sum_sub hX hident n)
    (measurableSet_lt measurable_const (by fun_prop))]
  exact meas_gt_le_div_sq_of_integral_sq_le hL.norm.integrable_sq hle hr

/-- **Tightness of normalized sums in a Hilbert space.** For pairwise independent,
identically distributed, square-integrable random elements `X i` of a Hilbert space, the laws of
`n^(-1/2) (∑_{k < n} X k - n E X 0)`, `n = 0, 1, …`, form a tight set. -/
theorem _root_.MeasureTheory.MemLp.isTightMeasureSet_range_map_inv_sqrt_smul_sum_sub
    (hX : MemLp (X 0) 2 P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map fun ω ↦
      (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) := by
  rw [isTightMeasureSet_iff_forall_exists_finiteDimensional ℝ]
  simp only [Set.forall_mem_range]
  refine ⟨fun ε hε ↦ ?_, fun r hr ε hε ↦ ?_⟩
  · have hlim : Tendsto (fun R : ℝ ↦ ENNReal.ofReal
        ((∫ ω, ‖ContinuousLinearMap.id ℝ H (X 0 ω - P[X 0])‖ ^ 2 ∂P) / R ^ 2)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (two_ne_zero' ℕ)))
    obtain ⟨R, hR, hR0⟩ := ((hlim.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
    exact ⟨R, fun n ↦ (map_setOf_lt_norm_le hX hindep hident (.id ℝ H) n hR0).trans hR⟩
  · have hL := hX.sub (memLp_const P[X 0])
    obtain ⟨S, hS, hXS⟩ := hL.aestronglyMeasurable.isSeparable_ae_range
    obtain ⟨V, hVf, -, hV⟩ := hS.exists_monotone_finiteDimensional_tendsto_starProjection (𝕜 := ℝ)
    -- The second moment of the distance from `X 0 - E X 0` to `V j` tends to `0`.
    have hlim : Tendsto (fun j ↦ ∫ ω, ‖(V j)ᗮ.starProjection (X 0 ω - P[X 0])‖ ^ 2 ∂P) atTop
        (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := P)]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X 0 ω - P[X 0]‖ ^ 2)
        (fun j ↦ (ContinuousLinearMap.comp_memLp' _ hL).norm.aestronglyMeasurable.pow 2)
        hL.norm.integrable_sq (fun j ↦ .of_forall fun ω ↦ ?_) (hXS.mono fun ω hω ↦ ?_)
      · rw [norm_pow, norm_norm]
        gcongr
        exact Submodule.norm_starProjection_apply_le _ _
      · have := (tendsto_const_nhds (x := X 0 ω - P[X 0])).sub
          (hV (X 0 ω - P[X 0]) (subset_closure hω))
        simpa [Submodule.starProjection_orthogonal_val] using this.norm.pow 2
    have hlim' := ENNReal.tendsto_ofReal (hlim.div_const (r ^ 2))
    rw [zero_div, ENNReal.ofReal_zero] at hlim'
    obtain ⟨j, hj⟩ := (hlim'.eventually_le_const hε).exists
    refine ⟨V j, hVf j, fun n ↦ le_trans (measure_mono fun x hx ↦ ?_)
      ((map_setOf_lt_norm_le hX hindep hident _ n hr).trans hj)⟩
    rwa [Set.mem_ofPred_eq, ← Submodule.dist_starProjection_eq_infDist, dist_eq_norm,
      ← Submodule.starProjection_orthogonal_val] at hx

/-- The characteristic functions of the normalized sums converge to that of the centred Gaussian
measure with the covariance of `X 0`, by the central limit theorem on the real line. -/
private theorem tendsto_charFun_map_inv_sqrt_smul_sum_sub (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (t : H) :
    Tendsto (fun n : ℕ ↦ charFun (P.map fun ω ↦
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) t) atTop
      (𝓝 (Complex.exp (-(covarianceBilin (P.map (X 0)) t t : ℂ) / 2))) := by
  have hm : Measurable fun x : H ↦ ⟪t, x⟫ := by fun_prop
  have hXm := (hident 0).aemeasurable_fst
  have hvar : covarianceBilin (P.map (X 0)) t t = Var[fun ω ↦ ⟪t, X 0 ω⟫; P] := by
    rw [covarianceBilin_self hX.id_map,
      variance_map hm.aemeasurable hXm, Function.comp_def]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (X := fun k ω ↦ ⟪t, X k ω⟫)
    HasLaw.id (hX.const_inner t) (hindep.comp _ fun _ ↦ hm) fun k ↦ (hident k).comp hm
  have h := tendsto_charFun_apply_of_tendsto hclt.tendsto (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id, charFun_gaussianReal] at h
  convert h using 2
  · rename_i n
    rw [charFun_map_eq_charFun_map_inner_one (aemeasurable_inv_sqrt_smul_sum_sub hX hident n)]
    congr 2
    ext ω
    rw [real_inner_comm]
    simp [inner_smul_right, inner_sub_right, inner_sum, integral_inner (hX.integrable one_le_two)]
  · rw [hvar, Real.coe_toNNReal _ (variance_nonneg _ _)]
    simp [neg_div]

/-- **The central limit theorem in a separable Hilbert space.** Let `X 0, X 1, …` be independent,
identically distributed random elements of a separable Hilbert space with `E ‖X 0‖² < ∞`, and let
`Y` be a random element whose law is Gaussian with mean `0` and the covariance of `X 0`. Then
`n^(-1/2) (∑_{k < n} X k - n E X 0)` converges in distribution to `Y`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_sub_hilbert [SecondCountableTopology H]
    {G : Measure H} [IsGaussian G]
    (hG0 : ∫ x, x ∂G = 0) (hG : covarianceBilin G = covarianceBilin (P.map (X 0)))
    {Y : Ω' → H} (hY : HasLaw Y G P') (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))
      atTop Y (fun _ ↦ P) P' where
  forall_aemeasurable := aemeasurable_inv_sqrt_smul_sum_sub hX hident
  aemeasurable_limit := hY.aemeasurable
  tendsto := by
    refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_tendsto_charFun
      (by simpa only [Measure.coe_toProbabilityMeasure] using
        (hX.isTightMeasureSet_range_map_inv_sqrt_smul_sum_sub
          (fun _ _ hij ↦ hindep.indepFun hij) hident)) fun t ↦ ?_
    have h := tendsto_charFun_map_inv_sqrt_smul_sum_sub hX hindep hident t
    rw [← hG] at h
    simp only [Measure.coe_toProbabilityMeasure, hY.map_eq, IsGaussian.charFun_eq', id_eq, hG0,
      inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← neg_div]
    exact h

/-- The existence part of the central limit theorem in a separable space. -/
private theorem exists_isGaussian_tendstoInDistribution_of_secondCountable
    [SecondCountableTopology H] (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∃ (G : Measure H) (_ : IsGaussian G), ∫ x, x ∂G = 0 ∧
      covarianceBilin G = covarianceBilin (P.map (X 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
          (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))
        atTop id (fun _ ↦ P) G := by
  obtain ⟨G, hG, -⟩ := ProbabilityMeasure.exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun
    (l := atTop) (μ := fun n : ℕ ↦ (P.map fun ω ↦
      (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])).toProbabilityMeasure)
    (by simpa only [Measure.coe_toProbabilityMeasure] using
      (hX.isTightMeasureSet_range_map_inv_sqrt_smul_sum_sub
        (fun _ _ hij ↦ hindep.indepFun hij) hident))
    (φ := fun t ↦ Complex.exp (-(covarianceBilin (P.map (X 0)) t t : ℂ) / 2))
    fun t ↦ by simpa only [Measure.coe_toProbabilityMeasure] using
      tendsto_charFun_map_inv_sqrt_smul_sum_sub hX hindep hident t
  have hchar (t : H) : charFun (G : Measure H) t =
      Complex.exp (⟪t, (0 : H)⟫ * Complex.I - covarianceBilin (P.map (X 0)) t t / 2) := by
    simp [hG, neg_div]
  have hpos := isPosSemidef_covarianceBilin (μ := P.map (X 0))
  have hgauss : IsGaussian (G : Measure H) := isGaussian_iff_gaussian_charFun.2 ⟨0, _, hpos, hchar⟩
  obtain ⟨hG0, hGc⟩ := gaussian_charFun_congr 0 _ hpos hchar
  exact ⟨G, hgauss, hG0.symm, hGc.symm, tendstoInDistribution_inv_sqrt_smul_sum_sub_hilbert
    hG0.symm hGc.symm HasLaw.id hX hindep hident⟩

/-- **The central limit theorem in a Hilbert space, with existence of the limit.** For independent,
identically distributed random elements `X i` of a Hilbert space, separable or not, with
`E ‖X 0‖² < ∞`, the normalized sums `n^(-1/2) (∑_{k < n} X k - n E X 0)` converge in distribution to
a Gaussian measure with mean `0` and the covariance of `X 0`. -/
theorem _root_.MeasureTheory.MemLp.exists_isGaussian_tendstoInDistribution_inv_sqrt_smul_sum_sub
    (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∃ (G : Measure H) (_ : IsGaussian G), ∫ x, x ∂G = 0 ∧
      covarianceBilin G = covarianceBilin (P.map (X 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
          (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))
        atTop id (fun _ ↦ P) G := by
  -- The `X i` take values in a separable closed subspace `V`, and `L` projects onto it.
  obtain ⟨V, hVc, hVs, hXV⟩ := exists_isClosed_isSeparable_submodule_ae_mem (R := ℝ)
    fun k ↦ ((hident k).memLp_iff.2 hX).aestronglyMeasurable
  have : SecondCountableTopology V := hVs.secondCountableTopology
  have : CompleteSpace V := hVc.completeSpace_coe
  let L : H →L[ℝ] V := V.orthogonalProjectionOnto
  have hLX (k : ℕ) : ∀ᵐ ω ∂P, (L (X k ω) : H) = X k ω :=
    (hXV k).mono fun ω hω ↦
      (V.starProjection_apply _).symm.trans (Submodule.starProjection_eq_self_iff.2 hω)
  have hLX2 : MemLp (fun ω ↦ L (X 0 ω)) 2 P := L.comp_memLp' hX
  obtain ⟨G, hG, hG0, hGc, hlim⟩ := exists_isGaussian_tendstoInDistribution_of_secondCountable
    (X := fun k ω ↦ L (X k ω)) hLX2 (hindep.comp _ fun _ ↦ L.measurable)
    fun k ↦ (hident k).comp L.measurable
  have hG2 : MemLp id 2 G := IsGaussian.memLp_two_id
  have hmean : P[X 0] = ((∫ ω, L (X 0 ω) ∂P : V) : H) := by
    refine (integral_congr_ae (hLX 0)).symm.trans ?_
    simpa only [Submodule.subtypeL_apply] using
      V.subtypeL.integral_comp_comm (hLX2.integrable one_le_two)
  refine ⟨G.map V.subtypeL, inferInstance, ?_, ?_, ?_⟩
  · rw [(hG2.integrable one_le_two).integral_id_map, hG0, map_zero]
  · have hX0 : P.map (X 0) = (P.map fun ω ↦ L (X 0 ω)).map V.subtypeL := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLX2.aemeasurable]
      simp only [Function.comp_def, Submodule.subtypeL_apply]
      exact (Measure.map_congr (hLX 0)).symm
    ext x y
    rw [hX0, hG2.covarianceBilin_map,
      hLX2.id_map.covarianceBilin_map, hGc]
  · have h := (hlim.continuous_comp V.subtypeL.continuous).congr
      (Y := fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0]))
      (fun n ↦ by filter_upwards [ae_all_iff.2 hLX] with ω hω using by simp [hω, hmean]) .rfl
    exact ⟨h.forall_aemeasurable, aemeasurable_id, by simpa using h.tendsto⟩

/-- Every probability measure on a Hilbert space has the covariance of a Gaussian measure
with mean `0`. Without a finite second moment the covariance is `0` by convention. -/
theorem exists_isGaussian_covarianceBilin_eq (ν : Measure H) [IsProbabilityMeasure ν] :
    ∃ G : Measure H, IsGaussian G ∧ ∫ x, x ∂G = 0 ∧ covarianceBilin G = covarianceBilin ν := by
  by_cases hν : MemLp id 2 ν
  · have hpres (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
    obtain ⟨G, hG, hG0, hGc, -⟩ :=
      MemLp.exists_isGaussian_tendstoInDistribution_inv_sqrt_smul_sum_sub
        (X := fun i (ω : ℕ → H) ↦ ω i) (hν.comp_measurePreserving (hpres 0))
        (Probability.iIndepFun_eval_infinitePi _) fun i ↦ ν.identDistrib_eval_infinitePi i 0
    exact ⟨G, hG, hG0, hGc.trans (by rw [(hpres 0).map_eq])⟩
  · refine ⟨Measure.dirac 0, inferInstance, by simp, ?_⟩
    rw [covarianceBilin_of_not_memLp hν]
    ext x y
    rw [covarianceBilin_apply (memLp_dirac eNorm_lt_top)]
    simp

/-- **The central limit theorem for a sample in a separable Hilbert space.** Let `X 0, X 1, …` be
independent with common law `ν`, a law with finite second moment and mean `m`, and let `G` be the
Gaussian measure with mean `0` whose covariance operator is that of `ν`, the operator of second
moments of `x - m`. Then `n^(-1/2) ∑_{i < n} (X i - m)` converges in distribution to `G`. -/
theorem IsIndependentIdenticallyDistributed.tendstoInDistribution_hilbert_clt {ν G : Measure H}
    [SecondCountableTopology H] [IsGaussian G] (h : IsIndependentIdenticallyDistributed P X ν)
    (hν : MemLp id 2 ν) (hG0 : ∫ x, x ∂G = 0)
    (hG : covarianceOperator G = covarianceOperator (ν.map fun x ↦ x - ∫ y, y ∂ν)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, (X i ω - ∫ y, y ∂ν))
      atTop id (fun _ ↦ P) G := by
  have := h.isProbabilityMeasure 0
  have hcov : covarianceBilin G = covarianceBilin (P.map (X 0)) := by
    ext x y
    rw [h.map_eq, ← inner_centeredCovariance_id_eq_covarianceBilin,
      ← inner_centeredCovariance_id_eq_covarianceBilin, centeredCovariance_def,
      centeredCovariance_def]
    simp [hG0, hG]
  have hmean : P[X 0] = ∫ y, y ∂ν := (h.hasLaw 0).integral_eq
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_hilbert (X := X) hG0 hcov HasLaw.id
    (hν.comp_measurePreserving ⟨h.measurable 0, h.map_eq 0⟩) h.iIndepFun
    fun i ↦ (h.hasLaw i).identDistrib (h.hasLaw 0)
  simpa [hmean, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ] using hclt

end TauCeti
