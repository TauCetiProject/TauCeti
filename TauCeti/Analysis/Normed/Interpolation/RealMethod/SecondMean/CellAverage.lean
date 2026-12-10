/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.CellAverage
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Integral.Average

/-!
# The second mean of simple functions in the Bochner couple: the lower bound

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i` of finite measure and
`x i ∈ X₀ + X₁`, the `Lᵖ(μ)` seminorm of the function equal to the fibre second mean `M(x i)` on
`A i` and to zero off the cells, that is `(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`, is at
most the second mean of the simple function `∑ i, 𝟙_{A i} x i` in the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` (`TauCeti.CompatibleCouple.bochnerCouple`). The measure is
arbitrary and both endpoint exponents may be infinite.

This is one half of the identity of the second mean on simple functions, which is the step in
the isometry `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))_{θ, p₀, p₁} ≃ Lᵖ(μ; (X₀, X₁)_{θ, p₀, p₁})` of real
interpolation of Bochner spaces where the two integrals are interchanged.

## The argument

Averaging over a cell `A i` of positive measure, `f ↦ ⨍_{A i} f`, is a compatible pair of
bounded linear maps from the Bochner couple to `(X₀, X₁)` taking `∑ j, 𝟙_{A j} x j` to `x i`.
Applied to a mean representation `u` of the simple function, it gives mean representations `uᵢ`
of the `x i`.
By the product formula for the second mean, `M(x i) ≤ aᵢ ^ (1 - θ) bᵢ ^ θ`, where `aᵢ` and `bᵢ` are
the two weighted norms of `uᵢ`. Hölder's inequality in `Lᵖ(μ)` reduces the claim to bounding the
`L^{p₀}(μ)` norm of the cell function of the `aᵢ` by the first weighted norm of `u`, and likewise
for the `bᵢ`. These are mixed-norm inequalities for cell averages
(`TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le`): averaging over disjoint cells
does not increase `Lᵖ` norms.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 and Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V ι α : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₀] [CompleteSpace X₁]
  {mα : MeasurableSpace α} {μ : Measure α} {C : CompatibleCouple 𝕜 X₀ X₁ V}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}

variable {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)

/-- Averaging over `A i` gives compatible maps from the Bochner couple to `(X₀, X₁)`. -/
private theorem fstToSum_setAverageLp_eq (i : ι) (x : (C.bochnerCouple p₀ p₁ μ).inter) :
    C.fstToSum (Set.setAverageLp (𝕜 := 𝕜) (A i) (hμA i).lt_top
        ((C.bochnerCouple p₀ p₁ μ).interFst x)) =
      C.sndToSum ((Set.setAverageLp (𝕜 := 𝕜) (A i) (hμA i).lt_top).comp
        (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL ((C.bochnerCouple p₀ p₁ μ).interSnd x)) := by
  have : IsFiniteMeasure (μ.restrict (A i)) := isFiniteMeasure_restrict.2 (hμA i)
  have hfg : ∀ᵐ a ∂μ, C.fstToSum (x.val.1 a) = C.sndToSum ((x.val.2 : Lp X₁ p₁ μ) a) := by
    filter_upwards [C.mem_bochnerCouple_inter_iff.1 x.property] with a ha
    exact C.sumSpace_ext (by rwa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum])
  simp only [interFst_apply, interSnd_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Set.setAverageLp_apply]
  have h₀ := (C.fstToSum.restrictScalars ℝ).average_comp_comm
    (((Lp.memLp x.val.1).restrict (A i)).integrable Fact.out)
  have h₁ := (C.sndToSum.restrictScalars ℝ).average_comp_comm
    (((Lp.memLp (x.val.2 : Lp X₁ p₁ μ)).restrict (A i)).integrable Fact.out)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at h₀ h₁
  rw [← h₀, ← h₁]
  exact average_congr (ae_restrict_of_ae hfg)

variable (C p₀ p₁) in
/-- Averaging over `A i`, as a map from the sum of the Bochner couple to `X₀ + X₁`. -/
private def bochnerSetAverage (i : ι) : (C.bochnerCouple p₀ p₁ μ).SumSpace →L[𝕜] C.SumSpace :=
  (C.bochnerCouple p₀ p₁ μ).sumLift
    (C.fstToSum.comp (Set.setAverageLp (𝕜 := 𝕜) (A i) (hμA i).lt_top))
    (C.sndToSum.comp ((Set.setAverageLp (𝕜 := 𝕜) (A i) (hμA i).lt_top).comp
      (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL))
    (fstToSum_setAverageLp_eq hμA i)

private theorem bochnerSetAverage_fstToSum (i : ι) (f : Lp X₀ p₀ μ) :
    C.bochnerSetAverage p₀ p₁ hμA i ((C.bochnerCouple p₀ p₁ μ).fstToSum f) =
      C.fstToSum (⨍ a in A i, f a ∂μ) := by
  refine ((C.bochnerCouple p₀ p₁ μ).sumLift_fstToSum _ _ _ f).trans ?_
  rw [ContinuousLinearMap.comp_apply, Set.setAverageLp_apply]

private theorem bochnerSetAverage_sndToSum (i : ι) (g : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    C.bochnerSetAverage p₀ p₁ hμA i ((C.bochnerCouple p₀ p₁ μ).sndToSum g) =
      C.sndToSum (⨍ a in A i, (g : Lp X₁ p₁ μ) a ∂μ) := by
  refine ((C.bochnerCouple p₀ p₁ μ).sumLift_sndToSum _ _ _ g).trans ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Set.setAverageLp_apply,
    Submodule.subtypeL_apply]

/-- Averaging over a cell `A i` of positive measure recovers the value `x i` of the simple
function `∑ j, 𝟙_{A j} x j`. -/
private theorem bochnerSetAverage_sum_bochnerIndicator (hd : Pairwise (Function.onFun Disjoint A))
    {i : ι} (hi : μ (A i) ≠ 0) [Fintype ι] (x : ι → C.SumSpace) :
    C.bochnerSetAverage p₀ p₁ hμA i (∑ j, C.bochnerIndicator p₀ p₁ (hA j) (hμA j) (x j)) = x i := by
  classical
  have h (j : ι) (u : C.SumSpace) :
      C.bochnerSetAverage p₀ p₁ hμA i (C.bochnerIndicator p₀ p₁ (hA j) (hμA j) u) =
        if j = i then u else 0 := by
    obtain ⟨y₀, y₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
    simp only [map_add, bochnerIndicator_fstToSum, bochnerIndicator_sndToSum,
      bochnerSetAverage_fstToSum, bochnerSetAverage_sndToSum, coe_bochnerUpperIndicatorL_apply]
    split_ifs with hji
    · subst hji
      rw [setAverage_indicatorConstLp_self _ _ hi, setAverage_indicatorConstLp_self _ _ hi]
    · rw [setAverage_indicatorConstLp_of_disjoint (hA i) _ _ (hd (Ne.symm hji)),
        setAverage_indicatorConstLp_of_disjoint (hA i) _ _ (hd (Ne.symm hji)), map_zero,
        map_zero, add_zero]
  simp [map_sum, h]

variable (C p₀ p₁) in
/-- Averaging over `A i`, as a map from the intersection of the Bochner couple to `X₀ ∩ X₁`. -/
private def interSetAverage (i : ι) : (C.bochnerCouple p₀ p₁ μ).inter →L[𝕜] C.inter :=
  (C.bochnerCouple p₀ p₁ μ).interMap (Set.setAverageLp (𝕜 := 𝕜) (A i) (hμA i).lt_top)
    ((Set.setAverageLp (𝕜 := 𝕜) (A i) (hμA i).lt_top).comp
      (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL)
    (fstToSum_setAverageLp_eq hμA i)

private theorem interFst_interSetAverage (i : ι) (y : (C.bochnerCouple p₀ p₁ μ).inter) :
    C.interFst (C.interSetAverage p₀ p₁ hμA i y) =
      ⨍ a in A i, (C.bochnerCouple p₀ p₁ μ).interFst y a ∂μ := by
  simp [interSetAverage, interFst_apply, Set.setAverageLp_apply]

private theorem interSnd_interSetAverage (i : ι) (y : (C.bochnerCouple p₀ p₁ μ).inter) :
    C.interSnd (C.interSetAverage p₀ p₁ hμA i y) =
      ⨍ a in A i, ((C.bochnerCouple p₀ p₁ μ).interSnd y : Lp X₁ p₁ μ) a ∂μ := by
  simp [interSetAverage, interSnd_apply, Set.setAverageLp_apply]

/-- Averaging a mean representation of `∑ j, 𝟙_{A j} x j` over a cell `A i` of positive measure
gives a mean representation of `x i`. -/
private theorem IsMeanRepresentation.interSetAverage [Fintype ι]
    (hd : Pairwise (Function.onFun Disjoint A)) {i : ι} (hi : μ (A i) ≠ 0) {x : ι → C.SumSpace}
    {u : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hu : (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation u
      (∑ j, C.bochnerIndicator p₀ p₁ (hA j) (hμA j) (x j))) :
    C.IsMeanRepresentation (fun t ↦ C.interSetAverage p₀ p₁ hμA i (u t)) (x i) := by
  rw [← bochnerSetAverage_sum_bochnerIndicator (C := C) (p₀ := p₀) (p₁ := p₁) hA hμA hd hi x]
  exact IsMeanRepresentation.interMap (C.bochnerCouple p₀ p₁ μ) _ _
    (fstToSum_setAverageLp_eq hμA i) hu

include hA in
/-- The cell function of the first weighted norms of the cell averages of a representation is
bounded in `L^{p₀}(μ)` by its first weighted norm. -/
private theorem eLpNorm_sum_indicator_meanENormFst_le [Fintype ι]
    (hd : Pairwise (Function.onFun Disjoint A)) {u : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hu : AEStronglyMeasurable u multHaar) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator
        (fun _ ↦ C.meanENormFst θ p₀ fun t ↦ C.interSetAverage p₀ p₁ hμA i (u t)) s) p₀ μ ≤
      (C.bochnerCouple p₀ p₁ μ).meanENormFst θ p₀ u := by
  simpa only [meanENormFst_def, interFst_interSetAverage] using
    eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le (ν := multHaar) hA hμA hd
      (w := fun t : ℝ ↦ t ^ (-θ)) (measurable_id.pow_const _).aestronglyMeasurable
      ((C.bochnerCouple p₀ p₁ μ).interFst.continuous.comp_aestronglyMeasurable hu)

include hA in
/-- The cell function of the second weighted norms of the cell averages of a representation is
bounded in `L^{p₁}(μ)` by its second weighted norm. -/
private theorem eLpNorm_sum_indicator_meanENormSnd_le [Fintype ι]
    (hd : Pairwise (Function.onFun Disjoint A)) {u : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hu : AEStronglyMeasurable u multHaar) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator
        (fun _ ↦ C.meanENormSnd θ p₁ fun t ↦ C.interSetAverage p₀ p₁ hμA i (u t)) s) p₁ μ ≤
      (C.bochnerCouple p₀ p₁ μ).meanENormSnd θ p₁ u := by
  simpa only [meanENormSnd_def, interSnd_interSetAverage, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.norm_coe] using
    eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le (ν := multHaar) hA hμA hd
      (w := fun t : ℝ ↦ t ^ (1 - θ)) (measurable_id.pow_const _).aestronglyMeasurable
      (((bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL.comp
        (C.bochnerCouple p₀ p₁ μ).interSnd).continuous.comp_aestronglyMeasurable hu)

/-- **The second mean of a simple function in the Bochner couple, lower bound.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i`
of finite measure and `x i` in the sum `X₀ + X₁`, the `Lᵖ(μ)` seminorm of the function equal to
the fibre second mean of `x i` on `A i` and to zero off the cells, that is
`(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`, is at most the second mean of
`∑ i, 𝟙_{A i} x i` in the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`. -/
theorem eLpNorm_sum_indicator_secondMean_le [Fintype ι] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ ≤
      (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
  have hp₀ : p₀ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne'
  have hp₁ : p₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne'
  have hpd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A := fun i _ k _ hik ↦ hd hik
  rw [secondMean_eq_iInf_mul (C := C.bochnerCouple p₀ p₁ μ) hθ hp₀ hp₁]
  refine le_iInf₂ fun u hu ↦ ?_
  have hcell (c : ι → ℝ≥0∞) :
      AEStronglyMeasurable (fun s ↦ ∑ i, (A i).indicator (fun _ ↦ c i) s) μ :=
    (measurable_sum_indicator_const (fun i _ ↦ hA i) c).aestronglyMeasurable
  have hnull : ∀ᵐ s ∂μ, ∀ i, μ (A i) = 0 → s ∉ A i := by
    refine ae_all_iff.2 fun i ↦ ?_
    by_cases hi : μ (A i) = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 hi).mono fun s hs _ ↦ hs
    · exact .of_forall fun s h ↦ absurd h hi
  -- On each cell of positive measure, the product formula for the cell average of `u` bounds the
  -- cell value; Hölder's inequality then splits the norm along the two weighted norms.
  refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (Ioo_subset_Icc_self hθ) hp
    (hcell _) (hcell fun i ↦ C.meanENormFst θ p₀ fun t ↦ C.interSetAverage p₀ p₁ hμA i (u t))
    (hcell fun i ↦ C.meanENormSnd θ p₁ fun t ↦ C.interSetAverage p₀ p₁ hμA i (u t)) ?_).trans ?_
  · filter_upwards [hnull] with s hs
    simp only [eNorm_eq_self]
    rcases Finset.sum_indicator_apply_eq_or (β := ℝ≥0∞) hpd s with ⟨j, -, hj, h⟩ | h
    · simp only [h]
      exact secondMean_le_rpow_mul_rpow hθ hp₀ hp₁
        (hu.interSetAverage hA hμA hd fun h ↦ hs j h hj)
    · simp [h]
  · gcongr
    · exact sub_nonneg.2 hθ.2.le
    · exact eLpNorm_sum_indicator_meanENormFst_le hA hμA hd hu.aestronglyMeasurable
    · exact hθ.1.le
    · exact eLpNorm_sum_indicator_meanENormSnd_le hA hμA hd hu.aestronglyMeasurable

end TauCeti.CompatibleCouple
