/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Measurable
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.CellAverage
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LiftSimpleFunc
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# The second mean in the Bochner couple

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i` of finite measure and
elements `x i` of the sum `X₀ + X₁`, the function `f = ∑ i, 𝟙_{A i} x i` lies in the sum of the
Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, and its second mean is the `Lᵖ` seminorm of the
cell function `s ↦ M(f(s))` of the fibre second means:

`M_{(L^{p₀}(X₀), L^{p₁}(X₁))}(f) = ‖∑ i, 𝟙_{A i} M_{(X₀, X₁)}(x i)‖_{Lᵖ(μ)}`

(`TauCeti.CompatibleCouple.secondMean_sum_bochnerIndicator`). Both representation exponents
are kept on both sides, as in Lions and Peetre's description of real interpolation of Bochner
spaces. The measure is arbitrary, the exponents may be infinite, and the identity holds also when
some fibre second means are infinite.

The upper bound `TauCeti.CompatibleCouple.secondMean_sum_bochnerIndicator_le` represents each
`x i` by a mean representation `u i`, dilated so that its two weighted norms are balanced against
the weight of its cell. The function `t ↦ ∑ i, 𝟙_{A i} u i t` represents `f` in the Bochner couple,
and its weighted norms are the `L^{p₀}(μ)` and `L^{p₁}(μ)` seminorms of the cell functions of the
weighted norms of the `u i` (`TauCeti.eLpNorm_mul_eNorm_sum_indicatorConstLp`). This is the
cellwise form of the finite-sum estimate `TauCeti.CompatibleCouple.secondMean_sum_sumSingle_le`.

The lower bound `TauCeti.CompatibleCouple.eLpNorm_sum_indicator_secondMean_le` goes the other way.
Averaging over a cell `A i` of positive measure is a map of couples from the Bochner couple to
`(X₀, X₁)` that sends `f` to `x i`
(`TauCeti.CompatibleCouple.bochnerSetAverage_sum_bochnerIndicator`), so it turns a mean
representation `U` of `f` into mean representations `u i` of the `x i`, and `M(x i)` is at most
the geometric mean `a i ^ (1 - θ) b i ^ θ` of their weighted norms. By Hölder's inequality, the
cell function of the `M(x i)` has `Lᵖ(μ)` seminorm at most the product of the `L^{p₀}(μ)` seminorm
of the cell function of the `a i` and the `L^{p₁}(μ)` seminorm of that of the `b i`, to the powers
`1 - θ` and `θ`. These are at most the weighted norms of `U`, because averaging over disjoint cells
contracts mixed norms (`TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_enorm_setAverage_le`).

Let `S(X₀, X₁)` be the second mean space `TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`, for
Banach `X₀` and `X₁`. If `p < ∞`, simple functions are dense in `Lᵖ(μ; S(X₀, X₁))`, so the
upper bound extends to the inclusion
`TauCeti.CompatibleCouple.lpToBochnerMeanSpace : Lᵖ(μ; S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))`,
which lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into `L¹ + L^∞`
(`TauCeti.CompatibleCouple.sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace`). By the identity on simple
functions it is an isometry (`TauCeti.CompatibleCouple.norm_lpToBochnerMeanSpace`). In terms of
second means, `M_{(L^{p₀}(X₀), L^{p₁}(X₁))}(f) = ‖s ↦ M_{(X₀, X₁)}(f(s))‖_{Lᵖ(μ)}`
(`TauCeti.CompatibleCouple.secondMean_toSumₗ_lpToBochnerMeanSpace`).

The inclusion is also surjective (`TauCeti.CompatibleCouple.lpToBochnerMeanSpace_surjective`).
An element `u` of the intersection of the Bochner couple has a strongly measurable representative
`v` with values in `X₀ ∩ X₁`. By Hölder's inequality the function `s ↦ v s` lies in
`Lᵖ(μ; S(X₀, X₁))`, and the inclusion sends it to `u`
(`TauCeti.CompatibleCouple.lpToBochnerMeanSpace_eq_ofInter_iff`). So the range contains the
intersection, which is dense in `S(L^{p₀}(X₀), L^{p₁}(X₁))`, and it is closed, being the range of
an isometry on a Banach space. This gives Lions and Peetre's isometry

`S(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)) ≃ Lᵖ(μ; S(X₀, X₁))`

(`TauCeti.CompatibleCouple.lpEquivBochnerMeanSpace`), for an arbitrary measure and with one of
`p₀`, `p₁` possibly infinite. The complex-method counterpart of the inclusion is
`TauCeti.CompatibleCouple.lpToBochnerComplexMethod`.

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
  {mα : MeasurableSpace α} {μ : Measure α} {C : CompatibleCouple 𝕜 X₀ X₁ V}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}

variable [Fintype ι] {A : ι → Set α}

/-- The first weighted norm of the cell representation is the `L^{p₀}(μ)` seminorm of the cell
function of the first weighted norms of its values. -/
private theorem meanENormFst_sum_bochnerInterIndicator (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A))
    {u : ι → ℝ → C.inter} (hu : ∀ i, AEStronglyMeasurable (u i) multHaar) :
    (C.bochnerCouple p₀ p₁ μ).meanENormFst θ p₀
        (fun t ↦ ∑ i, C.bochnerInterIndicator p₀ p₁ (hA i) (hμA i) (u i t)) =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormFst θ p₀ (u i)) a) p₀ μ := by
  simp only [meanENormFst_eq_eLpNorm_eNorm, map_sum, interFst_apply,
    coe_bochnerInterIndicator_fst]
  exact eLpNorm_mul_eNorm_sum_indicatorConstLp hA hμA hd
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    fun i ↦ by simpa only [interFst_apply] using
      C.interFst.continuous.comp_aestronglyMeasurable (hu i)

/-- The second weighted norm of the cell representation is the `L^{p₁}(μ)` seminorm of the cell
function of the second weighted norms of its values. -/
private theorem meanENormSnd_sum_bochnerInterIndicator (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A))
    {u : ι → ℝ → C.inter} (hu : ∀ i, AEStronglyMeasurable (u i) multHaar) :
    (C.bochnerCouple p₀ p₁ μ).meanENormSnd θ p₁
        (fun t ↦ ∑ i, C.bochnerInterIndicator p₀ p₁ (hA i) (hμA i) (u i t)) =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormSnd θ p₁ (u i)) a) p₁ μ := by
  have h (t : ℝ) : ‖(C.bochnerCouple p₀ p₁ μ).interSnd
      (∑ i, C.bochnerInterIndicator p₀ p₁ (hA i) (hμA i) (u i t))‖ₑ =
        ‖∑ i, indicatorConstLp p₁ (hA i) (hμA i) (C.interSnd (u i t))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← Submodule.norm_coe, map_sum, Submodule.coe_sum]
    simp only [interSnd_apply, coe_bochnerInterIndicator_snd, coe_bochnerUpperIndicatorL_apply]
  simp only [meanENormSnd_eq_eLpNorm_eNorm, h]
  exact eLpNorm_mul_eNorm_sum_indicatorConstLp hA hμA hd
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    fun i ↦ C.interSnd.continuous.comp_aestronglyMeasurable (hu i)

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]

/-- Mean representations of the values give a mean representation of the cell function. -/
private theorem isMeanRepresentation_sum_bochnerInterIndicator [CompleteSpace X₀] [CompleteSpace X₁]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞) {x : ι → C.SumSpace}
    {u : ι → ℝ → C.inter} (hu : ∀ i, C.IsMeanRepresentation (u i) (x i)) :
    (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation
      (fun t ↦ ∑ i, C.bochnerInterIndicator p₀ p₁ (hA i) (hμA i) (u i t))
      (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
  have hcell (i : ι) : (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation
      (fun t ↦ C.bochnerInterIndicator p₀ p₁ (hA i) (hμA i) (u i t))
      (C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
    rw [bochnerIndicator_eq_sumLift, bochnerInterIndicator_eq_interMap]
    exact IsMeanRepresentation.interMap C _ _ _ (hu i)
  simpa only [Finset.sum_fn] using IsMeanRepresentation.sum Finset.univ fun i _ ↦ hcell i

/-- The second mean of a cell function is at most the larger of the seminorms of the cell
functions of the weighted norms of any mean representations of its values. -/
private theorem secondMean_sum_bochnerIndicator_le_max [CompleteSpace X₀] [CompleteSpace X₁]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {x : ι → C.SumSpace} {u : ι → ℝ → C.inter}
    (hu : ∀ i, C.IsMeanRepresentation (u i) (x i)) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) ≤
      max (eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormFst θ p₀ (u i)) a) p₀ μ)
        (eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormSnd θ p₁ (u i)) a) p₁ μ) := by
  have hm i := (hu i).aestronglyMeasurable
  refine (secondMean_le
    (isMeanRepresentation_sum_bochnerInterIndicator (p₀ := p₀) (p₁ := p₁) hA hμA hu)).trans_eq ?_
  rw [meanENormFst_sum_bochnerInterIndicator hA hμA hd hm,
    meanENormSnd_sum_bochnerInterIndicator hA hμA hd hm]

/-- The cellwise finite-sum estimate with strict bounds `M(x i) < c i` on the fibre second means,
for any `N` dominating the `Lᵖ` seminorm of the cell function of the `c i`. -/
private theorem secondMean_sum_bochnerIndicator_le_of_lt [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {x : ι → C.SumSpace} {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, C.secondMean θ p₀ p₁ (x i) < ENNReal.ofReal (c i)) {N : ℝ}
    (hN : 0 < N)
    (hcN : eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (c i)) a) p μ ≤
      ENNReal.ofReal N) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) ≤ ENNReal.ofReal N := by
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨r₀, r₁, hr, hr₀, hr₁, hqr₀, hqr₁, hq₀, hq₁⟩ :=
    exists_nonneg_mul_ofReal_eq_of_inv_eq (hn p₀) (hn p₁) hθ hp
  choose u hu hu₀ hu₁ using fun i ↦
    exists_isMeanRepresentation_meanENorm_le_mul_div_rpow (hc i) hN hr (hx i)
  refine (secondMean_sum_bochnerIndicator_le_max hA hμA hd hu).trans (max_le ?_ ?_)
  · exact (eLpNorm_sum_indicator_const_mono hA hu₀ _).trans
      (eLpNorm_sum_indicator_mul_div_rpow_le hA hd hN hr₀ hqr₀ hq₀ (fun i ↦ (hc i).le) hcN)
  · exact (eLpNorm_sum_indicator_const_mono hA hu₁ _).trans
      (eLpNorm_sum_indicator_mul_div_rpow_le hA hd hN hr₁ hqr₁ hq₁ (fun i ↦ (hc i).le) hcN)

/-- The cellwise finite-sum estimate when every fibre second mean is finite. -/
private theorem secondMean_sum_bochnerIndicator_le_of_ne_top [CompleteSpace X₀]
    [CompleteSpace X₁] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {x : ι → C.SumSpace}
    (hx : ∀ i, C.secondMean θ p₀ p₁ (x i) ≠ ∞) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) ≤
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq (Fact.out : 1 ≤ p₀) (Fact.out : 1 ≤ p₁)
    ⟨hθ.1.le, hθ.2.le⟩ hp
  set g := fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a
  set h := fun a ↦ ∑ i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
  have hK : eLpNorm h p μ ≠ ∞ :=
    eLpNorm_sum_indicator_const_ne_top hA hμA (fun _ ↦ ENNReal.one_ne_top) p
  set K := eLpNorm h p μ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hg ↦ ?_
  set δ : ℝ := ε / (K.toReal + 1)
  have hδ : 0 < δ := div_pos (by exact_mod_cast hε) (by positivity)
  have hδK : ENNReal.ofReal δ * (K + 1) = ε := by
    rw [show K + 1 = ENNReal.ofReal (K.toReal + 1) by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hK,
          ENNReal.ofReal_one],
      ← ENNReal.ofReal_mul hδ.le, div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_coe_nnreal]
  set N := (eLpNorm g p μ + ENNReal.ofReal δ * (K + 1)).toReal
  have hNtop : eLpNorm g p μ + ENNReal.ofReal δ * (K + 1) ≠ ∞ := by
    rw [hδK]
    exact ENNReal.add_ne_top.2 ⟨hg.ne, ENNReal.coe_ne_top⟩
  have hN : ENNReal.ofReal N = eLpNorm g p μ + ε := by rw [ENNReal.ofReal_toReal hNtop, hδK]
  rw [← hN]
  refine secondMean_sum_bochnerIndicator_le_of_lt hθ hp hA hμA hd
    (c := fun i ↦ (C.secondMean θ p₀ p₁ (x i)).toReal + δ)
    (fun i ↦ by positivity) (fun i ↦ ?_) ?_ ?_
  · rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal (hx i)]
    exact ENNReal.lt_add_right (hx i) (by simpa using hδ)
  · rw [ENNReal.toReal_pos_iff]
    refine ⟨?_, hNtop.lt_top⟩
    exact (ENNReal.mul_pos (by simpa using hδ) (by simp)).trans_le le_add_self
  -- The cell function of the `c i` is `g + δ h`.
  have hsplit : (fun a ↦ ∑ i, (A i).indicator
      (fun _ ↦ ENNReal.ofReal ((C.secondMean θ p₀ p₁ (x i)).toReal + δ)) a) =
        g + fun a ↦ ENNReal.ofReal δ * h a := by
    funext a
    simp only [Pi.add_apply, g, h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ha : a ∈ A i
    · simp [ha, ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal (hx i)]
    · simp [ha]
  rw [hsplit, ENNReal.ofReal_toReal hNtop]
  refine (eLpNorm_add_le hp1).trans ?_
  rw [eLpNorm_const_mul_ennreal (measurable_sum_indicator_const hA _).aestronglyMeasurable]
  gcongr
  exact le_self_add

/-- **The second mean of a simple function in the Bochner couple.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets
`A i` of finite measure and `x i` in the sum `X₀ + X₁`, the second mean of `∑ i, 𝟙_{A i} x i` in
the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` is at most the `Lᵖ(μ)` seminorm of the
function equal to the fibre second mean of `x i` on `A i`, that is,
`(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`. -/
theorem secondMean_sum_bochnerIndicator_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) ≤
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ := by
  classical
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (one_le_of_inv_eq (Fact.out : 1 ≤ p₀)
    (Fact.out : 1 ≤ p₁) ⟨hθ.1.le, hθ.2.le⟩ hp)).ne'
  -- Replace the values on the null cells by zero; this changes neither side.
  set x' : ι → C.SumSpace := fun i ↦ if μ (A i) = 0 then 0 else x i
  have hsum : ∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i) =
      ∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x' i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : μ (A i) = 0
      · simp [x', h, bochnerIndicator_eq_zero_of_measure_eq_zero]
      · simp [x', h]
  have hrhs : eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a)
      p μ = eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x' i)) a)
        p μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_forall_notMem_of_measure_eq_zero A] with a ha
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : μ (A i) = 0
    · simp [Set.indicator_of_notMem (ha i h)]
    · simp [x', h]
  rw [hsum, hrhs]
  set g := fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x' i)) a
  rcases eq_or_ne (eLpNorm g p μ) ∞ with htop | htop
  · rw [htop]
    exact le_top
  -- A finite right-hand side forces finite second means on the cells of positive measure.
  refine secondMean_sum_bochnerIndicator_le_of_ne_top hθ hp hA hμA hd fun i hi ↦ htop ?_
  by_cases h : μ (A i) = 0
  · simp [x', h] at hi
  have hle := eLpNorm_indicator_const_le_eLpNorm_sum_indicator (μ := μ) (hA i)
    (fun j ↦ C.secondMean θ p₀ p₁ (x' j)) p
  rw [eLpNorm_indicator_const' (hA i).nullMeasurableSet h hp₀, hi, eNorm_eq_self,
    ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 h) (hμA i)).ne'] at hle
  exact top_le_iff.1 hle

/-- The cell function of the fibre second means of a simple function is bounded by the geometric
mean of the two weighted norms of any mean representation `U` of the simple function in the
Bochner couple. -/
private theorem eLpNorm_sum_indicator_secondMean_le_rpow_mul_rpow [CompleteSpace X₀]
    [CompleteSpace X₁] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace)
    {U : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hU : (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation U
      (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i))) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ ≤
      (C.bochnerCouple p₀ p₁ μ).meanENormFst θ p₀ U ^ (1 - θ) *
        (C.bochnerCouple p₀ p₁ μ).meanENormSnd θ p₁ U ^ θ := by
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  -- Averaging a mean representation of the simple function over the cell `A i` gives a mean
  -- representation `u i` of the value `x i`, whenever the cell has positive measure.
  set u : ι → ℝ → C.inter := fun i t ↦ (C.bochnerCouple p₀ p₁ μ).interMap
    (Set.setAverageLp (𝕜 := 𝕜) (p := p₀) (A i) (hμA i).lt_top)
    ((Set.setAverageLp (𝕜 := 𝕜) (p := p₁) (A i) (hμA i).lt_top).comp
      (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL)
    (C.fstToSum_setAverageLp_interFst (hμA i)) (U t)
  have hu (i : ι) (hi : μ (A i) ≠ 0) : C.IsMeanRepresentation (u i) (x i) := by
    rw [← C.bochnerSetAverage_sum_bochnerIndicator (p₀ := p₀) (p₁ := p₁) hA hμA hd hi x,
      bochnerSetAverage_eq_sumLift]
    exact IsMeanRepresentation.interMap _ _ _ _ hU
  have hw (r : ℝ) : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ r)) multHaar :=
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
  -- By Hölder's inequality, the cell function of the second means of the `x i` is dominated by the
  -- cell functions of the two weighted norms of the `u i`; averaging over the cells does not
  -- increase the weighted norms of `U`.
  calc _ ≤ eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormFst θ p₀ (u i)) a) p₀ μ ^
          (1 - θ) * eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormSnd θ p₁ (u i)) a)
            p₁ μ ^ θ := by
        refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le ⟨hθ.1.le, hθ.2.le⟩ hp
          (measurable_sum_indicator_const hA _).aestronglyMeasurable
          (measurable_sum_indicator_const hA _).aestronglyMeasurable
          (measurable_sum_indicator_const hA _).aestronglyMeasurable ?_
        filter_upwards [ae_forall_notMem_of_measure_eq_zero A] with a ha
        by_cases haA : ∃ i, a ∈ A i
        · obtain ⟨i, hai⟩ := haA
          simp only [Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ i) hai,
            eNorm_eq_self]
          exact secondMean_le_rpow_mul_rpow hθ (hn p₀) (hn p₁) (hu i fun h ↦ ha i h hai)
        · simp only [not_exists] at haA
          simp [haA]
    _ ≤ _ := by
        have hm := hU.aestronglyMeasurable
        gcongr
        · linarith [hθ.2]
        · simpa only [meanENormFst_eq_eLpNorm_eNorm, u, interFst_apply, coe_interMap_fst,
            Set.setAverageLp_apply] using eLpNorm_sum_indicator_eLpNorm_mul_enorm_setAverage_le
              hA hμA hd (hw _)
                ((C.bochnerCouple p₀ p₁ μ).interFst.continuous.comp_aestronglyMeasurable hm)
        · exact hθ.1.le
        · simpa only [meanENormSnd_eq_eLpNorm_eNorm, u, interSnd_apply, coe_interMap_snd,
            ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Set.setAverageLp_apply,
            ← ofReal_norm, ← Submodule.norm_coe] using
              eLpNorm_sum_indicator_eLpNorm_mul_enorm_setAverage_le hA hμA hd (hw _)
                ((bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL.continuous.comp_aestronglyMeasurable
                  ((C.bochnerCouple p₀ p₁ μ).interSnd.continuous.comp_aestronglyMeasurable hm))

/-- **The second mean of a simple function in the Bochner couple is at least the `Lᵖ` norm of its
fibre second means.** Let `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For
pairwise disjoint measurable sets `A i` of finite measure and `x i` in the sum `X₀ + X₁`, the
`Lᵖ(μ)` seminorm of the function equal to the fibre second mean of `x i` on `A i`, that is,
`(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`, is at most the second mean of
`∑ i, 𝟙_{A i} x i` in the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`. -/
theorem eLpNorm_sum_indicator_secondMean_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ ≤
      (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [secondMean_eq_iInf_mul hθ (hn p₀) (hn p₁)]
  exact le_iInf₂ fun U hU ↦
    eLpNorm_sum_indicator_secondMean_le_rpow_mul_rpow hθ hp hA hμA hd x hU

/-- **The second mean of a simple function in the Bochner couple.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i`
of finite measure and `x i` in the sum `X₀ + X₁`, the second mean of `∑ i, 𝟙_{A i} x i` in the
Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` is the `Lᵖ(μ)` seminorm of the function equal to
the fibre second mean of `x i` on `A i`, that is, `(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for
`p < ∞`. -/
theorem secondMean_sum_bochnerIndicator [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ :=
  le_antisymm (secondMean_sum_bochnerIndicator_le hθ hp hA hμA hd x)
    (eLpNorm_sum_indicator_secondMean_le hθ hp hA hμA hd x)

/-! ### The inclusion `Lᵖ(μ; S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` -/

section Inclusion

variable [hθ : Fact (θ ∈ Ioo 0 1)] [Fact (1 ≤ p)]

variable [CompleteSpace X₀] [CompleteSpace X₁]

variable (C) in
/-- **The identity for simple functions.** A simple function `f ∈ Lᵖ(μ; S(X₀, X₁))` lies in the
second mean space of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, with norm `‖f‖_p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_eq
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : SimpleFunc α (C.MeanSpace θ p₀ p₁)) (g : Lp (C.MeanSpace θ p₀ p₁) p μ)
    (hfg : ⇑g =ᵐ[μ] f) :
    ∃ w : (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (MeanSpace.toSum w) =
        L1AddLinfty.ofLp (MeanSpace.toSum.compLp g) ∧ ‖w‖ = ‖g‖ := by
  classical
  -- `g` is the sum of the indicators of the cells `A y = f ⁻¹' {y}` of the nonzero values `y`
  obtain ⟨hμA, hd, hg⟩ :=
    exists_eq_sum_indicatorConstLp_fiber (zero_lt_one.trans_le Fact.out).ne' hp_top hfg
  set A : (f.range.erase 0 : Finset _) → Set α := fun y ↦ f ⁻¹' {y.val}
  have hA (y) : MeasurableSet (A y) := f.measurableSet_fiber _
  set x : (C.bochnerCouple p₀ p₁ μ).SumSpace :=
    ∑ y, C.bochnerIndicator p₀ p₁ (hA y) (hμA y) (MeanSpace.toSum y.val)
  -- the second mean of `x` is `‖f‖_p`
  have heq : (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁ x = eLpNorm g p μ := by
    refine (secondMean_sum_bochnerIndicator hθ.out hp hA hμA hd _).trans ?_
    rw [← Lp.eNorm_def g, hg, eNorm_sum_indicatorConstLp_eq_eLpNorm hA hμA hd]
    simp only [MeanSpace.toSum_apply, ← MeanSpace.ofReal_norm, ofReal_norm]
  refine ⟨MeanSpace.mk x (mem_secondMeanDomain_iff.2 (heq.trans_lt (Lp.eLpNorm_lt_top g))), ?_,
    ?_⟩
  · rw [MeanSpace.toSum_apply, MeanSpace.toSumₗ_mk, hg, ← ContinuousLinearMap.compLpL_apply,
      map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ContinuousLinearMap.compLpL_apply, ContinuousLinearMap.compLp_indicatorConstLp]
    exact C.sumSpaceEmbed_bochnerIndicator p (hA y) (hμA y) _
  · rw [MeanSpace.norm_mk, Lp.norm_def, heq]

variable (C) in
/-- `exists_sumSpaceEmbed_toSum_eq_and_norm_eq` for the simple functions of `Lᵖ`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_eq_simpleFunc
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.MeanSpace θ p₀ p₁) p μ) :
    ∃ w : (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁,
      ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp MeanSpace.toSum) w =
        (L1AddLinfty.ofLp.comp (MeanSpace.toSum.compLpL p μ))
          (g : Lp (C.MeanSpace θ p₀ p₁) p μ) ∧
        ‖w‖ = ‖(g : Lp (C.MeanSpace θ p₀ p₁) p μ)‖ :=
  exists_sumSpaceEmbed_toSum_eq_and_norm_eq C hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (g : Lp (C.MeanSpace θ p₀ p₁) p μ) (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm

variable (C) in
/-- **Real interpolation of Bochner spaces, `Lᵖ(S(X₀, X₁)) ⊆ S(L^{p₀}(X₀), L^{p₁}(X₁))`.**
For `0 < θ < 1` and the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the
inclusion of `Lᵖ(μ; S(X₀, X₁))` into the second mean space of the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, where both second means use the representation exponents
`p₀, p₁`. It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into `L¹ + L^∞`
(`sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace`) and is a surjective isometry
(`norm_lpToBochnerMeanSpace`, `lpToBochnerMeanSpace_surjective`, `lpEquivBochnerMeanSpace`). -/
def lpToBochnerMeanSpace (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hp_top : p ≠ ∞) :
    Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁ :=
  (L1AddLinfty.ofLp.comp (MeanSpace.toSum.compLpL p μ)).liftOfSimpleFunc
    ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp MeanSpace.toSum)
    (by
      rw [ContinuousLinearMap.coe_comp]
      exact (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.comp MeanSpace.toSum_injective)
    fun g ↦ (exists_sumSpaceEmbed_toSum_eq_and_norm_eq_simpleFunc C hp hp_top g).imp
      fun _ hw ↦ ⟨hw.1, hw.2.le⟩

variable (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` lies over the embedding into
`L¹ + L^∞`: the element it produces is the function `f`, with values taken in `X₀ + X₁`. -/
@[simp]
theorem sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace (f : Lp (C.MeanSpace θ p₀ p₁) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (MeanSpace.toSumₗ (C.lpToBochnerMeanSpace hp hp_top f)) =
      L1AddLinfty.ofLp (MeanSpace.toSum.compLp f) := by
  rw [← MeanSpace.toSum_apply]
  exact ContinuousLinearMap.apply_liftOfSimpleFunc
    (ι := (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp MeanSpace.toSum) _ hp_top f

/-- On simple functions the inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` preserves
norms. -/
private theorem norm_lpToBochnerMeanSpace_simpleFunc
    (g : Lp.simpleFunc (C.MeanSpace θ p₀ p₁) p μ) :
    ‖C.lpToBochnerMeanSpace hp hp_top (g : Lp (C.MeanSpace θ p₀ p₁) p μ)‖ =
      ‖(g : Lp (C.MeanSpace θ p₀ p₁) p μ)‖ := by
  obtain ⟨w, hw, hnorm⟩ := exists_sumSpaceEmbed_toSum_eq_and_norm_eq_simpleFunc C hp hp_top g
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply,
    MeanSpace.toSum_apply] at hw
  rw [← hnorm, MeanSpace.toSumₗ_injective ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective
    ((sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace hp hp_top _).trans hw.symm))]

/-- **Real interpolation of Bochner spaces is isometric.** The inclusion
`Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` preserves norms. On simple functions this is
`secondMean_sum_bochnerIndicator`, and simple functions are dense in `Lᵖ` for `p < ∞`. -/
@[simp]
theorem norm_lpToBochnerMeanSpace (f : Lp (C.MeanSpace θ p₀ p₁) p μ) :
    ‖C.lpToBochnerMeanSpace hp hp_top f‖ = ‖f‖ :=
  (Lp.simpleFunc.dense hp_top).induction (P := fun f ↦ ‖C.lpToBochnerMeanSpace hp hp_top f‖ = ‖f‖)
    (fun f hf ↦ norm_lpToBochnerMeanSpace_simpleFunc hp hp_top ⟨f, hf⟩)
    (isClosed_eq (C.lpToBochnerMeanSpace hp hp_top).continuous.norm continuous_norm) f

/-- The inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` is injective. -/
theorem lpToBochnerMeanSpace_injective :
    Function.Injective (C.lpToBochnerMeanSpace hp hp_top :
      Lp (C.MeanSpace θ p₀ p₁) p μ → (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁) :=
  ContinuousLinearMap.liftOfSimpleFunc_injective _ hp_top fun f g hfg ↦
    MeanSpace.toSum.compLp_injective MeanSpace.toSum_injective
      (L1AddLinfty.ofLp_injective (by simpa using hfg))

/-- **The second mean of the Bochner couple is the `Lᵖ` norm of the fibre second means.** For
`f ∈ Lᵖ(μ; S(X₀, X₁))`, the second mean in the Bochner couple of its image is
`‖s ↦ M(f(s))‖_{Lᵖ(μ)}`, the `Lᵖ` norm of the fibre second means. -/
theorem secondMean_toSumₗ_lpToBochnerMeanSpace (f : Lp (C.MeanSpace θ p₀ p₁) p μ) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (MeanSpace.toSumₗ (C.lpToBochnerMeanSpace hp hp_top f)) =
      eLpNorm (fun s ↦ C.secondMean θ p₀ p₁ (MeanSpace.toSumₗ (f s))) p μ := by
  rw [← MeanSpace.ofReal_norm, norm_lpToBochnerMeanSpace, ofReal_norm, Lp.eNorm_def,
    ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
  simp only [← MeanSpace.ofReal_norm, ofReal_norm]

/-- The inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` sends `f` to an element `u` of the
intersection of the Bochner couple exactly when `f` is the function `s ↦ v s`, with values in
`X₀ ∩ X₁ ⊆ S(X₀, X₁)`, for a pointwise representative `v` of the first component of `u`. -/
theorem lpToBochnerMeanSpace_eq_ofInter_iff (f : Lp (C.MeanSpace θ p₀ p₁) p μ)
    (u : (C.bochnerCouple p₀ p₁ μ).inter) {v : α → C.inter}
    (hv : ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] fun s ↦ C.interFst (v s)) :
    C.lpToBochnerMeanSpace hp hp_top f = MeanSpace.ofInter θ p₀ p₁ u ↔
      (f : α → C.MeanSpace θ p₀ p₁) =ᵐ[μ] fun s ↦ MeanSpace.ofInter θ p₀ p₁ (v s) := by
  rw [← MeanSpace.toSumₗ_injective.eq_iff,
    ← (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.eq_iff,
    sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace, MeanSpace.toSumₗ_ofInter,
    sumSpaceEmbed_fstToSum, bochnerCouple_embed₀_apply, L1AddLinfty.ofLp_eq_ofLp_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [MeanSpace.toSum.coeFn_compLp f,
    C.fstToSum.coeFn_compLp ((C.bochnerCouple p₀ p₁ μ).interFst u), hv] with s h₁ h₂ h₃
  rw [h₁, h₂, h₃, MeanSpace.toSum_apply, ← MeanSpace.toSumₗ_ofInter (θ := θ) (p₀ := p₀)
    (p₁ := p₁), MeanSpace.toSumₗ_injective.eq_iff]

/-- Every element `u` of the intersection of the Bochner couple is the image of the function
`s ↦ v s` in `Lᵖ(S(X₀, X₁))`, for a pointwise representative `v` of `u`: by Hölder's inequality,
`s ↦ ‖v s‖_{X₀} ^ (1 - θ) ‖v s‖_{X₁} ^ θ` lies in `Lᵖ`, and it bounds `‖v s‖_{S(X₀, X₁)}` up to
the factor `e ^ θ`. -/
private theorem exists_lpToBochnerMeanSpace_eq_ofInter [T2Space V]
    (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    ∃ f : Lp (C.MeanSpace θ p₀ p₁) p μ,
      C.lpToBochnerMeanSpace hp hp_top f = MeanSpace.ofInter θ p₀ p₁ u := by
  obtain ⟨v, hv, hvu⟩ := C.exists_stronglyMeasurable_inter
    (Lp.aestronglyMeasurable ((C.bochnerCouple p₀ p₁ μ).interFst u))
    (Lp.aestronglyMeasurable ((C.bochnerCouple p₀ p₁ μ).interSnd u).val)
    (by simpa only [interFst_apply, interSnd_apply] using
      C.mem_bochnerCouple_inter_iff.1 u.property)
  have h₀ : (fun s ↦ C.interFst (v s)) =ᵐ[μ] (C.bochnerCouple p₀ p₁ μ).interFst u :=
    hvu.mono fun _ hs ↦ hs.1
  have h₁ : (fun s ↦ C.interSnd (v s)) =ᵐ[μ] ((C.bochnerCouple p₀ p₁ μ).interSnd u).val :=
    hvu.mono fun _ hs ↦ hs.2
  have hθ₀ : 0 ≤ θ := hθ.out.1.le
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.out.2.le
  have hv₀ := (C.interFst.continuous.comp_stronglyMeasurable hv).norm.measurable
  have hv₁ := (C.interSnd.continuous.comp_stronglyMeasurable hv).norm.measurable
  -- the pointwise geometric mean of the two endpoint norms lies in `Lᵖ`
  set g : α → ℝ := fun s ↦ ‖C.interFst (v s)‖ ^ (1 - θ) * ‖C.interSnd (v s)‖ ^ θ
  have hgm : AEStronglyMeasurable g μ :=
    ((hv₀.pow_const _).mul (hv₁.pow_const _)).aestronglyMeasurable
  have hle : eLpNorm g p μ ≤ eLpNorm (fun s ↦ C.interFst (v s)) p₀ μ ^ (1 - θ) *
      eLpNorm (fun s ↦ C.interSnd (v s)) p₁ μ ^ θ := by
    refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (Ioo_subset_Icc_self hθ.out) hp hgm
      (C.interFst.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (C.interSnd.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ le_of_eq ?_)
    rw [Real.eNorm_of_nonneg (by positivity), ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ₁,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ₀, ← ENNReal.ofReal_mul (by positivity)]
  rw [eLpNorm_congr_ae h₀, eLpNorm_congr_ae h₁] at hle
  have hg : MemLp g p μ := hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hθ₁ (Lp.eLpNorm_ne_top _))
    (ENNReal.rpow_lt_top_of_nonneg hθ₀ (Lp.eLpNorm_ne_top _)))
  have hmem : MemLp (fun s ↦ MeanSpace.ofInter θ p₀ p₁ (v s)) p μ :=
    hg.of_le_mul ((MeanSpace.ofInter θ p₀ p₁).continuous.comp_aestronglyMeasurable
      hv.aestronglyMeasurable) (ae_of_all _ fun s ↦
        (MeanSpace.norm_ofInter_le_rpow_mul_rpow (v s)).trans_eq
          (by rw [Real.norm_of_nonneg (by positivity)]))
  exact ⟨hmem.toLp _,
    (C.lpToBochnerMeanSpace_eq_ofInter_iff hp hp_top _ u h₀.symm).2 hmem.coeFn_toLp⟩

/-- **Real interpolation of Bochner spaces, `S(L^{p₀}(X₀), L^{p₁}(X₁)) ⊆ Lᵖ(S(X₀, X₁))`.** The
inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` is surjective. Being an isometry on a
Banach space, it has closed range, and its range contains the intersection of the Bochner couple,
which is dense since `p₀` or `p₁` is finite. -/
theorem lpToBochnerMeanSpace_surjective [T2Space V] :
    Function.Surjective (C.lpToBochnerMeanSpace (μ := μ) hp hp_top) := by
  have hq : p₀ ≠ ∞ ∨ p₁ ≠ ∞ := by
    by_contra! h
    rw [h.1, h.2, ENNReal.inv_top, mul_zero, mul_zero, add_zero, ENNReal.inv_eq_zero] at hp
    exact hp_top hp
  have hdense : DenseRange (C.lpToBochnerMeanSpace (μ := μ) hp hp_top) := by
    refine (MeanSpace.denseRange_ofInter hq).mono ?_
    rintro _ ⟨u, rfl⟩
    exact C.exists_lpToBochnerMeanSpace_eq_ofInter hp hp_top u
  have hclosed : IsClosed (range (C.lpToBochnerMeanSpace (μ := μ) hp hp_top)) :=
    (AddMonoidHomClass.isometry_of_norm (C.lpToBochnerMeanSpace (μ := μ) hp hp_top)
      (norm_lpToBochnerMeanSpace hp hp_top)).antilipschitzWith.isClosed_range
        (C.lpToBochnerMeanSpace hp hp_top).uniformContinuous
  exact range_eq_univ.1 (hclosed.closure_eq.symm.trans hdense.closure_range)

variable (C μ) in
/-- **Real interpolation of Bochner spaces (Lions–Peetre).** For `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞`
and the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the second mean space
of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` is isometrically `Lᵖ(μ; S(X₀, X₁))`:

`S(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)) ≃ Lᵖ(μ; S(X₀, X₁))`,

where both second means use the representation exponents `p₀, p₁`. The measure is arbitrary,
and one of `p₀`, `p₁` may be infinite. The isometry is `lpToBochnerMeanSpace`, which identifies a
function in `Lᵖ(μ; S(X₀, X₁))` with its class in `L¹ + L^∞` of `X₀ + X₁`
(`ofLp_toSum_compLp_lpEquivBochnerMeanSpace_symm`). -/
def lpEquivBochnerMeanSpace [T2Space V] :
    Lp (C.MeanSpace θ p₀ p₁) p μ ≃ₗᵢ[𝕜] (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁ :=
  LinearIsometryEquiv.ofSurjective
    ⟨(C.lpToBochnerMeanSpace hp hp_top).toLinearMap, norm_lpToBochnerMeanSpace hp hp_top⟩
    (lpToBochnerMeanSpace_surjective hp hp_top)

variable [T2Space V]

@[simp]
theorem lpEquivBochnerMeanSpace_apply (f : Lp (C.MeanSpace θ p₀ p₁) p μ) :
    C.lpEquivBochnerMeanSpace μ hp hp_top f = C.lpToBochnerMeanSpace hp hp_top f :=
  (rfl)

/-- The inverse of `lpEquivBochnerMeanSpace` sends an element `z` of the second mean space of the
Bochner couple to the function it is: with values taken in `X₀ + X₁`, its class in `L¹ + L^∞` is
that of `z`. -/
@[simp]
theorem ofLp_toSum_compLp_lpEquivBochnerMeanSpace_symm
    (z : (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁) :
    L1AddLinfty.ofLp (MeanSpace.toSum.compLp ((C.lpEquivBochnerMeanSpace μ hp hp_top).symm z)) =
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (MeanSpace.toSumₗ z) := by
  rw [← sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace hp hp_top, ← lpEquivBochnerMeanSpace_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of `lpEquivBochnerMeanSpace` sends an element `u` of the intersection of the
Bochner couple to the function `s ↦ v s`, with values in `X₀ ∩ X₁ ⊆ S(X₀, X₁)`, for any pointwise
representative `v` of the first component of `u`. -/
theorem lpEquivBochnerMeanSpace_symm_ofInter (u : (C.bochnerCouple p₀ p₁ μ).inter)
    {v : α → C.inter}
    (hv : ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] fun s ↦ C.interFst (v s)) :
    ⇑((C.lpEquivBochnerMeanSpace μ hp hp_top).symm (MeanSpace.ofInter θ p₀ p₁ u)) =ᵐ[μ]
      fun s ↦ MeanSpace.ofInter θ p₀ p₁ (v s) :=
  (C.lpToBochnerMeanSpace_eq_ofInter_iff hp hp_top _ u hv).1
    ((C.lpEquivBochnerMeanSpace μ hp hp_top).apply_symm_apply _)

end Inclusion

end TauCeti.CompatibleCouple
