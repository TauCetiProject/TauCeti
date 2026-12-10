/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.LiftSimpleFunc
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# The second mean in the Bochner couple

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i` of finite measure and
elements `x i` of the sum `X₀ + X₁`, the function `f = ∑ i, 𝟙_{A i} x i` lies in the sum of the
Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, and its second mean is at most the `Lᵖ` seminorm of
the cell function `s ↦ M(f(s))` of the fibre second means:

`M_{(L^{p₀}(X₀), L^{p₁}(X₁))}(f) ≤ ‖∑ i, 𝟙_{A i} M_{(X₀, X₁)}(x i)‖_{Lᵖ(μ)}`

(`TauCeti.CompatibleCouple.secondMean_sum_bochnerIndicator_le`). Both representation exponents
are kept on both sides, as in Lions and Peetre's description of real interpolation of Bochner
spaces. The measure is arbitrary, the exponents may be infinite, and the bound holds also when some
fibre second means are infinite.

To prove it, represent each `x i` by a mean representation `u i`, dilated so that its two weighted
norms are balanced against the weight of its cell. The function `t ↦ ∑ i, 𝟙_{A i} u i t`
represents `f` in the Bochner couple, and its weighted norms are the `L^{p₀}(μ)` and `L^{p₁}(μ)`
seminorms of the cell functions of the weighted norms of the `u i`
(`TauCeti.eLpNorm_mul_eNorm_sum_indicatorConstLp`). This is the cellwise form of the finite-sum
estimate `TauCeti.CompatibleCouple.secondMean_sum_sumSingle_le`.

Let `S(X₀, X₁)` be the second mean space `TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`, for
Banach `X₀` and `X₁`. If `p < ∞`, simple functions are dense in `Lᵖ(μ; S(X₀, X₁))`, so the
estimate extends to the inclusion
`TauCeti.CompatibleCouple.lpToBochnerMeanSpace : Lᵖ(μ; S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))`.
It is a continuous linear injection of norm at most one, lying over the embedding of
`Lᵖ(μ; X₀ + X₁)` into `L¹ + L^∞`
(`TauCeti.CompatibleCouple.sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace`).
In terms of second means, `M_{(L^{p₀}(X₀), L^{p₁}(X₁))}(f) ≤ ‖s ↦ M_{(X₀, X₁)}(f(s))‖_{Lᵖ(μ)}`
(`TauCeti.CompatibleCouple.secondMean_toSumₗ_lpToBochnerMeanSpace_le`). This is one of the two
inequalities of Lions and Peetre's isometry between the two spaces. The complex-method
counterpart is `TauCeti.CompatibleCouple.lpToBochnerComplexMethod`.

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

/-! ### The inclusion `Lᵖ(μ; S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` -/

section Inclusion

variable [hθ : Fact (θ ∈ Ioo 0 1)] [Fact (1 ≤ p)]

omit [Fintype ι] in
/-- The cell function `∑ y, 𝟙_{f = y} M(y)` of the fibre second means of the nonzero values `y` of
a simple function `f` with values in the second mean space is `‖f‖ₑ`. -/
private theorem sum_indicator_secondMean_fiber_eq_eNorm [DecidableEq (C.MeanSpace θ p₀ p₁)]
    (f : SimpleFunc α (C.MeanSpace θ p₀ p₁)) (a : α) :
    ∑ y : f.range.filter (· ≠ 0), (f ⁻¹' {y.val}).indicator
        (fun _ ↦ C.secondMean θ p₀ p₁ (MeanSpace.toSum y.val)) a = ‖f a‖ₑ := by
  by_cases h : f a = 0
  · rw [h, eNorm_zero]
    refine Finset.sum_eq_zero fun y _ ↦ indicator_of_notMem (fun ha ↦ ?_) _
    exact (Finset.mem_filter.1 y.property).2 ((mem_singleton_iff.1 ha).symm.trans h)
  have hy : f a ∈ f.range.filter (· ≠ 0) := Finset.mem_filter.2 ⟨f.mem_range_self a, h⟩
  rw [Finset.sum_eq_single (⟨f a, hy⟩ : f.range.filter (· ≠ 0))]
  · rw [indicator_of_mem (show a ∈ f ⁻¹' {f a} from rfl), MeanSpace.toSum_apply,
      ← MeanSpace.ofReal_norm, ofReal_norm]
  · intro y _ hya
    refine indicator_of_notMem (fun ha ↦ hya (Subtype.ext ?_)) _
    exact (mem_singleton_iff.1 ha).symm
  · simp

variable [CompleteSpace X₀] [CompleteSpace X₁]

variable (C) in
/-- **The bound for simple functions.** A simple function `f ∈ Lᵖ(μ; S(X₀, X₁))` lies in the
second mean space of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, with norm at most
`‖f‖_p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : SimpleFunc α (C.MeanSpace θ p₀ p₁)) (g : Lp (C.MeanSpace θ p₀ p₁) p μ)
    (hfg : ⇑g =ᵐ[μ] f) :
    ∃ w : (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (MeanSpace.toSum w) =
        L1AddLinfty.ofLp (MeanSpace.toSum.compLp g) ∧ ‖w‖ ≤ ‖g‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- the cells `A y = f ⁻¹' {y}` of the nonzero values `y` of `f`, of finite measure
  set S : Finset (C.MeanSpace θ p₀ p₁) := f.range.filter (· ≠ 0)
  have hS (a : α) : f a ∉ S → f a = 0 := fun h ↦
    not_not.1 fun h' ↦ h (Finset.mem_filter.2 ⟨f.mem_range_self a, h'⟩)
  set A : S → Set α := fun y ↦ f ⁻¹' {y.val}
  have hA (y : S) : MeasurableSet (A y) := f.measurableSet_fiber _
  have hμA (y : S) : μ (A y) ≠ ∞ := (SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hp_top f
    ((Lp.memLp g).ae_eq hfg) y.val (Finset.mem_filter.1 y.property).2).ne
  have hd : Pairwise (Function.onFun Disjoint A) := fun y y' hyy' ↦
    Disjoint.preimage f (disjoint_singleton.2 fun h ↦ hyy' (Subtype.ext h))
  set x : (C.bochnerCouple p₀ p₁ μ).SumSpace :=
    ∑ y : S, C.bochnerIndicator p₀ p₁ (hA y) (hμA y) (MeanSpace.toSum y.val)
  -- the second mean of `x` is at most `‖f‖_p`
  have hle : (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁ x ≤ eLpNorm g p μ := by
    refine (secondMean_sum_bochnerIndicator_le hθ.out hp hA hμA hd _).trans_eq ?_
    rw [eLpNorm_congr_ae hfg, ← eLpNorm_eNorm _ f.aestronglyMeasurable]
    exact congrArg (eLpNorm · p μ) (funext (sum_indicator_secondMean_fiber_eq_eNorm f))
  refine ⟨MeanSpace.mk x (mem_secondMeanDomain_iff.2 (hle.trans_lt (Lp.eLpNorm_lt_top g))), ?_,
    ?_⟩
  · rw [MeanSpace.toSum_apply, MeanSpace.toSumₗ_mk, map_sum,
      eq_sum_indicatorConstLp_fiber (φ := fun y ↦ MeanSpace.toSum y)
        (fun a ha ↦ by rw [hS a ha, map_zero]) hμA
        ((ContinuousLinearMap.coeFn_compLp' _ g).trans (hfg.fun_comp _)), map_sum]
    exact Finset.sum_congr rfl fun y _ ↦ C.sumSpaceEmbed_bochnerIndicator p (hA y) (hμA y) _
  · rw [MeanSpace.norm_mk, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hle

variable (C) in
/-- `exists_sumSpaceEmbed_toSum_eq_and_norm_le` for the simple functions of `Lᵖ`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.MeanSpace θ p₀ p₁) p μ) :
    ∃ w : (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁,
      ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp MeanSpace.toSum) w =
        (L1AddLinfty.ofLp.comp (MeanSpace.toSum.compLpL p μ))
          (g : Lp (C.MeanSpace θ p₀ p₁) p μ) ∧
        ‖w‖ ≤ ‖(g : Lp (C.MeanSpace θ p₀ p₁) p μ)‖ :=
  exists_sumSpaceEmbed_toSum_eq_and_norm_le C hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (g : Lp (C.MeanSpace θ p₀ p₁) p μ) (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm

variable (C) in
/-- **Real interpolation of Bochner spaces, `Lᵖ(S(X₀, X₁)) ⊆ S(L^{p₀}(X₀), L^{p₁}(X₁))`.**
For `0 < θ < 1` and the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the
inclusion of `Lᵖ(μ; S(X₀, X₁))` into the second mean space of the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, where both second means use the representation exponents
`p₀, p₁`. It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into `L¹ + L^∞`
(`sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace`) and has norm at most one
(`norm_lpToBochnerMeanSpace_le`). -/
def lpToBochnerMeanSpace (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hp_top : p ≠ ∞) :
    Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁ :=
  (L1AddLinfty.ofLp.comp (MeanSpace.toSum.compLpL p μ)).liftOfSimpleFunc
    ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp MeanSpace.toSum)
    (by
      rw [ContinuousLinearMap.coe_comp]
      exact (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.comp MeanSpace.toSum_injective)
    fun g ↦ exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hp hp_top g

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

/-- The inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` does not increase norms. -/
theorem norm_lpToBochnerMeanSpace_le (f : Lp (C.MeanSpace θ p₀ p₁) p μ) :
    ‖C.lpToBochnerMeanSpace hp hp_top f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.norm_liftOfSimpleFunc_le _ hp_top f

/-- The inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` has operator norm at most one. -/
theorem opNorm_lpToBochnerMeanSpace_le :
    ‖(C.lpToBochnerMeanSpace hp hp_top :
      Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_liftOfSimpleFunc_le _ hp_top

/-- The inclusion `Lᵖ(S(X₀, X₁)) → S(L^{p₀}(X₀), L^{p₁}(X₁))` is injective. -/
theorem lpToBochnerMeanSpace_injective :
    Function.Injective (C.lpToBochnerMeanSpace hp hp_top :
      Lp (C.MeanSpace θ p₀ p₁) p μ → (C.bochnerCouple p₀ p₁ μ).MeanSpace θ p₀ p₁) :=
  ContinuousLinearMap.liftOfSimpleFunc_injective _ hp_top fun f g hfg ↦
    MeanSpace.toSum.compLp_injective MeanSpace.toSum_injective
      (L1AddLinfty.ofLp_injective (by simpa using hfg))

/-- **The second mean of the Bochner couple is at most the `Lᵖ` norm of the fibre second
means.** For `f ∈ Lᵖ(μ; S(X₀, X₁))`, the second mean in the Bochner couple of its image is at most
`‖s ↦ M(f(s))‖_{Lᵖ(μ)}`, the `Lᵖ` norm of the fibre second means. -/
theorem secondMean_toSumₗ_lpToBochnerMeanSpace_le (f : Lp (C.MeanSpace θ p₀ p₁) p μ) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (MeanSpace.toSumₗ (C.lpToBochnerMeanSpace hp hp_top f)) ≤
      eLpNorm (fun s ↦ C.secondMean θ p₀ p₁ (MeanSpace.toSumₗ (f s))) p μ := by
  rw [← MeanSpace.ofReal_norm]
  calc ENNReal.ofReal ‖C.lpToBochnerMeanSpace hp hp_top f‖ ≤ ENNReal.ofReal ‖f‖ :=
        ENNReal.ofReal_le_ofReal (norm_lpToBochnerMeanSpace_le hp hp_top f)
    _ = _ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
          ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
        simp only [← MeanSpace.ofReal_norm, ofReal_norm]

end Inclusion

end TauCeti.CompatibleCouple
