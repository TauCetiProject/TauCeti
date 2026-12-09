/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.FiniteSum
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum

/-!
# The second mean of simple functions in the Bochner couple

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

/-- The indicator maps `x ↦ 𝟙_B x` at the two endpoints agree on the intersection. -/
private theorem fstToSum_indicatorConstLpL_interFst {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B ≠ ∞) (x : C.inter) :
    (C.bochnerCouple p₀ p₁ μ).fstToSum (indicatorConstLpL 𝕜 p₀ hB hμB (C.interFst x)) =
      (C.bochnerCouple p₀ p₁ μ).sndToSum (bochnerUpperIndicatorL 𝕜 p₁ hB hμB (C.interSnd x)) := by
  rw [indicatorConstLpL_apply, ← bochnerIndicator_fstToSum, ← bochnerIndicator_sndToSum,
    fstToSum_interFst]

variable (C p₀ p₁) in
/-- Multiplication by the indicator of `B` on the intersections, `x ↦ 𝟙_B x`. -/
private def cellInter {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ∞) :
    C.inter →L[𝕜] (C.bochnerCouple p₀ p₁ μ).inter :=
  C.interMap (indicatorConstLpL 𝕜 p₀ hB hμB) (bochnerUpperIndicatorL 𝕜 p₁ hB hμB)
    (fstToSum_indicatorConstLpL_interFst hB hμB)

private theorem interFst_cellInter {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ∞)
    (x : C.inter) :
    (C.bochnerCouple p₀ p₁ μ).interFst (cellInter C p₀ p₁ hB hμB x) =
      indicatorConstLp p₀ hB hμB (C.interFst x) := by
  simp [cellInter, interFst_apply, indicatorConstLpL_apply]

private theorem coe_interSnd_cellInter {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ∞)
    (x : C.inter) :
    ((C.bochnerCouple p₀ p₁ μ).interSnd (cellInter C p₀ p₁ hB hμB x) : Lp X₁ p₁ μ) =
      indicatorConstLp p₁ hB hμB (C.interSnd x) := by
  simp [cellInter, interSnd_apply]

variable [Fintype ι] {A : ι → Set α}

/-- The first weighted norm of the cell representation is the `L^{p₀}(μ)` seminorm of the cell
function of the first weighted norms of its values. -/
private theorem meanENormFst_sum_cellInter (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A))
    {u : ι → ℝ → C.inter} (hu : ∀ i, AEStronglyMeasurable (u i) multHaar) :
    (C.bochnerCouple p₀ p₁ μ).meanENormFst θ p₀
        (fun t ↦ ∑ i, cellInter C p₀ p₁ (hA i) (hμA i) (u i t)) =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormFst θ p₀ (u i)) a) p₀ μ := by
  simp only [meanENormFst_eq_eLpNorm_eNorm, map_sum, interFst_cellInter]
  exact eLpNorm_mul_eNorm_sum_indicatorConstLp hA hμA hd
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    fun i ↦ C.interFst.continuous.comp_aestronglyMeasurable (hu i)

/-- The second weighted norm of the cell representation is the `L^{p₁}(μ)` seminorm of the cell
function of the second weighted norms of its values. -/
private theorem meanENormSnd_sum_cellInter (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A))
    {u : ι → ℝ → C.inter} (hu : ∀ i, AEStronglyMeasurable (u i) multHaar) :
    (C.bochnerCouple p₀ p₁ μ).meanENormSnd θ p₁
        (fun t ↦ ∑ i, cellInter C p₀ p₁ (hA i) (hμA i) (u i t)) =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.meanENormSnd θ p₁ (u i)) a) p₁ μ := by
  have h (t : ℝ) : ‖(C.bochnerCouple p₀ p₁ μ).interSnd
      (∑ i, cellInter C p₀ p₁ (hA i) (hμA i) (u i t))‖ₑ =
        ‖∑ i, indicatorConstLp p₁ (hA i) (hμA i) (C.interSnd (u i t))‖ₑ := by
    rw [map_sum, show ∀ y : bochnerUpperEndpoint 𝕜 X₁ p₁ μ, ‖y‖ₑ = ‖(y : Lp X₁ p₁ μ)‖ₑ from
      fun _ ↦ rfl, Submodule.coe_sum]
    simp only [coe_interSnd_cellInter]
  simp only [meanENormSnd_eq_eLpNorm_eNorm, h]
  exact eLpNorm_mul_eNorm_sum_indicatorConstLp hA hμA hd
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    fun i ↦ C.interSnd.continuous.comp_aestronglyMeasurable (hu i)

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]

/-- Mean representations of the values give a mean representation of the cell function. -/
private theorem isMeanRepresentation_sum_cellInter [CompleteSpace X₀] [CompleteSpace X₁]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞) {x : ι → C.SumSpace}
    {u : ι → ℝ → C.inter} (hu : ∀ i, C.IsMeanRepresentation (u i) (x i)) :
    (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation
      (fun t ↦ ∑ i, cellInter C p₀ p₁ (hA i) (hμA i) (u i t))
      (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
  have hcell (i : ι) : (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation
      (fun t ↦ cellInter C p₀ p₁ (hA i) (hμA i) (u i t))
      (C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
    have h := IsMeanRepresentation.interMap C _ _
      (fstToSum_indicatorConstLpL_interFst (p₀ := p₀) (p₁ := p₁) (hA i) (hμA i)) (hu i)
    have he : C.sumLift
        ((C.bochnerCouple p₀ p₁ μ).fstToSum.comp (indicatorConstLpL 𝕜 p₀ (hA i) (hμA i)))
        ((C.bochnerCouple p₀ p₁ μ).sndToSum.comp (bochnerUpperIndicatorL 𝕜 p₁ (hA i) (hμA i)))
        (fstToSum_indicatorConstLpL_interFst (hA i) (hμA i)) =
          C.bochnerIndicator p₀ p₁ (hA i) (hμA i) :=
      (C.sumLift_unique _ _ _ (ContinuousLinearMap.ext fun y ↦ by simp [indicatorConstLpL_apply])
        (ContinuousLinearMap.ext fun y ↦ by simp)).symm
    rwa [he] at h
  classical
  have key (s : Finset ι) : (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation
      (fun t ↦ ∑ i ∈ s, cellInter C p₀ p₁ (hA i) (hμA i) (u i t))
      (∑ i ∈ s, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact IsMeanRepresentation.zero
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hcell j).add ih
  exact key Finset.univ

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
    (isMeanRepresentation_sum_cellInter (p₀ := p₀) (p₁ := p₁) hA hμA hu)).trans_eq ?_
  rw [meanENormFst_sum_cellInter hA hμA hd hm, meanENormSnd_sum_cellInter hA hμA hd hm]

/-- An endpoint bound for balanced values: if the cell function of the `c i` has `Lᵖ` seminorm at
most `N`, then so has the cell function of the `N (c i / N) ^ r` in `L^q`, whenever
`q * r = p` (and `q = ∞` when `r = 0`). -/
private theorem eLpNorm_sum_indicator_mul_div_rpow_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {q : ℝ≥0∞} {r N : ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (hqr : r ≠ 0 → q * ENNReal.ofReal r = p) (hq : r = 0 → q = ∞) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (hcN : eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (c i)) a) p μ ≤
      ENNReal.ofReal N) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (N * (c i / N) ^ r)) a)
      q μ ≤ ENNReal.ofReal N := by
  rcases hr.eq_or_lt with rfl | hr₀
  · rw [hq rfl, eLpNorm_top_sum_indicator_const hA hd]
    exact iSup₂_le fun i _ ↦ by simp
  set G := fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (c i)) a
  have hG : Measurable G := measurable_sum_indicator_const hA _
  -- `N (c / N) ^ r = N ^ (1 - r) c ^ r`, so the cell function is `N ^ (1 - r) G ^ r`.
  have hpt : (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (N * (c i / N) ^ r)) a) =
      fun a ↦ ENNReal.ofReal (N ^ (1 - r)) * ‖G a‖ₑ ^ r := by
    funext a
    rw [eNorm_eq_self, comp_sum_indicator hd (fun i ↦ ENNReal.ofReal (c i))
      (φ := fun z ↦ ENNReal.ofReal (N ^ (1 - r)) * z ^ r) (by simp [hr₀])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    funext _
    rw [Real.div_rpow (hc i) hN.le, Real.rpow_sub hN, Real.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (hc i) hr, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hpt, eLpNorm_const_mul_ennreal (hG.eNorm.pow_const r).aestronglyMeasurable,
    eLpNorm_eNorm_rpow G hG.aestronglyMeasurable hr₀, hqr hr₀.ne']
  calc ENNReal.ofReal (N ^ (1 - r)) * eLpNorm G p μ ^ r
      ≤ ENNReal.ofReal (N ^ (1 - r)) * ENNReal.ofReal N ^ r := by gcongr
    _ = ENNReal.ofReal N := by
      rw [ENNReal.ofReal_rpow_of_nonneg hN.le hr, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hN, sub_add_cancel, Real.rpow_one]

/-- The balancing exponents `r₀ = p / p₀` and `r₁ = p / p₁` of an interpolated exponent, both
equal to `1` when `p = ∞`: they satisfy `(1 - θ) r₀ + θ r₁ = 1` and `pⱼ rⱼ = p`, and `rⱼ` vanishes
only for `pⱼ = ∞`. -/
private theorem exists_balancing_exponents (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    ∃ r₀ r₁ : ℝ,
      (1 - θ) * r₀ + θ * r₁ = 1 ∧ 0 ≤ r₀ ∧ 0 ≤ r₁ ∧
      (r₀ ≠ 0 → p₀ * ENNReal.ofReal r₀ = p) ∧ (r₁ ≠ 0 → p₁ * ENNReal.ofReal r₁ = p) ∧
      (r₀ = 0 → p₀ = ∞) ∧ (r₁ = 0 → p₁ = ∞) := by
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  by_cases hpt : p = ∞
  · obtain ⟨h₀, h₁⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hpt
    exact ⟨1, 1, by ring, zero_le_one, zero_le_one, by simp [h₀, hpt], by simp [h₁, hpt],
      by simp, by simp⟩
  have hp₀ : p ≠ 0 := by
    have := one_le_of_inv_eq (Fact.out : 1 ≤ p₀) (Fact.out : 1 ≤ p₁)
      ⟨hθ.1.le, hθ.2.le⟩ hp
    exact (zero_lt_one.trans_le this).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hpt
  have hrel := inv_toReal_eq_of_inv_eq (hn p₀) (hn p₁) ⟨hθ.1.le, hθ.2.le⟩ hp
  have hmul (q : ℝ≥0∞) (hq : q ≠ 0) (h : p.toReal / q.toReal ≠ 0) :
      q * ENNReal.ofReal (p.toReal / q.toReal) = p := by
    have hqt : q ≠ ∞ := by rintro rfl; simp at h
    calc q * ENNReal.ofReal (p.toReal / q.toReal)
        = ENNReal.ofReal q.toReal * ENNReal.ofReal (p.toReal / q.toReal) := by
          rw [ENNReal.ofReal_toReal hqt]
      _ = ENNReal.ofReal (q.toReal * (p.toReal / q.toReal)) :=
          (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ = p := by
          rw [mul_div_cancel₀ _ (ENNReal.toReal_pos hq hqt).ne', ENNReal.ofReal_toReal hpt]
  have hzero (q : ℝ≥0∞) (hq : q ≠ 0) (h : p.toReal / q.toReal = 0) : q = ∞ := by
    rcases div_eq_zero_iff.1 h with h | h
    · exact absurd h hpr.ne'
    · exact (ENNReal.toReal_eq_zero_iff q |>.1 h).resolve_left hq
  refine ⟨p.toReal / p₀.toReal, p.toReal / p₁.toReal, ?_, by positivity, by positivity,
    hmul p₀ (hn p₀), hmul p₁ (hn p₁), hzero p₀ (hn p₀), hzero p₁ (hn p₁)⟩
  calc (1 - θ) * (p.toReal / p₀.toReal) + θ * (p.toReal / p₁.toReal)
      = p.toReal * ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) := by ring
    _ = 1 := by rw [← hrel, mul_inv_cancel₀ hpr.ne']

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
  obtain ⟨r₀, r₁, hr, hr₀, hr₁, hqr₀, hqr₁, hq₀, hq₁⟩ := exists_balancing_exponents hθ hp
  choose u hu hu₀ hu₁ using fun i ↦
    exists_isMeanRepresentation_meanENorm_le_mul_div_rpow (hc i) hN hr (hx i)
  have hmono {q : ℝ≥0∞} {a b : ι → ℝ≥0∞} (hab : ∀ i, a i ≤ b i) :
      eLpNorm (fun s ↦ ∑ i, (A i).indicator (fun _ ↦ a i) s) q μ ≤
        eLpNorm (fun s ↦ ∑ i, (A i).indicator (fun _ ↦ b i) s) q μ :=
    eLpNorm_mono_eNorm (measurable_sum_indicator_const hA a).aestronglyMeasurable
      fun s ↦ by
        simp only [eNorm_eq_self]
        exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_indicator (hab i)
  refine (secondMean_sum_bochnerIndicator_le_max hA hμA hd hu).trans (max_le ?_ ?_)
  · exact (hmono hu₀).trans (eLpNorm_sum_indicator_mul_div_rpow_le hA hd hN hr₀ hqr₀ hq₀
      (fun i ↦ (hc i).le) hcN)
  · exact (hmono hu₁).trans (eLpNorm_sum_indicator_mul_div_rpow_le hA hd hN hr₁ hqr₁ hq₁
      (fun i ↦ (hc i).le) hcN)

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
  have hnull : ∀ᵐ a ∂μ, ∀ i, μ (A i) = 0 → a ∉ A i := by
    refine ae_all_iff.2 fun i ↦ ?_
    by_cases h : μ (A i) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with a ha _ using ha
    · exact .of_forall fun a h' ↦ absurd h' h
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
    filter_upwards [hnull] with a ha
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
  have hle : eLpNorm ((A i).indicator fun _ ↦ C.secondMean θ p₀ p₁ (x' i)) p μ ≤
      eLpNorm g p μ :=
    eLpNorm_mono_eNorm ((measurable_const.indicator (hA i)).aestronglyMeasurable) fun a ↦ by
      simpa only [eNorm_eq_self, g] using Finset.single_le_sum
        (f := fun j ↦ (A j).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x' j)) a)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  rw [eLpNorm_indicator_const' (hA i).nullMeasurableSet h hp₀, hi, eNorm_eq_self,
    ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 h) (hμA i)).ne'] at hle
  exact top_le_iff.1 hle

end TauCeti.CompatibleCouple
