/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.Normed.Interpolation.Bochner.Average
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.CellAverage
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# The second mean of simple functions in the Bochner couple

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i` of finite measure and
elements `x i` of the sum `X₀ + X₁`, the function `f = ∑ i, 𝟙_{A i} x i` lies in the sum of the
Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, and its second mean is the `Lᵖ` seminorm of
the cell function `s ↦ M(f(s))` of the fibre second means:

`M_{(L^{p₀}(X₀), L^{p₁}(X₁))}(f) = ‖∑ i, 𝟙_{A i} M_{(X₀, X₁)}(x i)‖_{Lᵖ(μ)}`,

that is `(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`. This identity is
`TauCeti.CompatibleCouple.secondMean_sum_bochnerIndicator`; its upper bound is
`TauCeti.CompatibleCouple.secondMean_sum_bochnerIndicator_le` and its lower bound is
`TauCeti.CompatibleCouple.eLpNorm_sum_indicator_secondMean_le`. Both representation exponents
are kept on both sides, as in Lions and Peetre's description of real interpolation of Bochner
spaces. The measure is arbitrary, the exponents may be infinite, and both bounds hold also when
some fibre second means are infinite. For `p₁ = ∞` the upper endpoint of the Bochner couple is not
all of `L^∞(μ; X₁)` but its classes of σ-finite support (`TauCeti.bochnerUpperEndpoint`); for
`p₁ < ∞` it is all of `L^{p₁}(μ; X₁)`.

This identity of the second mean on simple functions is the step in the isometry
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))_{θ, p₀, p₁} ≃ Lᵖ(μ; (X₀, X₁)_{θ, p₀, p₁})` of real
interpolation of Bochner spaces, for a finite lower exponent `p₀ < ∞`, where the two integrals
are interchanged.

## The upper bound

Represent each `x i` by a mean representation `u i`, dilated so that its two weighted
norms are balanced against the weight of its cell. The function `t ↦ ∑ i, 𝟙_{A i} u i t`
represents `f` in the Bochner couple, and its weighted norms are the `L^{p₀}(μ)` and `L^{p₁}(μ)`
seminorms of the cell functions of the weighted norms of the `u i`
(`TauCeti.eLpNorm_mul_eNorm_sum_indicatorConstLp`). This is the cellwise form of the finite-sum
estimate `TauCeti.CompatibleCouple.secondMean_sum_sumSingle_le`.

## The lower bound

Averaging over a cell `A i` of positive measure, `f ↦ ⨍_{A i} f`, is a compatible pair of
bounded linear maps from the Bochner couple to `(X₀, X₁)` taking `∑ j, 𝟙_{A j} x j` to `x i`
(`TauCeti.CompatibleCouple.bochnerSetAverage_sum_bochnerIndicator`).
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

/-- **The second mean of a simple function in the Bochner couple, upper bound.** Let
`0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint
measurable sets `A i` of finite measure and `x i` in the sum `X₀ + X₁`, the second mean of
`∑ i, 𝟙_{A i} x i` in the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` is at most the
`Lᵖ(μ)` seminorm of the function equal to the fibre second mean of `x i` on `A i`, that is,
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

/-- Averaging a mean representation of `∑ j, 𝟙_{A j} x j` over a cell `A i` of positive measure
gives a mean representation of `x i`. -/
private theorem IsMeanRepresentation.interSetAverage [CompleteSpace X₀] [CompleteSpace X₁]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {i : ι} (hi : μ (A i) ≠ 0) {x : ι → C.SumSpace}
    {u : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hu : (C.bochnerCouple p₀ p₁ μ).IsMeanRepresentation u
      (∑ j, C.bochnerIndicator p₀ p₁ (hA j) (hμA j) (x j))) :
    C.IsMeanRepresentation (fun t ↦ C.interSetAverage p₀ p₁ (hμA i) (u t)) (x i) := by
  rw [← C.bochnerSetAverage_sum_bochnerIndicator (p₀ := p₀) (p₁ := p₁) hA hμA hd hi x]
  simpa only [interSetAverage_def, bochnerSetAverage_def] using
    IsMeanRepresentation.interMap (C.bochnerCouple p₀ p₁ μ) (D := C) _ _ _ hu

/-- The cell function of the first weighted norms of the cell averages of a representation is
bounded in `L^{p₀}(μ)` by its first weighted norm. -/
private theorem eLpNorm_sum_indicator_meanENormFst_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {u : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hu : AEStronglyMeasurable u multHaar) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator
        (fun _ ↦ C.meanENormFst θ p₀ fun t ↦ C.interSetAverage p₀ p₁ (hμA i) (u t)) s) p₀ μ ≤
      (C.bochnerCouple p₀ p₁ μ).meanENormFst θ p₀ u := by
  simpa only [meanENormFst_def, interFst_apply, coe_interSetAverage_fst] using
    eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le (ν := multHaar) hA hd
      (w := fun t : ℝ ↦ t ^ (-θ)) (measurable_id.pow_const _).aestronglyMeasurable
      ((C.bochnerCouple p₀ p₁ μ).interFst.continuous.comp_aestronglyMeasurable hu)

/-- The cell function of the second weighted norms of the cell averages of a representation is
bounded in `L^{p₁}(μ)` by its second weighted norm. -/
private theorem eLpNorm_sum_indicator_meanENormSnd_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {u : ℝ → (C.bochnerCouple p₀ p₁ μ).inter}
    (hu : AEStronglyMeasurable u multHaar) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator
        (fun _ ↦ C.meanENormSnd θ p₁ fun t ↦ C.interSetAverage p₀ p₁ (hμA i) (u t)) s) p₁ μ ≤
      (C.bochnerCouple p₀ p₁ μ).meanENormSnd θ p₁ u := by
  simpa only [meanENormSnd_def, interSnd_apply, coe_interSetAverage_snd,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe] using
    eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le (ν := multHaar) hA hd
      (w := fun t : ℝ ↦ t ^ (1 - θ)) (measurable_id.pow_const _).aestronglyMeasurable
      (((bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL.comp
        (C.bochnerCouple p₀ p₁ μ).interSnd).continuous.comp_aestronglyMeasurable hu)

/-- **The second mean of a simple function in the Bochner couple, lower bound.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i`
of finite measure and `x i` in the sum `X₀ + X₁`, the `Lᵖ(μ)` seminorm of the function equal to
the fibre second mean of `x i` on `A i` and to zero off the cells, that is
`(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`, is at most the second mean of
`∑ i, 𝟙_{A i} x i` in the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, whose upper endpoint
for `p₁ = ∞` consists of the classes of σ-finite support. -/
theorem eLpNorm_sum_indicator_secondMean_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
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
    (measurable_sum_indicator_const hA c).aestronglyMeasurable
  -- On each cell of positive measure, the product formula for the cell average of `u` bounds the
  -- cell value; Hölder's inequality then splits the norm along the two weighted norms.
  refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (Ioo_subset_Icc_self hθ) hp
    (hcell _) (hcell fun i ↦ C.meanENormFst θ p₀ fun t ↦ C.interSetAverage p₀ p₁ (hμA i) (u t))
    (hcell fun i ↦ C.meanENormSnd θ p₁ fun t ↦ C.interSetAverage p₀ p₁ (hμA i) (u t)) ?_).trans ?_
  · filter_upwards [ae_forall_notMem_of_measure_eq_zero (μ := μ) A] with s hs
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

/-- **The second mean of a simple function in the Bochner couple.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. For pairwise disjoint measurable sets `A i`
of finite measure and `x i` in the sum `X₀ + X₁`, the second mean of `∑ i, 𝟙_{A i} x i` in the
Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` is the `Lᵖ(μ)` seminorm of the function equal to
the fibre second mean of `x i` on `A i` and to zero off the cells, that is
`(∑ i, μ (A i) M(x i) ^ p) ^ (1 / p)` for `p < ∞`. -/
theorem secondMean_sum_bochnerIndicator [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i) (x i)) =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ C.secondMean θ p₀ p₁ (x i)) a) p μ :=
  (secondMean_sum_bochnerIndicator_le hθ hp hA hμA hd x).antisymm
    (eLpNorm_sum_indicator_secondMean_le hθ hp hA hμA hd x)

end TauCeti.CompatibleCouple
