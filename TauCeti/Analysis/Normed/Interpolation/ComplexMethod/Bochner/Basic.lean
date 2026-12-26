/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LiftSimpleFunc
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Complex interpolation of Bochner spaces

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, `1 ≤ p₀, p₁ ≤ ∞`, `0 ≤ θ ≤ 1`
and `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`. Every `f ∈ Lᵖ(μ; [X₀, X₁]_θ)` lies in the
complex interpolation space of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`
(`TauCeti.CompatibleCouple.bochnerCouple`), whose upper endpoint at `p₁ = ∞` consists only of the
classes of σ-finite support (`TauCeti.bochnerUpperEndpoint`), with

`‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ} ≤ ‖f‖_{Lᵖ([X₀, X₁]_θ)}`.

For `0 < θ < 1` the two norms are equal and the inclusion is onto, which gives the isometry
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ = Lᵖ(μ; [X₀, X₁]_θ)` (Bergh–Löfström, Theorem 5.1.2). For a
single fibre `X₀ = X₁ = E` the corresponding inclusion is
`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`. The measure is arbitrary.

For the reverse inclusion, this file reduces simple functions to finite sequences. For pairwise
disjoint measurable sets `A i` of finite measure, the map

`f ↦ (μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ`,

with the convention that the coordinate on a cell of measure zero is `0`, is a contraction
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ → [ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ` for every
`1 ≤ p₀, p₁ ≤ ∞`. When `p < ∞`, it sends a simple function `∑ i, 𝟙_{A i} x i` to
`(μ(A i) ^ (1 / p) x i)ᵢ`. For every `p`, each value `x i` on a cell of positive measure lies in
`[X₀, X₁]_θ`, with
`μ(A i) ^ (1 / p) ‖x i‖_θ ≤ ‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ}`. For `0 < θ < 1` the reverse norm
inequality for finite `ℓᵖ` sums, `‖(‖u i‖_θ)ᵢ‖_{ℓᵖ} ≤ ‖u‖_{[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ}`, is
`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_toLp_piLpProj_le`. Combined with the
contraction, it bounds `‖f‖_{Lᵖ([X₀, X₁]_θ)}` by the interpolation norm of a simple function `f`.
By density of simple functions the inclusion then preserves norms, and since its range is dense
it is onto.

## Main declarations

* `TauCeti.CompatibleCouple.lpToBochnerComplexMethod`: the inclusion
  `Lᵖ(μ; [X₀, X₁]_θ) → [L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ`, a continuous linear map of norm at most
  one (`norm_lpToBochnerComplexMethod_le`). It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into
  `L¹ + L^∞` (`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`), and is injective.
* `TauCeti.CompatibleCouple.lpToBochnerComplexMethod_eq_ofInter_iff`: the inclusion sends `f` to
  an element `u` of the intersection of the Bochner couple exactly when `f` is the function
  `s ↦ v s` for a pointwise representative `v : α → X₀ ∩ X₁` of `u`.
* `TauCeti.CompatibleCouple.exists_lpToBochnerComplexMethod_eq_ofInter`: every such `u` is the
  image of such a function, of norm at most `‖u‖_{L^{p₀}(X₀)} ^ (1 - θ) ‖u‖_{L^{p₁}(X₁)} ^ θ`
  (`TauCeti.CompatibleCouple.exists_interFst_ae_eq_and_memLp_comp`). Hence the
  inclusion has dense range (`TauCeti.CompatibleCouple.denseRange_lpToBochnerComplexMethod`).
* `TauCeti.CompatibleCouple.piLpToBochnerComplexMethod`: the map
  `[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ → [L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ` spreading a finite family over
  cells with the analytic normalization (`toSum_piLpToBochnerComplexMethod`, and at the endpoints
  `toFst_piLpToBochnerComplexMethod` and `toSnd_piLpToBochnerComplexMethod`), a contraction for
  pairwise disjoint cells (`norm_piLpToBochnerComplexMethod_le`).
* `TauCeti.CompatibleCouple.bochnerToPiLpComplexMethod`: the map to the weighted cell averages
  `[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ → [ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ`, zero on null cells
  (`toSum_bochnerToPiLpComplexMethod`, and at the endpoints `toFst_bochnerToPiLpComplexMethod` and
  `toSnd_bochnerToPiLpComplexMethod`), a contraction for pairwise disjoint cells
  (`norm_bochnerToPiLpComplexMethod_le`). On simple functions it gives the weighted values when
  `p < ∞` (`toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp`).
* `TauCeti.CompatibleCouple.exists_toSum_eq_and_rpow_mul_norm_le`: the values on cells of positive
  measure of a simple function in `[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ` lie in `[X₀, X₁]_θ`, with the
  bound above.
* `TauCeti.CompatibleCouple.norm_lpToBochnerComplexMethod` and
  `TauCeti.CompatibleCouple.lpToBochnerComplexMethod_surjective`: for `0 < θ < 1` the inclusion
  preserves norms and is onto.
* `TauCeti.CompatibleCouple.bochnerComplexMethodEquiv`: for `0 < θ < 1`, the linear isometry
  equivalence `[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ ≃ₗᵢ[ℂ] Lᵖ(μ; [X₀, X₁]_θ)`, inverse to the
  inclusion and keeping the underlying function
  (`ofLp_toSum_compLp_bochnerComplexMethodEquiv`).

## The argument

Let `f = ∑ⱼ 𝟙_{Aⱼ} xⱼ` be a simple function with distinct nonzero values `xⱼ ∈ [X₀, X₁]_θ` on sets
`Aⱼ` of finite measure `mⱼ`. The finite family `u = (mⱼ ^ (1 / p) xⱼ)ⱼ` has `ℓᵖ` norm `‖f‖_p`, so
by the complex interpolation of finite `ℓᵖ` sums
(`TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`) it is an element of
`[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ` of norm at most `‖f‖_p`. The analytic family

`T z (y) = ∑ⱼ mⱼ ^ (-((1 - z) / p₀ + z / p₁)) 𝟙_{Aⱼ} yⱼ`

maps `ℓ^{p_k}(X_k)` contractively into `L^{p_k}(μ; X_k)` on the line `re z = k`, since there the
weight has modulus `mⱼ ^ (-1 / p_k)`. Stein's interpolation theorem
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_analyticFamilyMap_le`) shows that `T θ` is a
contraction of the complex interpolation spaces
(`TauCeti.CompatibleCouple.piLpToBochnerComplexMethod`), and `T θ u = f`. Simple functions are
dense in `Lᵖ` for `p < ∞`, so the inclusion extends by continuity
(`ContinuousLinearMap.liftOfSimpleFunc`).

The map to the cell values uses the inverse weights. The analytic family

`S z (g) = (mᵢ ^ ((1 - z) / p₀ + z / p₁ - 1) ∫_{Aᵢ} g)ᵢ`, where `mᵢ = μ(Aᵢ)`,

built from the cell integrals `TauCeti.CompatibleCouple.bochnerSetIntegral` on the sum of the
Bochner couple, maps `L^{p_k}(μ; X_k)` contractively into `ℓ^{p_k}(X_k)` on the line `re z = k`.
On a cell with `mᵢ > 0` the weight there has modulus `mᵢ ^ (1 / p_k - 1)`, and Hölder's
inequality on the cell gives `mᵢ ^ (1 / p_k - 1) ‖∫_{Aᵢ} g‖ ≤ ‖g‖_{L^{p_k}(Aᵢ)}`. On a cell with
`mᵢ = 0` the set integral vanishes, so whatever the weight, the coordinate is zero. Since the
cells are disjoint, these bounds add up in `ℓ^{p_k}` (`TauCeti.norm_toLp_smul_setIntegral_le`).
Stein's interpolation theorem then shows that `S θ` is a contraction.

For `0 < θ < 1` this gives the reverse inequality. If `v ∈ [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` is the simple
function `f` above, then `S θ v = (mⱼ ^ (1 / p) xⱼ)ⱼ`, and the reverse inequality for finite `ℓᵖ`
sums gives `‖f‖_p = ‖(mⱼ ^ (1 / p) ‖xⱼ‖_θ)ⱼ‖_{ℓᵖ} ≤ ‖S θ v‖ ≤ ‖v‖`. By density of simple functions
the inclusion preserves norms. Its range is then complete, hence closed, and it is dense, so the
inclusion is onto.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.2).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Chapter 2.
-/

public noncomputable section

open MeasureTheory Complex Complex.HadamardThreeLines Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

/-! ### The weights `m ^ (-((1 - z) a₀ + z a₁))` -/

section Weight

/-- The weight `m ^ (-((1 - z) a₀ + z a₁))`, written as an exponential so that it is entire in
`z` for every `m`. -/
private def weight (a₀ a₁ m : ℝ) (z : ℂ) : ℂ :=
  exp (-(((1 - z) * a₀ + z * a₁) * (Real.log m : ℂ)))

private theorem differentiable_weight (a₀ a₁ m : ℝ) : Differentiable ℂ (weight a₀ a₁ m) := by
  unfold weight
  fun_prop

private theorem norm_weight (a₀ a₁ m : ℝ) (z : ℂ) :
    ‖weight a₀ a₁ m z‖ = Real.exp (-(((1 - z.re) * a₀ + z.re * a₁) * Real.log m)) := by
  simp [weight, norm_exp]

/-- On the closed strip the weight is bounded uniformly in `z`. -/
private theorem norm_weight_le (a₀ a₁ m : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖weight a₀ a₁ m z‖ ≤ Real.exp (|a₀ * Real.log m| + |a₁ * Real.log m|) := by
  rw [norm_weight]
  obtain ⟨h0, h1⟩ := hz
  refine Real.exp_le_exp.2 ?_
  have key : -(((1 - z.re) * a₀ + z.re * a₁) * Real.log m) =
      (1 - z.re) * -(a₀ * Real.log m) + z.re * -(a₁ * Real.log m) := by ring
  rw [key]
  nlinarith [neg_le_abs (a₀ * Real.log m), neg_le_abs (a₁ * Real.log m),
    abs_nonneg (a₀ * Real.log m), abs_nonneg (a₁ * Real.log m)]

/-- `m ^ a * exp (-(a log m)) ≤ 1` for `m ≥ 0`: on the lines `re z = 0` and `re z = 1` the weight
has modulus at most `m ^ (-a₀)` and `m ^ (-a₁)`. -/
private theorem rpow_mul_exp_neg_mul_log_le {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    m ^ a * Real.exp (-(a * Real.log m)) ≤ 1 := by
  rcases hm.eq_or_lt with rfl | hm
  · simpa using Real.zero_rpow_le_one a
  · rw [Real.rpow_def_of_pos hm, ← Real.exp_add, mul_comm, add_neg_cancel, Real.exp_zero]

/-- At the real point `θ` the weight with `m > 0` is the real power `m ^ (-((1 - θ) a₀ + θ a₁))`. -/
private theorem weight_ofReal {a₀ a₁ m : ℝ} (hm : 0 < m) (θ : ℝ) :
    weight a₀ a₁ m θ = ((m ^ (-((1 - θ) * a₀ + θ * a₁)) : ℝ) : ℂ) := by
  rw [weight, Real.rpow_def_of_pos hm, ofReal_exp]
  push_cast
  ring_nf

/-- At the real point `θ`, the weight acts on a vector `y` as the real power
`m ^ (-((1 - θ) a₀ + θ a₁))`, provided `y` vanishes when `m = 0`. -/
private theorem weight_smul_eq_rpow_smul {a₀ a₁ m : ℝ} (hm : 0 ≤ m) (θ : ℝ) {M : Type*}
    [AddCommGroup M] [Module ℂ M] {y : M} (hy : m = 0 → y = 0) :
    weight a₀ a₁ m θ • y = ((m ^ (-((1 - θ) * a₀ + θ * a₁)) : ℝ) : ℂ) • y := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [hy rfl]
  · rw [weight_ofReal hm]

end Weight

/-! ### The bound for simple functions -/

section SimpleFunc

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] {C : CompatibleCouple ℂ X₀ X₁ V} {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

variable (C p₀ p₁) in
/-- The analytic family `z ↦ ∑ i, μ(A i) ^ (-((1 - z) a₀ + z a₁)) 𝟙_{A i} (·)ᵢ` from the couple
`(ℓ^{p₀}(X₀), ℓ^{p₁}(X₁))` to the Bochner couple, for pairwise disjoint sets `A i` of finite
measure. -/
private theorem isBoundedAnalyticFamily_weightedIndicator {ι : Type*} [Fintype ι]
    {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞) (a₀ a₁ : ℝ) :
    IsBoundedAnalyticFamily
      (fun z => ∑ i, weight a₀ a₁ (μ.real (A i)) z •
        (C.bochnerIndicator p₀ p₁ (hA i) (hμA i)).comp (C.sumProj p₀ p₁ i))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (t * I) •
        (indicatorConstLpL ℂ p₀ (hA i) (hμA i)).comp (PiLp.proj p₀ (fun _ : ι => X₀) i))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (1 + t * I) •
        (bochnerUpperIndicatorL ℂ p₁ (hA i) (hμA i)).comp (PiLp.proj p₁ (fun _ : ι => X₁) i)) :=
  IsBoundedAnalyticFamily.sum_smul Finset.univ (fun i => differentiable_weight _ _ _)
    (fun i => ⟨_, fun z hz => norm_weight_le _ _ _ hz⟩) _ _ _ (fun i x => by simp)
    (fun i x => by simp)

variable (C p₀ p₁) in
/-- Spread a finite family over measurable sets of finite measure, with the analytic weights
`μ(A i) ^ (-((1 - z) / p₀ + z / p₁))`. On disjoint sets this map of complex interpolation
spaces is contractive. Its value at `θ` is characterized by
`toSum_piLpToBochnerComplexMethod`. -/
def piLpToBochnerComplexMethod {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞) :
    (C.piLp ι p₀ p₁).ComplexMethodSpace θ →L[ℂ]
      (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ :=
  ComplexMethodSpace.analyticFamilyMap θ
    (isBoundedAnalyticFamily_weightedIndicator C p₀ p₁ hA hμA p₀.toReal⁻¹ p₁.toReal⁻¹)

/-- The interpolation map spreading coordinates over cells is the weighted sum of their
indicators in the sum of the Bochner couple. Null cells contribute zero. -/
@[simp]
theorem toSum_piLpToBochnerComplexMethod {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v) =
      ∑ i, C.bochnerIndicator p₀ p₁ (hA i) (hμA i)
        (((μ.real (A i) ^ (-((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)) : ℝ) : ℂ) •
          C.sumProj p₀ p₁ i (ComplexMethodSpace.toSum v)) := by
  rw [piLpToBochnerComplexMethod, ComplexMethodSpace.toSum_analyticFamilyMap]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact weight_smul_eq_rpow_smul measureReal_nonneg θ fun h0 => by
    rw [C.bochnerIndicator_eq_zero_of_measure_eq_zero (hA i) (hμA i)
      ((measureReal_eq_zero_iff (hμA i)).1 h0), zero_apply]

/-- At `θ = 0` the map spreading coordinates over cells sends `v`, with underlying family
`x = toFst v` in `ℓ^{p₀}(X₀)`, to the element of the interpolation space whose underlying function
in `L^{p₀}(μ; X₀)` is `∑ i, 𝟙_{A i} μ(A i) ^ (-1 / p₀) x i`. Null cells contribute zero. -/
@[simp]
theorem toFst_piLpToBochnerComplexMethod {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace 0) :
    ComplexMethodSpace.toFst (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v) =
      ∑ i, indicatorConstLp p₀ (hA i).nullMeasurableSet (hμA i)
        (((μ.real (A i) ^ (-p₀.toReal⁻¹) : ℝ) : ℂ) • ComplexMethodSpace.toFst v i) := by
  rw [piLpToBochnerComplexMethod, ComplexMethodSpace.toFst_analyticFamilyMap]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, indicatorConstLpL_apply, PiLp.proj_apply,
    indicatorConstLp_smul (hA _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_zero, zero_mul, ← ofReal_zero,
    weight_smul_eq_rpow_smul measureReal_nonneg 0 fun h0 => indicatorConstLp_eq_zero_iff.2
      (Or.inl ((measureReal_eq_zero_iff (hμA i)).1 h0))]
  simp

/-- At `θ = 1` the map spreading coordinates over cells sends `v`, with underlying family
`x = toSnd v` in `ℓ^{p₁}(X₁)`, to the element of the interpolation space whose underlying function
in `L^{p₁}(μ; X₁)` is `∑ i, 𝟙_{A i} μ(A i) ^ (-1 / p₁) x i`. Null cells contribute zero. -/
@[simp]
theorem toSnd_piLpToBochnerComplexMethod {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace 1) :
    ((ComplexMethodSpace.toSnd (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v) :
      bochnerUpperEndpoint ℂ X₁ p₁ μ) : Lp X₁ p₁ μ) =
      ∑ i, indicatorConstLp p₁ (hA i).nullMeasurableSet (hμA i)
        (((μ.real (A i) ^ (-p₁.toReal⁻¹) : ℝ) : ℂ) • ComplexMethodSpace.toSnd v i) := by
  rw [piLpToBochnerComplexMethod, ComplexMethodSpace.toSnd_analyticFamilyMap]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Submodule.coe_sum, Submodule.coe_smul,
    coe_bochnerUpperIndicatorL_apply, PiLp.proj_apply, indicatorConstLp_smul (hA _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_zero, zero_mul, add_zero, ← ofReal_one,
    weight_smul_eq_rpow_smul measureReal_nonneg 1 fun h0 => indicatorConstLp_eq_zero_iff.2
      (Or.inl ((measureReal_eq_zero_iff (hμA i)).1 h0))]
  simp

/-- Spreading coordinates over disjoint cells with the analytic normalization does not increase
the complex interpolation norm. -/
theorem norm_piLpToBochnerComplexMethod_le {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A))
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace θ) :
    ‖C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v‖ ≤ ‖v‖ := by
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · simp [ComplexMethodSpace.eq_zero_of_notMem hθ v]
  rw [not_not] at hθ
  refine (ComplexMethodSpace.norm_analyticFamilyMap_le _ hθ zero_le_one zero_le_one
    (fun t x => ?_) (fun t x => ?_) v).trans (by simp)
  · rw [one_mul]
    simpa [indicatorConstLp_smul (hA _)] using norm_sum_indicatorConstLp_smul_le hA hμA hd
      (c := fun i => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A i)) (t * I))
      (fun i => by simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _) x
  · rw [one_mul, ← Submodule.norm_coe]
    simpa [indicatorConstLp_smul (hA _)] using norm_sum_indicatorConstLp_smul_le hA hμA hd
      (c := fun i => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A i)) (1 + t * I))
      (fun i => by simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _) x

/-- The operator norm form of `norm_piLpToBochnerComplexMethod_le`. -/
theorem opNorm_piLpToBochnerComplexMethod_le {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ‖(C.piLpToBochnerComplexMethod p₀ p₁ hA hμA :
      (C.piLp ι p₀ p₁).ComplexMethodSpace θ →L[ℂ]
        (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using norm_piLpToBochnerComplexMethod_le hA hμA hd v

variable (C) in
/-- **The bound for simple functions.** A simple function `f ∈ Lᵖ(μ; [X₀, X₁]_θ)` lies in
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ` with norm at most `‖f‖_p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : SimpleFunc α (C.ComplexMethodSpace θ)) (g : Lp (C.ComplexMethodSpace θ) p μ)
    (hfg : ⇑g =ᵐ[μ] f) :
    ∃ v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp g) ∧ ‖v‖ ≤ ‖g‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- `g` is the sum of the indicators of the cells `A y = f ⁻¹' {y}` of the nonzero values `y`
  obtain ⟨hμA, hd, hg⟩ := exists_eq_sum_indicatorConstLp_fiber hp_top hfg
  set S : Finset (C.ComplexMethodSpace θ) := f.range.erase 0
  set A : S → Set α := fun y => f ⁻¹' {y.val}
  have hA (y : S) : MeasurableSet (A y) := f.measurableSet_fiber _
  have ha : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ :=
    inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne' (one_pos.trans_le Fact.out).ne' hθ hp
  -- `u = (μ(A y) ^ (1 / p) y)_y` in `[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ`, spread back over the cells
  set u : PiLp p fun _ : S => C.ComplexMethodSpace θ :=
    WithLp.toLp p fun y => (((μ.real (A y)) ^ p.toReal⁻¹ : ℝ) : ℂ) • y.val
  refine ⟨C.piLpToBochnerComplexMethod p₀ p₁ hA hμA
    (ComplexMethodSpace.ofPiLp hθ hp (fun h => absurd h hp_top) u), ?_, ?_⟩
  · rw [toSum_piLpToBochnerComplexMethod, hg, ← ContinuousLinearMap.compLpL_apply, map_sum,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hu_y : ComplexMethodSpace.toSum (u y) = (((μ.real (A y)) ^
        ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) : ℝ) : ℂ) • ComplexMethodSpace.toSum y.val := by
      simp [u, ha]
    rw [ContinuousLinearMap.compLpL_apply, ContinuousLinearMap.compLp_indicatorConstLp _ (hA y),
      C.sumSpaceEmbed_bochnerIndicator p, ← ComplexMethodSpace.toSum_piLpProj,
      ComplexMethodSpace.piLpProj_ofPiLp, hu_y]
    -- the weights `μ(A y) ^ (-1 / p)` and `μ(A y) ^ (1 / p)` cancel; null cells give zero
    by_cases hm : μ (A y) = 0
    · rw [indicatorConstLp_eq_zero_iff.2 (Or.inl hm), indicatorConstLp_eq_zero_iff.2 (Or.inl hm)]
    have hm' : 0 < μ.real (A y) := ENNReal.toReal_pos hm (hμA y)
    rw [smul_smul, ← ofReal_mul, ← Real.rpow_add hm', neg_add_cancel, Real.rpow_zero, ofReal_one,
      one_smul]
  · refine (norm_piLpToBochnerComplexMethod_le hA hμA hd _).trans ?_
    rw [hg, ← norm_toLp_smul_eq_norm_sum_indicatorConstLp hp0 hp_top hA hμA hd
      (c := fun y => (((μ.real (A y)) ^ p.toReal⁻¹ : ℝ) : ℂ))
      (fun y => by simp [Real.rpow_nonneg measureReal_nonneg])]
    exact ComplexMethodSpace.norm_ofPiLp_le hθ hp _ u

variable (C) in
/-- `exists_sumSpaceEmbed_toSum_eq_and_norm_le` for the simple functions of `Lᵖ`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.ComplexMethodSpace θ) p μ) :
    ∃ v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (L1AddLinfty.ofLp.comp (ComplexMethodSpace.toSum.compLpL p μ))
          (g : Lp (C.ComplexMethodSpace θ) p μ) ∧
        ‖v‖ ≤ ‖(g : Lp (C.ComplexMethodSpace θ) p μ)‖ :=
  exists_sumSpaceEmbed_toSum_eq_and_norm_le C hθ hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (g : Lp (C.ComplexMethodSpace θ) p μ) (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm

end SimpleFunc

/-! ### The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` -/

section Inclusion

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁]

/-- **Complex interpolation of Bochner spaces, `Lᵖ([X₀, X₁]_θ) ⊆ [L^{p₀}(X₀), L^{p₁}(X₁)]_θ`.**
For `0 ≤ θ ≤ 1` and the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the
inclusion of `Lᵖ(μ; [X₀, X₁]_θ)` into the complex interpolation space of the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`. It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into
`L¹ + L^∞` (`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`) and has norm at most one
(`norm_lpToBochnerComplexMethod_le`). -/
def lpToBochnerComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ :=
  (L1AddLinfty.ofLp.comp (ComplexMethodSpace.toSum.compLpL p μ)).liftOfSimpleFunc
    ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp ComplexMethodSpace.toSum)
    (by
      rw [ContinuousLinearMap.coe_comp]
      exact (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.comp
        ComplexMethodSpace.toSum_injective)
    fun g ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top g

variable (hθ : θ ∈ Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` lies over the embedding into
`L¹ + L^∞`: the element it produces is the function `f`, with values taken in `X₀ + X₁`. -/
@[simp]
theorem sumSpaceEmbed_toSum_lpToBochnerComplexMethod (f : Lp (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (ComplexMethodSpace.toSum (C.lpToBochnerComplexMethod hθ hp hp_top f)) =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp f) :=
  ContinuousLinearMap.apply_liftOfSimpleFunc
    (ι := (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp ComplexMethodSpace.toSum) _ hp_top f

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` does not increase norms. -/
theorem norm_lpToBochnerComplexMethod_le (f : Lp (C.ComplexMethodSpace θ) p μ) :
    ‖C.lpToBochnerComplexMethod hθ hp hp_top f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.norm_liftOfSimpleFunc_le _ hp_top f

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` has operator norm at most one. -/
theorem opNorm_lpToBochnerComplexMethod_le :
    ‖(C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ)‖ ≤
      1 :=
  ContinuousLinearMap.opNorm_liftOfSimpleFunc_le _ hp_top

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` is injective. -/
theorem lpToBochnerComplexMethod_injective :
    Function.Injective (C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ → (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :=
  ContinuousLinearMap.liftOfSimpleFunc_injective _ hp_top fun f g hfg =>
    ComplexMethodSpace.toSum.compLp_injective ComplexMethodSpace.toSum_injective
      (L1AddLinfty.ofLp_injective (by simpa using hfg))

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` sends `f` to an element `u` of the
intersection of the Bochner couple exactly when `f` is the function `s ↦ v s`, with values in
`X₀ ∩ X₁ ⊆ [X₀, X₁]_θ`, for a pointwise representative `v` of the first component of `u`. -/
theorem lpToBochnerComplexMethod_eq_ofInter_iff (f : Lp (C.ComplexMethodSpace θ) p μ)
    (u : (C.bochnerCouple p₀ p₁ μ).inter) {v : α → C.inter}
    (hv : ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] fun s ↦ C.interFst (v s)) :
    C.lpToBochnerComplexMethod hθ hp hp_top f = ComplexMethodSpace.ofInter θ u ↔
      (f : α → C.ComplexMethodSpace θ) =ᵐ[μ] fun s ↦ ComplexMethodSpace.ofInter θ (v s) := by
  rw [← ComplexMethodSpace.toSum_injective.eq_iff,
    ← (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.eq_iff,
    sumSpaceEmbed_toSum_lpToBochnerComplexMethod, ComplexMethodSpace.toSum_ofInter hθ]
  exact C.ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff _ ComplexMethodSpace.toSum_injective _
    (ComplexMethodSpace.toSum_ofInter hθ) f u hv

/-- Every element `u` of the intersection of the Bochner couple is the image of a function in
`Lᵖ([X₀, X₁]_θ)` under the inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ`, of norm at
most `‖u‖_{L^{p₀}(X₀)} ^ (1 - θ) ‖u‖_{L^{p₁}(X₁)} ^ θ`. -/
theorem exists_lpToBochnerComplexMethod_eq_ofInter [T2Space V]
    (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    ∃ f : Lp (C.ComplexMethodSpace θ) p μ,
      C.lpToBochnerComplexMethod hθ hp hp_top f = ComplexMethodSpace.ofInter θ u ∧
      ‖f‖ ≤ ‖(C.bochnerCouple p₀ p₁ μ).interFst u‖ ^ (1 - θ) *
        ‖(C.bochnerCouple p₀ p₁ μ).interSnd u‖ ^ θ := by
  obtain ⟨v, hvu, hmem, hle⟩ := C.exists_interFst_ae_eq_and_memLp_comp hθ hp
    (ComplexMethodSpace.ofInter θ) (fun x ↦ (enorm_le_ofReal_mul_rpow_mul_rpow_iff zero_le_one hθ).2
      ((ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow hθ x).trans_eq (one_mul _).symm)) u
  rw [ENNReal.ofReal_one, one_mul, ← eLpNorm_congr_ae hmem.coeFn_toLp] at hle
  exact ⟨hmem.toLp _, (C.lpToBochnerComplexMethod_eq_ofInter_iff hθ hp hp_top _ u
    hvu).2 hmem.coeFn_toLp, Lp.norm_le_norm_rpow_mul_norm_rpow_of_eLpNorm_le hθ hle⟩

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` has dense range: its range contains
the image of the intersection of the Bochner couple. -/
theorem denseRange_lpToBochnerComplexMethod [T2Space V] :
    DenseRange (C.lpToBochnerComplexMethod (μ := μ) hθ hp hp_top) := by
  refine Dense.mono ?_ (ComplexMethodSpace.denseRange_ofInter (C := C.bochnerCouple p₀ p₁ μ) θ)
  rintro _ ⟨u, rfl⟩
  obtain ⟨f, hf, -⟩ := C.exists_lpToBochnerComplexMethod_eq_ofInter hθ hp hp_top u
  exact ⟨f, hf⟩

end Inclusion

/-! ### From the Bochner couple to the cell values -/

section CellValues

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Set α} (hμA : ∀ i, μ (A i) ≠ ∞)

/-- The analytic family `z ↦ (weight a₀ a₁ (μ(A i)) z ∫_{A i} (·))ᵢ` from the Bochner couple to
the couple `(ℓ^{p₀}(X₀), ℓ^{p₁}(X₁))`. On a cell with `μ(A i) > 0` the weight is the power
`μ(A i) ^ (-((1 - z) a₀ + z a₁))`; on a null cell the set integral, and hence the summand, is
zero. -/
private theorem isBoundedAnalyticFamily_weightedSetIntegral (a₀ a₁ : ℝ) :
    IsBoundedAnalyticFamily
      (fun z => ∑ i, weight a₀ a₁ (μ.real (A i)) z •
        (C.sumSingle p₀ p₁ i).comp (C.bochnerSetIntegral p₀ p₁ (hμA i)))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (t * I) •
        (PiLp.singleCLM p₀ ℂ (fun _ : ι => X₀) i).comp
          (Set.setIntegralLp (A i) (hμA i).lt_top))
      (fun t => ∑ i, weight a₀ a₁ (μ.real (A i)) (1 + t * I) •
        (PiLp.singleCLM p₁ ℂ (fun _ : ι => X₁) i).comp
          ((Set.setIntegralLp (A i) (hμA i).lt_top).comp
            (bochnerUpperEndpoint ℂ X₁ p₁ μ).subtypeL)) :=
  IsBoundedAnalyticFamily.sum_smul Finset.univ (fun i => differentiable_weight _ _ _)
    (fun i => ⟨_, fun z hz => norm_weight_le _ _ _ hz⟩) _ _ _ (fun i x => by simp)
    (fun i x => by simp)

/-- **From the Bochner couple to the cell values.** For sets `A i` of finite measure, the map
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ → [ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ` sending `f` to the family
`(μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ`, where `1 / p = (1 - θ) / p₀ + θ / p₁`, with coordinate `0` on a
cell of measure zero (`toSum_bochnerToPiLpComplexMethod`). It is induced by the analytic family of
weights `μ(A i) ^ ((1 - z) / p₀ + z / p₁ - 1)` and, for pairwise disjoint sets, does not increase
norms (`norm_bochnerToPiLpComplexMethod_le`). -/
def bochnerToPiLpComplexMethod :
    (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ →L[ℂ] (C.piLp ι p₀ p₁).ComplexMethodSpace θ :=
  ComplexMethodSpace.analyticFamilyMap θ
    (isBoundedAnalyticFamily_weightedSetIntegral C p₀ p₁ hμA (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹))

variable {p₀ p₁}

/-- The map to the cell values lies over the weighted cell integrals
`u ↦ (μ(A i) ^ ((1 - θ) / p₀ + θ / p₁ - 1) ∫_{A i} u)ᵢ` of the sum spaces. On a null cell the
integral, and hence the coordinate, is zero. -/
@[simp]
theorem toSum_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      ∑ i, C.sumSingle p₀ p₁ i
        (((μ.real (A i) ^ ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
          C.bochnerSetIntegral p₀ p₁ (hμA i) (ComplexMethodSpace.toSum v)) := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toSum_analyticFamilyMap]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- on a null set the cell integral vanishes
  have hnull (h0 : μ.real (A i) = 0) :
      C.bochnerSetIntegral p₀ p₁ (hμA i) (ComplexMethodSpace.toSum v) = 0 := by
    obtain ⟨x₀, x₁, hx⟩ := (C.bochnerCouple p₀ p₁ μ).exists_fstToSum_add_sndToSum_eq
      (ComplexMethodSpace.toSum v)
    simp [← hx, Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (hμA i)).1 h0)]
  rw [weight_smul_eq_rpow_smul measureReal_nonneg θ fun h0 => by rw [hnull h0, map_zero]]
  ring_nf

/-- At `θ = 0` the map to the cell values is `f ↦ (μ(A i) ^ (1 / p₀ - 1) ∫_{A i} f)ᵢ` from
`L^{p₀}(μ; X₀)` to `ℓ^{p₀}(X₀)`. On a null cell the coordinate is zero. -/
@[simp]
theorem toFst_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace 0) :
    ComplexMethodSpace.toFst (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      WithLp.toLp p₀ fun i => ((μ.real (A i) ^ (p₀.toReal⁻¹ - 1) : ℝ) : ℂ) •
        ∫ a in A i, ComplexMethodSpace.toFst v a ∂μ := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toFst_analyticFamilyMap,
    ← PiLp.univ_sum_single (WithLp.toLp p₀ _)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply, PiLp.singleCLM_apply,
    ← PiLp.single_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [ofReal_zero, zero_mul, ← ofReal_zero,
    weight_smul_eq_rpow_smul measureReal_nonneg 0 fun h0 => by
    simp [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (hμA i)).1 h0)]]
  ring_nf

/-- At `θ = 1` the map to the cell values is `f ↦ (μ(A i) ^ (1 / p₁ - 1) ∫_{A i} f)ᵢ` from
`L^{p₁}(μ; X₁)` to `ℓ^{p₁}(X₁)`. On a null cell the coordinate is zero. -/
@[simp]
theorem toSnd_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace 1) :
    ComplexMethodSpace.toSnd (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      WithLp.toLp p₁ fun i => ((μ.real (A i) ^ (p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
        ∫ a in A i, ((ComplexMethodSpace.toSnd v : bochnerUpperEndpoint ℂ X₁ p₁ μ) :
          Lp X₁ p₁ μ) a ∂μ := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toSnd_analyticFamilyMap,
    ← PiLp.univ_sum_single (WithLp.toLp p₁ _)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply, Submodule.subtypeL_apply,
    PiLp.singleCLM_apply, ← PiLp.single_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [ofReal_zero, zero_mul, add_zero, ← ofReal_one,
    weight_smul_eq_rpow_smul measureReal_nonneg 1 fun h0 => by
    simp [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (hμA i)).1 h0)]]
  ring_nf

variable {hμA}

/-- **The map to the cell values does not increase norms.** For pairwise disjoint measurable sets
`A i` of finite measure,
`‖(μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ‖_{[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ} ≤
‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ}`, where the coordinate on a cell of measure zero is `0`. For `θ`
outside `[0, 1]` both spaces are zero. -/
theorem norm_bochnerToPiLpComplexMethod_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A))
    (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ‖C.bochnerToPiLpComplexMethod p₀ p₁ hμA v‖ ≤ ‖v‖ := by
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · simp [ComplexMethodSpace.eq_zero_of_notMem hθ v]
  rw [not_not] at hθ
  have hc₀ (i : ι) (t : ℝ) : μ.real (A i) ^ (1 - p₀.toReal⁻¹) *
      ‖weight (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹) (μ.real (A i)) (t * I)‖ ≤ 1 := by
    simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _
  have hc₁ (i : ι) (t : ℝ) : μ.real (A i) ^ (1 - p₁.toReal⁻¹) *
      ‖weight (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹) (μ.real (A i)) (1 + t * I)‖ ≤ 1 := by
    simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _
  refine (ComplexMethodSpace.norm_analyticFamilyMap_le _ hθ zero_le_one zero_le_one
    (fun t x => ?_) (fun t x => ?_) v).trans (by simp)
  · have h := TauCeti.norm_toLp_smul_setIntegral_le (fun i => (hA i).nullMeasurableSet) hμA
      hd.aedisjoint (fun i => hc₀ i t) x
    rw [← PiLp.univ_sum_single (WithLp.toLp p₀ _)] at h
    simpa using h
  · have h := TauCeti.norm_toLp_smul_setIntegral_le (fun i => (hA i).nullMeasurableSet) hμA
      hd.aedisjoint (fun i => hc₁ i t) (x : Lp X₁ p₁ μ)
    rw [← PiLp.univ_sum_single (WithLp.toLp p₁ _)] at h
    simpa using h

/-- The operator norm form of `norm_bochnerToPiLpComplexMethod_le`. -/
theorem opNorm_bochnerToPiLpComplexMethod_le (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ‖(C.bochnerToPiLpComplexMethod p₀ p₁ hμA :
      (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ →L[ℂ]
        (C.piLp ι p₀ p₁).ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using C.norm_bochnerToPiLpComplexMethod_le hA hd v

/-! ### Simple functions -/

variable {p q : ℝ≥0∞} [Fact (1 ≤ q)]

omit [DecidableEq ι] in
/-- On a cell of positive measure, the weighted cell integral of `f = ∑ i, 𝟙_{A i} x i` is
`μ(A i) ^ (1 / p) x i`, where `1 / p = (1 - θ) / p₀ + θ / p₁`. -/
private theorem weight_smul_bochnerSetIntegral_eq
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {u : (C.bochnerCouple p₀ p₁ μ).SumSpace}
    (hu : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed u =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i).nullMeasurableSet (hμA i) (x i))) {i : ι}
    (hi : μ (A i) ≠ 0) :
    ((μ.real (A i) ^ ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
      C.bochnerSetIntegral p₀ p₁ (hμA i) u = ((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i := by
  have hm : 0 < μ.real (A i) := ENNReal.toReal_pos hi (hμA i)
  rw [C.bochnerSetIntegral_eq_measureReal_smul hA hd x hu i, ← Complex.coe_smul, smul_smul,
    ← ofReal_mul, inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne'
      (one_pos.trans_le Fact.out).ne' hθ hp,
    ← Real.rpow_add_one hm.ne', sub_add_cancel]

/-- **The cell values of a simple function.** Let `f = ∑ i, 𝟙_{A i} x i` for pairwise disjoint
measurable sets `A i` of finite measure and `x i ∈ X₀ + X₁`, and let `1 / p = (1 - θ) / p₀ + θ / p₁`
with `p < ∞`. The map to the cell values sends `f`, seen in `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ`, to the
family `(μ(A i) ^ (1 / p) x i)ᵢ`. -/
theorem toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i).nullMeasurableSet (hμA i) (x i))) :
    ComplexMethodSpace.toSum (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      ∑ i, C.sumSingle p₀ p₁ i (((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i) := by
  have hp₀ (r : ℝ≥0∞) [Fact (1 ≤ r)] : r⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (one_pos.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_top.1 (by
    rw [hp]; exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp₀ p₀),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp₀ p₁)⟩)) hp_top
  have hnull (i : ι) (h0 : μ (A i) = 0) : ((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i = 0 := by
    simp [measureReal_def, h0, Real.zero_rpow (inv_pos.2 hp').ne']
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · -- outside `[0, 1]` the element is zero, so `x i = 0` on every cell of positive measure
    obtain rfl := ComplexMethodSpace.eq_zero_of_notMem hθ v
    simp only [map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rcases eq_or_ne (μ (A i)) 0 with h0 | h0
    · rw [hnull i h0, map_zero]
    · rw [eq_zero_of_sum_indicatorConstLp_eq_zero (x := x) hd
        (L1AddLinfty.ofLp_injective (𝕜 := ℂ) (by rw [← hv]; simp)) h0, smul_zero, map_zero]
  rw [not_not] at hθ
  rw [toSum_bochnerToPiLpComplexMethod]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rcases eq_or_ne (μ (A i)) 0 with h0 | h0
  · rw [hnull i h0, C.bochnerSetIntegral_eq_measureReal_smul hA hd x hv i]
    simp [measureReal_def, h0]
  · exact C.weight_smul_bochnerSetIntegral_eq hp hθ hA hd x hv h0

omit [DecidableEq ι] in
/-- **The values of a simple function in `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ` lie in `[X₀, X₁]_θ`.** Let
`f = ∑ i, 𝟙_{A i} x i` for pairwise disjoint measurable sets `A i` of finite measure and
`x i ∈ X₀ + X₁`, and let `1 / p = (1 - θ) / p₀ + θ / p₁`. If `f` lies in the complex interpolation
space of the Bochner couple, then on every cell of positive measure its value is an element `y` of
`[X₀, X₁]_θ` with `μ(A i) ^ (1 / p) ‖y‖_θ ≤ ‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ}`. -/
theorem exists_toSum_eq_and_rpow_mul_norm_le
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i).nullMeasurableSet (hμA i) (x i))) {i : ι}
    (hi : μ (A i) ≠ 0) :
    ∃ y : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum y = x i ∧
      μ.real (A i) ^ p.toReal⁻¹ * ‖y‖ ≤ ‖v‖ := by
  classical
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · -- outside `[0, 1]` the element is zero, and so is its value on a cell of positive measure
    obtain rfl := ComplexMethodSpace.eq_zero_of_notMem hθ v
    exact ⟨0, by rw [map_zero, eq_zero_of_sum_indicatorConstLp_eq_zero (x := x) hd
      (L1AddLinfty.ofLp_injective (𝕜 := ℂ) (by rw [← hv]; simp)) hi], by simp⟩
  rw [not_not] at hθ
  have hm : 0 < μ.real (A i) ^ p.toReal⁻¹ :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hi (hμA i)) _
  set w := ComplexMethodSpace.piLpProj p₀ p₁ i (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v)
  refine ⟨((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ)⁻¹ • w, ?_, ?_⟩
  · rw [map_smul, ComplexMethodSpace.toSum_piLpProj, toSum_bochnerToPiLpComplexMethod, map_sum,
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), sumProj_sumSingle,
      Pi.single_eq_same, C.weight_smul_bochnerSetIntegral_eq hp hθ hA hd x hv hi,
      inv_smul_smul₀ (ofReal_ne_zero.2 hm.ne')]
  · rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hm.le, mul_inv_cancel_left₀ hm.ne']
    exact (ComplexMethodSpace.norm_piLpProj_le _ _).trans
      (C.norm_bochnerToPiLpComplexMethod_le hA hd v)

end CellValues

/-! ### The reverse inclusion `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ ⊆ Lᵖ([X₀, X₁]_θ)` -/

section Reverse

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁]

variable {C} in
/-- **The reverse bound for simple functions.** For `0 < θ < 1` and `p < ∞`, an element `v` of
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ` whose underlying function is a simple function
`g ∈ Lᵖ(μ; [X₀, X₁]_θ)` has `‖g‖_p ≤ ‖v‖`. -/
private theorem norm_le_of_sumSpaceEmbed_toSum_eq (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : SimpleFunc α (C.ComplexMethodSpace θ)) {g : Lp (C.ComplexMethodSpace θ) p μ}
    (hfg : ⇑g =ᵐ[μ] f) {v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp g)) :
    ‖g‖ ≤ ‖v‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- `g` is the sum of the indicators of the cells `A y = f ⁻¹' {y}` of the nonzero values `y`
  obtain ⟨hμA, hd, hg⟩ := exists_eq_sum_indicatorConstLp_fiber hp_top hfg
  set S : Finset (C.ComplexMethodSpace θ) := f.range.erase 0
  set A : S → Set α := fun y => f ⁻¹' {y.val}
  have hA (y : S) : MeasurableSet (A y) := f.measurableSet_fiber _
  set c : S → ℂ := fun y => ((μ.real (A y) ^ p.toReal⁻¹ : ℝ) : ℂ)
  have hv' : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp
        (∑ y, indicatorConstLp p (hA y).nullMeasurableSet (hμA y)
          (ComplexMethodSpace.toSum y.val)) := by
    rw [hv, hg, ← ContinuousLinearMap.compLpL_apply, map_sum]
    simp only [ContinuousLinearMap.compLpL_apply,
      ContinuousLinearMap.compLp_indicatorConstLp _ (hA _)]
    -- the two sides differ only in their measurability proofs
    rfl
  -- the image `w` of `v` in `[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ` has coordinates `μ(A y) ^ (1 / p) y`
  set w := C.bochnerToPiLpComplexMethod p₀ p₁ hμA v
  have hw (y : S) : ComplexMethodSpace.piLpProj p₀ p₁ y w = c y • y.val := by
    refine ComplexMethodSpace.toSum_injective ?_
    rw [map_smul, ComplexMethodSpace.toSum_piLpProj,
      C.toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp hp hp_top hA hd _ hv',
      map_sum, Finset.sum_eq_single y (fun j _ hj => by simp [hj]) (by simp), sumProj_sumSingle,
      Pi.single_eq_same]
  have hnorm : ‖g‖ = ‖WithLp.toLp p fun y => ComplexMethodSpace.piLpProj p₀ p₁ y w‖ := by
    rw [funext hw, norm_toLp_smul_eq_norm_sum_indicatorConstLp hp0 hp_top hA hμA hd
      (fun y => by simp [c, Real.rpow_nonneg measureReal_nonneg]), ← hg]
  rw [hnorm]
  exact (ComplexMethodSpace.norm_toLp_piLpProj_le hθ hp w).trans
    (C.norm_bochnerToPiLpComplexMethod_le hA hd v)

variable (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- **The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` preserves norms** for
`0 < θ < 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and `p < ∞`. -/
@[simp]
theorem norm_lpToBochnerComplexMethod (f : Lp (C.ComplexMethodSpace θ) p μ) :
    ‖C.lpToBochnerComplexMethod (p₀ := p₀) (p₁ := p₁) (Ioo_subset_Icc_self hθ) hp hp_top f‖ =
      ‖f‖ := by
  refine ContinuousLinearMap.norm_liftOfSimpleFunc _ hp_top (fun g => ?_) f
  have hg := C.sumSpaceEmbed_toSum_lpToBochnerComplexMethod (p₀ := p₀) (p₁ := p₁)
    (Ioo_subset_Icc_self hθ) hp hp_top (g : Lp (C.ComplexMethodSpace θ) p μ)
  exact ⟨_, hg, norm_le_of_sumSpaceEmbed_toSum_eq hθ hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm hg⟩

/-- **The reverse inclusion `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ ⊆ Lᵖ([X₀, X₁]_θ)`.** For `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `p < ∞`, the inclusion
`Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` is onto. -/
theorem lpToBochnerComplexMethod_surjective [T2Space V] :
    Function.Surjective (C.lpToBochnerComplexMethod (μ := μ) (p₀ := p₀) (p₁ := p₁)
      (Ioo_subset_Icc_self hθ) hp hp_top) :=
  LinearIsometry.surjective_of_denseRange
    ⟨(C.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top).toLinearMap,
      C.norm_lpToBochnerComplexMethod hθ hp hp_top⟩
    (C.denseRange_lpToBochnerComplexMethod _ hp hp_top)

/-- **Complex interpolation of Bochner spaces (Bergh–Löfström, Theorem 5.1.2).** For `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `p < ∞`, the complex interpolation space of the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` is `Lᵖ(μ; [X₀, X₁]_θ)`, with equal norms:
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ = Lᵖ(μ; [X₀, X₁]_θ)`. The inverse is the inclusion
`lpToBochnerComplexMethod` (`bochnerComplexMethodEquiv_symm_apply`), and the equivalence keeps
the underlying function (`ofLp_toSum_compLp_bochnerComplexMethodEquiv`). -/
def bochnerComplexMethodEquiv [T2Space V] :
    (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ ≃ₗᵢ[ℂ] Lp (C.ComplexMethodSpace θ) p μ :=
  (LinearIsometry.equivOfDenseRange
    ⟨(C.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top).toLinearMap,
      C.norm_lpToBochnerComplexMethod hθ hp hp_top⟩
    (C.denseRange_lpToBochnerComplexMethod _ hp hp_top)).symm

@[simp]
theorem bochnerComplexMethodEquiv_symm_apply [T2Space V] (f : Lp (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerComplexMethodEquiv (p₀ := p₀) (p₁ := p₁) hθ hp hp_top).symm f =
      C.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f := by
  rw [bochnerComplexMethodEquiv, LinearIsometryEquiv.symm_symm]
  exact congrFun (LinearIsometry.coe_equivOfDenseRange _ _) f

@[simp]
theorem lpToBochnerComplexMethod_bochnerComplexMethodEquiv [T2Space V]
    (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    C.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top
      (C.bochnerComplexMethodEquiv hθ hp hp_top v) = v := by
  rw [← C.bochnerComplexMethodEquiv_symm_apply hθ hp hp_top, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem bochnerComplexMethodEquiv_lpToBochnerComplexMethod [T2Space V]
    (f : Lp (C.ComplexMethodSpace θ) p μ) :
    C.bochnerComplexMethodEquiv (p₀ := p₀) (p₁ := p₁) hθ hp hp_top
      (C.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f) = f := by
  rw [← C.bochnerComplexMethodEquiv_symm_apply hθ hp hp_top f, LinearIsometryEquiv.apply_symm_apply]

/-- `bochnerComplexMethodEquiv` keeps the underlying function: the image of `v`, with values taken
in `X₀ + X₁`, is the element of `L¹ + L^∞` that `v` represents. -/
@[simp]
theorem ofLp_toSum_compLp_bochnerComplexMethodEquiv [T2Space V]
    (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    L1AddLinfty.ofLp
        (ComplexMethodSpace.toSum.compLp (C.bochnerComplexMethodEquiv hθ hp hp_top v)) =
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) := by
  conv_rhs => rw [← C.lpToBochnerComplexMethod_bochnerComplexMethodEquiv hθ hp hp_top v]
  exact (C.sumSpaceEmbed_toSum_lpToBochnerComplexMethod _ hp hp_top _).symm

end Reverse

end TauCeti.CompatibleCouple
