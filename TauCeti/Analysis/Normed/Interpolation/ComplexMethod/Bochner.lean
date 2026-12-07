/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Complex interpolation of Bochner spaces: `L^{p_θ}([X₀, X₁]_θ) ⊆ [L^{p₀}(X₀), L^{p₁}(X₁)]_θ`

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, `1 ≤ p₀, p₁ ≤ ∞`, `0 ≤ θ ≤ 1`
and `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`. Every `f ∈ Lᵖ(μ; [X₀, X₁]_θ)` lies in the
complex interpolation space of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`
(`TauCeti.CompatibleCouple.bochnerCouple`), with

`‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ} ≤ ‖f‖_{Lᵖ([X₀, X₁]_θ)}`.

This is one of the two inclusions of the isometry
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ = Lᵖ(μ; [X₀, X₁]_θ)` (Bergh–Löfström, Theorem 5.1.2). For a
single fibre `X₀ = X₁ = E` the corresponding inclusion is
`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`. The measure is arbitrary.

## Main declarations

* `TauCeti.CompatibleCouple.lpToBochnerComplexMethod`: the inclusion
  `Lᵖ(μ; [X₀, X₁]_θ) → [L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ`, a continuous linear map of norm at most
  one (`norm_lpToBochnerComplexMethod_le`). It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into
  `L¹ + L^∞` (`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`), and is injective.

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
contraction of the complex interpolation spaces, and `T θ u = f`. Simple functions are dense in
`Lᵖ` for `p < ∞`, so the inclusion extends by continuity.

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

/-- At the real point `θ` the weight with `m > 0` cancels `m ^ ((1 - θ) a₀ + θ a₁)`. -/
private theorem weight_ofReal_mul_rpow {a₀ a₁ m : ℝ} (hm : 0 < m) (θ : ℝ) :
    weight a₀ a₁ m θ * ((m ^ ((1 - θ) * a₀ + θ * a₁) : ℝ) : ℂ) = 1 := by
  have h : weight a₀ a₁ m θ =
      ((Real.exp (-(((1 - θ) * a₀ + θ * a₁) * Real.log m)) : ℝ) : ℂ) := by
    rw [weight, ofReal_exp]
    push_cast
    ring_nf
  rw [h, ← ofReal_mul, Real.rpow_def_of_pos hm, ← Real.exp_add]
  simp [mul_comm]

end Weight

/-! ### Contractivity of the boundary operators -/

section Boundary

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- On pairwise disjoint sets `A i` of finite measure, the vectors `c i • x i` with
`|c i| = μ(A i) ^ (-1 / q)` form a function whose `L^q` norm is at most the `ℓ^q` norm of `x`. -/
private theorem norm_sum_indicatorConstLp_smul_le {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℂ)
    (hc : ∀ i, ‖c i‖ = Real.exp (-(q.toReal⁻¹ * Real.log (μ.real (A i)))))
    (x : PiLp q fun _ : ι => E) :
    ‖∑ i, indicatorConstLp q (hA i) (hμA i) (c i • x i)‖ ≤ ‖x‖ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rcases eq_or_ne q ∞ with rfl | hq
  · -- at `q = ∞` the weights have modulus one
    have hμU : μ (⋃ i, A i) ≠ ∞ := (measure_iUnion_fintype_le μ A).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hμA i).lt_top) |>.ne
    have h := norm_sum_indicatorConstLp_le (p := ∞) hA hμA hd (MeasurableSet.iUnion hA) hμU
      (fun i => subset_iUnion A i) (norm_nonneg x)
      (c := fun i => c i • x i) fun i => by
        rw [norm_smul, hc i]
        simpa using PiLp.norm_apply_le x i
    simpa using h
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    rw [norm_sum_indicatorConstLp hq0 hq hA hμA hd, PiLp.norm_eq_sum hr]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity)
      (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← mul_assoc, hc i]
    refine mul_le_of_le_one_left (by positivity) ?_
    -- `μ(A i) * (μ(A i) ^ (-1 / q)) ^ q ≤ 1`, with equality unless `μ(A i) = 0`
    rcases (measureReal_nonneg (μ := μ) (s := A i)).eq_or_lt with hm | hm
    · simp [← hm]
    rw [← Real.exp_mul, show -(q.toReal⁻¹ * Real.log (μ.real (A i))) * q.toReal =
      -Real.log (μ.real (A i)) by field_simp, Real.exp_neg, Real.exp_log hm,
      mul_inv_cancel₀ hm.ne']

end Boundary

/-! ### The bound for simple functions -/

section SimpleFunc

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] {C : CompatibleCouple ℂ X₀ X₁ V} {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

omit [Fact (1 ≤ p)] in
/-- At `z = θ`, the weighted indicator of `m ^ a • v`, with `m` the measure of the set and `a` the
interpolated inverse exponent, is the indicator of `v`. -/
private theorem weight_smul_indicatorConstLp {a₀ a₁ : ℝ} {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (v : C.SumSpace) :
    weight a₀ a₁ (μ.real A) θ • indicatorConstLp p hA hμA
        ((((μ.real A) ^ ((1 - θ) * a₀ + θ * a₁) : ℝ) : ℂ) • v) =
      indicatorConstLp p hA hμA v := by
  by_cases hm : μ A = 0
  · rw [indicatorConstLp_eq_zero_iff.2 (Or.inl hm), indicatorConstLp_eq_zero_iff.2 (Or.inl hm),
      smul_zero]
  rw [indicatorConstLp_smul, smul_smul,
    weight_ofReal_mul_rpow (m := μ.real A) (ENNReal.toReal_pos hm hμA) θ, one_smul]

/-- On pairwise disjoint sets `A i` of finite measure, the family `(μ(A i) ^ (1 / p) • y i)ᵢ` has
the `ℓᵖ` norm of the function `∑ i, 𝟙_{A i} y i` in `Lᵖ`, for `0 < p < ∞`. -/
private theorem norm_toLp_rpow_smul_eq {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A)) (hp_top : p ≠ ∞)
    (y : ι → E) :
    ‖WithLp.toLp p fun i => (((μ.real (A i)) ^ p.toReal⁻¹ : ℝ) : ℂ) • y i‖ =
      ‖∑ i, indicatorConstLp p (hA i) (hμA i) (y i)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [norm_sum_indicatorConstLp hp0 hp_top hA hμA hd, PiLp.norm_eq_sum hr]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : 0 ≤ μ.real (A i) := measureReal_nonneg
  simp only [norm_smul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hm _)]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hm,
    inv_mul_cancel₀ hr.ne', Real.rpow_one]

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
  -- the cells `A y = f ⁻¹' {y}` of the nonzero values `y` of `f`, of finite measure
  set S : Finset (C.ComplexMethodSpace θ) := f.range.filter (· ≠ 0)
  have hS (a : α) : f a ∉ S → f a = 0 := fun h =>
    not_not.1 fun h' => h (Finset.mem_filter.2 ⟨f.mem_range_self a, h'⟩)
  set A : S → Set α := fun y => f ⁻¹' {y.val}
  have hA (y : S) : MeasurableSet (A y) := f.measurableSet_fiber _
  have hμA (y : S) : μ (A y) ≠ ∞ := (SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hp_top f
    ((Lp.memLp g).ae_eq hfg) y.val (Finset.mem_filter.1 y.property).2).ne
  have hd : Pairwise (Function.onFun Disjoint A) := fun y y' hyy' =>
    Disjoint.preimage f (disjoint_singleton.2 fun h => hyy' (Subtype.ext h))
  have ha : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ := inv_toReal_eq_of_inv_eq
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne' (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne'
    hθ hp
  -- the family `u = (μ(A y) ^ (1 / p) y)_y` in `[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ`, and the analytic
  -- family `T` with `T θ u = f`
  set u : PiLp p fun _ : S => C.ComplexMethodSpace θ :=
    WithLp.toLp p fun y => (((μ.real (A y)) ^ p.toReal⁻¹ : ℝ) : ℂ) • y.val
  have hT := isBoundedAnalyticFamily_weightedIndicator C p₀ p₁ hA hμA p₀.toReal⁻¹ p₁.toReal⁻¹
  refine ⟨ComplexMethodSpace.analyticFamilyMap θ hT
    (ComplexMethodSpace.ofPiLp hθ hp (fun h => absurd h hp_top) u), ?_, ?_⟩
  · rw [ComplexMethodSpace.toSum_analyticFamilyMap,
      eq_sum_indicatorConstLp_fiber (φ := fun y => ComplexMethodSpace.toSum y)
        (fun a ha => by rw [hS a ha, map_zero]) hμA
        ((ContinuousLinearMap.coeFn_compLp' _ g).trans (hfg.fun_comp _)), map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hu_y : ComplexMethodSpace.toSum (u y) = (((μ.real (A y)) ^
        ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) : ℝ) : ℂ) • ComplexMethodSpace.toSum y.val := by
      simp [u, ha]
    rw [C.sumSpaceEmbed_bochnerIndicator p, ← ComplexMethodSpace.toSum_piLpProj,
      ComplexMethodSpace.piLpProj_ofPiLp, hu_y,
      ← map_smul (L1AddLinfty.ofLp : Lp C.SumSpace p μ →L[ℂ] L1AddLinfty ℂ C.SumSpace μ),
      weight_smul_indicatorConstLp (hA y) (hμA y)]
  · -- Stein's interpolation theorem with contractive boundary operators
    refine (ComplexMethodSpace.norm_analyticFamilyMap_le hT hθ zero_le_one zero_le_one
      (fun t x => ?_) (fun t x => ?_) _).trans ?_
    · rw [one_mul]
      simpa [indicatorConstLp_smul] using norm_sum_indicatorConstLp_smul_le hA hμA hd
        (fun y => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A y)) (t * I))
        (fun y => by simp [norm_weight]) x
    · rw [one_mul, ← Submodule.norm_coe]
      simpa [indicatorConstLp_smul] using norm_sum_indicatorConstLp_smul_le hA hμA hd
        (fun y => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A y)) (1 + t * I))
        (fun y => by simp [norm_weight]) x
    · rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, eq_sum_indicatorConstLp_fiber
        (φ := id) hS hμA hfg, ← norm_toLp_rpow_smul_eq hA hμA hd hp_top]
      exact ComplexMethodSpace.norm_ofPiLp_le hθ hp _ u

attribute [local instance] Lp.simpleFunc.module

variable (C) in
/-- `exists_sumSpaceEmbed_toSum_eq_and_norm_le` for the simple functions of `Lᵖ`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.ComplexMethodSpace θ) p μ) :
    ∃ v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ,
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp (g : Lp (C.ComplexMethodSpace θ) p μ)) ∧
        ‖v‖ ≤ ‖(g : Lp (C.ComplexMethodSpace θ) p μ)‖ :=
  exists_sumSpaceEmbed_toSum_eq_and_norm_le C hθ hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (g : Lp (C.ComplexMethodSpace θ) p μ) (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm

/-- Elements of `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ` are determined by their images in `L¹ + L^∞`. -/
private theorem eq_of_sumSpaceEmbed_toSum_eq
    {u v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (h : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum u) =
      (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v)) : u = v :=
  ComplexMethodSpace.toSum_injective ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective h)

variable (C) in
/-- The element of `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ` chosen for a simple function `g` is `g`. -/
private theorem sumSpaceEmbed_toSum_choose (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum
        (exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top g).choose) =
      L1AddLinfty.ofLp
        (ComplexMethodSpace.toSum.compLp (g : Lp (C.ComplexMethodSpace θ) p μ)) :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top g).choose_spec.1

variable (C) in
/-- The inclusion of the simple functions of `Lᵖ(μ; [X₀, X₁]_θ)` into
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ`. -/
private def simpleFuncToBochnerComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    Lp.simpleFunc (C.ComplexMethodSpace θ) p μ →ₗ[ℂ]
      (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ where
  toFun g := (exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top g).choose
  map_add' g h := eq_of_sumSpaceEmbed_toSum_eq <| by
    rw [sumSpaceEmbed_toSum_choose C hθ hp hp_top, map_add, map_add,
      sumSpaceEmbed_toSum_choose C hθ hp hp_top, sumSpaceEmbed_toSum_choose C hθ hp hp_top,
      AddSubgroup.coe_add, ContinuousLinearMap.compLp_add, map_add]
  map_smul' c g := eq_of_sumSpaceEmbed_toSum_eq <| by
    rw [sumSpaceEmbed_toSum_choose C hθ hp hp_top, map_smul, map_smul,
      sumSpaceEmbed_toSum_choose C hθ hp hp_top, Lp.simpleFunc.coe_smul,
      ContinuousLinearMap.compLp_smul, RingHom.id_apply, map_smul]

private theorem sumSpaceEmbed_toSum_simpleFuncToBochnerComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (ComplexMethodSpace.toSum (simpleFuncToBochnerComplexMethod C hθ hp hp_top g)) =
      L1AddLinfty.ofLp
        (ComplexMethodSpace.toSum.compLp (g : Lp (C.ComplexMethodSpace θ) p μ)) :=
  sumSpaceEmbed_toSum_choose C hθ hp hp_top g

private theorem norm_simpleFuncToBochnerComplexMethod_le (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc (C.ComplexMethodSpace θ) p μ) :
    ‖simpleFuncToBochnerComplexMethod C hθ hp hp_top g‖ ≤
      1 * ‖Lp.simpleFunc.coeToLp α (C.ComplexMethodSpace θ) ℂ g‖ := by
  rw [one_mul]
  exact (exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top g).choose_spec.2

end SimpleFunc

/-! ### The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` -/

section Inclusion

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁]

attribute [local instance] Lp.simpleFunc.module

/-- **Complex interpolation of Bochner spaces, `Lᵖ([X₀, X₁]_θ) ⊆ [L^{p₀}(X₀), L^{p₁}(X₁)]_θ`.**
For `0 ≤ θ ≤ 1` and the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the
inclusion of `Lᵖ(μ; [X₀, X₁]_θ)` into the complex interpolation space of the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`. It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into
`L¹ + L^∞` (`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`) and has norm at most one
(`norm_lpToBochnerComplexMethod_le`). -/
def lpToBochnerComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ :=
  (simpleFuncToBochnerComplexMethod C hθ hp hp_top).extendOfNorm
    (Lp.simpleFunc.coeToLp α (C.ComplexMethodSpace θ) ℂ :
      Lp.simpleFunc (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (C.ComplexMethodSpace θ) p μ).toLinearMap

variable (hθ : θ ∈ Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` lies over the embedding into
`L¹ + L^∞`: the element it produces is the function `f`, with values taken in `X₀ + X₁`. -/
@[simp]
theorem sumSpaceEmbed_toSum_lpToBochnerComplexMethod (f : Lp (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (ComplexMethodSpace.toSum (C.lpToBochnerComplexMethod hθ hp hp_top f)) =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp f) := by
  refine congrFun ((Lp.simpleFunc.denseRange hp_top).equalizer
    ((C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed.comp
      (ComplexMethodSpace.toSum.comp (C.lpToBochnerComplexMethod hθ hp hp_top))).continuous
    ((L1AddLinfty.ofLp : Lp C.SumSpace p μ →L[ℂ] L1AddLinfty ℂ C.SumSpace μ).comp
      (ComplexMethodSpace.toSum.compLpL p μ)).continuous (funext fun g => ?_)) f
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.compLpL_apply]
  rw [← sumSpaceEmbed_toSum_simpleFuncToBochnerComplexMethod hθ hp hp_top g,
    lpToBochnerComplexMethod]
  congr 2
  exact LinearMap.extendOfNorm_eq (Lp.simpleFunc.denseRange hp_top)
    ⟨1, norm_simpleFuncToBochnerComplexMethod_le hθ hp hp_top⟩ g

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` does not increase norms. -/
theorem norm_lpToBochnerComplexMethod_le (f : Lp (C.ComplexMethodSpace θ) p μ) :
    ‖C.lpToBochnerComplexMethod hθ hp hp_top f‖ ≤ ‖f‖ := by
  rw [lpToBochnerComplexMethod]
  simpa using LinearMap.norm_extendOfNorm_apply_le (Lp.simpleFunc.denseRange hp_top) 1
    (norm_simpleFuncToBochnerComplexMethod_le hθ hp hp_top) f

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` has operator norm at most one. -/
theorem opNorm_lpToBochnerComplexMethod_le :
    ‖(C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ)‖ ≤
      1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using C.norm_lpToBochnerComplexMethod_le hθ hp hp_top f

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` is injective. -/
theorem lpToBochnerComplexMethod_injective :
    Function.Injective (C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ → (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :=
  fun f g h => by
    have := congrArg (fun u => (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
      (ComplexMethodSpace.toSum u)) h
    simp only [sumSpaceEmbed_toSum_lpToBochnerComplexMethod] at this
    exact ComplexMethodSpace.toSum.compLp_injective ComplexMethodSpace.toSum_injective
      (L1AddLinfty.ofLp_injective this)

end Inclusion

end TauCeti.CompatibleCouple
