/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ExtendSimpleFunc
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average

/-!
# Complex interpolation of Bochner spaces

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, `1 ≤ p₀, p₁ ≤ ∞`, `0 ≤ θ ≤ 1`
and `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`. Every `f ∈ Lᵖ(μ; [X₀, X₁]_θ)` lies in the
complex interpolation space of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`
(`TauCeti.CompatibleCouple.bochnerCouple`), with

`‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ} ≤ ‖f‖_{Lᵖ([X₀, X₁]_θ)}`.

This is one of the two inclusions of the isometry
`[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ = Lᵖ(μ; [X₀, X₁]_θ)` (Bergh–Löfström, Theorem 5.1.2). For a
single fibre `X₀ = X₁ = E` the corresponding inclusion is
`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`. The measure is arbitrary.

For the reverse inclusion, this file reduces simple functions to finite sequences. For pairwise
disjoint measurable sets `A i` of finite measure, the map

`f ↦ (μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ`

is a contraction `[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ → [ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ` for every
`1 ≤ p₀, p₁ ≤ ∞`. It sends a simple function `∑ i, 𝟙_{A i} x i` to `(μ(A i) ^ (1 / p) x i)ᵢ`, so
each value `x i` on a cell of positive measure lies in `[X₀, X₁]_θ`, with
`μ(A i) ^ (1 / p) ‖x i‖_θ ≤ ‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ}`. The reverse norm inequality for
finite `ℓᵖ` sums, `‖(‖u i‖_θ)ᵢ‖_{ℓᵖ} ≤ ‖u‖_{[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ}`, is not proved here.
Combined with it, the contraction would bound `‖f‖_{Lᵖ([X₀, X₁]_θ)}` by the interpolation norm of
a simple function.

## Main declarations

* `TauCeti.CompatibleCouple.lpToBochnerComplexMethod`: the inclusion
  `Lᵖ(μ; [X₀, X₁]_θ) → [L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ`, a continuous linear map of norm at most
  one (`norm_lpToBochnerComplexMethod_le`). It lies over the embedding of `Lᵖ(μ; X₀ + X₁)` into
  `L¹ + L^∞` (`sumSpaceEmbed_toSum_lpToBochnerComplexMethod`), and is injective.
* `TauCeti.CompatibleCouple.bochnerSetIntegral`: integration over a set of finite measure on the
  sum `L^{p₀}(μ; X₀) + L^{p₁}(μ; X₁)`, with values in `X₀ + X₁`
  (`bochnerSetIntegral_eq_setIntegral`).
* `TauCeti.CompatibleCouple.bochnerToPiLpComplexMethod`: the map to the weighted cell averages
  `[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ → [ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ`
  (`toSum_bochnerToPiLpComplexMethod`), a contraction for pairwise disjoint cells
  (`norm_bochnerToPiLpComplexMethod_le`). On simple functions it gives the weighted values
  (`toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp`).
* `TauCeti.CompatibleCouple.exists_toSum_eq_and_rpow_mul_norm_le`: the values of a simple function
  in `[L^{p₀}(μ; X₀), L^{p₁}(μ; X₁)]_θ` lie in `[X₀, X₁]_θ`, with the bound above.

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
`Lᵖ` for `p < ∞`, so the inclusion extends by continuity
(`TauCeti.CompatibleCouple.ComplexMethodSpace.extendSimpleFunc`).

The map to the cell values uses the inverse weights. The analytic family

`S z (g) = (mᵢ ^ ((1 - z) / p₀ + z / p₁ - 1) ∫_{Aᵢ} g)ᵢ`

maps `L^{p_k}(μ; X_k)` contractively into `ℓ^{p_k}(X_k)` on the line `re z = k`. There the weight
has modulus `mᵢ ^ (1 / p_k - 1)`, and Hölder's inequality on each cell gives
`mᵢ ^ (1 / p_k - 1) ‖∫_{Aᵢ} g‖ ≤ ‖g‖_{L^{p_k}(Aᵢ)}`. Since the cells are disjoint, these bounds
add up in `ℓ^{p_k}`. Stein's interpolation theorem then shows that `S θ` is a contraction.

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
  have ha : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ :=
    inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne' (one_pos.trans_le Fact.out).ne' hθ hp
  -- `u = (μ(A y) ^ (1 / p) y)_y` in `[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ`, and `T` with `T θ u = f`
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
        (c := fun y => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A y)) (t * I))
        (fun y => by simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _) x
    · rw [one_mul, ← Submodule.norm_coe]
      simpa [indicatorConstLp_smul] using norm_sum_indicatorConstLp_smul_le hA hμA hd
        (c := fun y => weight p₀.toReal⁻¹ p₁.toReal⁻¹ (μ.real (A y)) (1 + t * I))
        (fun y => by simpa [norm_weight] using rpow_mul_exp_neg_mul_log_le measureReal_nonneg _) x
    · rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, eq_sum_indicatorConstLp_fiber
        (φ := id) hS hμA hfg, ← norm_toLp_smul_eq_norm_sum_indicatorConstLp hp0 hp_top hA hμA hd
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
  ComplexMethodSpace.extendSimpleFunc _
    (exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc C hθ hp hp_top)

variable (hθ : θ ∈ Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` lies over the embedding into
`L¹ + L^∞`: the element it produces is the function `f`, with values taken in `X₀ + X₁`. -/
@[simp]
theorem sumSpaceEmbed_toSum_lpToBochnerComplexMethod (f : Lp (C.ComplexMethodSpace θ) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (ComplexMethodSpace.toSum (C.lpToBochnerComplexMethod hθ hp hp_top f)) =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp f) :=
  ComplexMethodSpace.sumSpaceEmbed_toSum_extendSimpleFunc _ hp_top f

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` does not increase norms. -/
theorem norm_lpToBochnerComplexMethod_le (f : Lp (C.ComplexMethodSpace θ) p μ) :
    ‖C.lpToBochnerComplexMethod hθ hp hp_top f‖ ≤ ‖f‖ :=
  ComplexMethodSpace.norm_extendSimpleFunc_le _ hp_top f

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` has operator norm at most one. -/
theorem opNorm_lpToBochnerComplexMethod_le :
    ‖(C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ)‖ ≤
      1 :=
  ComplexMethodSpace.opNorm_extendSimpleFunc_le _ hp_top

/-- The inclusion `Lᵖ([X₀, X₁]_θ) → [L^{p₀}(X₀), L^{p₁}(X₁)]_θ` is injective. -/
theorem lpToBochnerComplexMethod_injective :
    Function.Injective (C.lpToBochnerComplexMethod hθ hp hp_top :
      Lp (C.ComplexMethodSpace θ) p μ → (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :=
  ComplexMethodSpace.extendSimpleFunc_injective _ hp_top fun f g hfg =>
    ComplexMethodSpace.toSum.compLp_injective ComplexMethodSpace.toSum_injective
      (L1AddLinfty.ofLp_injective (by simpa using hfg))

end Inclusion

/-! ### Weighted cell integrals of an `Lᵖ` function -/

section CellBound

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **Hölder's inequality on one cell.** If `μ(A) ^ (1 - 1 / p) ‖c‖ ≤ 1`, then
`‖c ∫_A f‖ ≤ ‖f‖_{Lᵖ(A)}`. -/
private theorem eNorm_smul_setIntegral_le {p : ℝ≥0∞} (hp : 1 ≤ p) {A : Set α} (hμA : μ A ≠ ∞)
    {c : ℂ} (hc : μ.real A ^ (1 - p.toReal⁻¹) * ‖c‖ ≤ 1) (f : α → E) :
    ‖c • ∫ a in A, f a ∂μ‖ₑ ≤ eLpNorm f p (μ.restrict A) := by
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hm : 0 < μ.real A := ENNReal.toReal_pos h0 hμA
  -- `‖c‖ μ(A) ≤ μ(A) ^ (1 / p)`
  have hcm : ‖c‖ₑ * ‖μ.real A‖ₑ ≤ μ A ^ p.toReal⁻¹ := by
    rw [← ofReal_measureReal hμA, ENNReal.ofReal_rpow_of_pos hm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖c‖ * ‖μ.real A‖ = μ.real A ^ p.toReal⁻¹ * (μ.real A ^ (1 - p.toReal⁻¹) * ‖c‖) := by
          rw [Real.norm_of_nonneg hm.le, ← mul_assoc, ← Real.rpow_add hm, add_sub_cancel,
            Real.rpow_one, mul_comm]
      _ ≤ μ.real A ^ p.toReal⁻¹ := mul_le_of_le_one_right (by positivity) hc
  have hint : ∫ a in A, f a ∂μ = μ.real A • ⨍ a in A, f a ∂μ := by
    rw [setAverage_eq, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  rw [hint, eNorm_smul, eNorm_smul, ← mul_assoc]
  calc ‖c‖ₑ * ‖μ.real A‖ₑ * ‖⨍ a in A, f a ∂μ‖ₑ
      ≤ μ A ^ p.toReal⁻¹ * (μ A ^ (-p.toReal⁻¹) * eLpNorm f p (μ.restrict A)) :=
        mul_le_mul' hcm (enorm_setAverage_le hp)
    _ = eLpNorm f p (μ.restrict A) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ h0 hμA, add_neg_cancel, ENNReal.rpow_zero,
          one_mul]

/-- On pairwise disjoint cells `A i` of finite measure, the integrals `∫_{A i} f`, rescaled by
scalars with `μ(A i) ^ (1 - 1 / p) ‖c i‖ ≤ 1`, form a family whose `ℓᵖ` norm is at most `‖f‖_p`,
for `1 ≤ p ≤ ∞`. For `c i = μ(A i) ^ (1 / p - 1)` this family is `(μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ`. -/
private theorem norm_toLp_smul_setIntegral_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {c : ι → ℂ}
    (hc : ∀ i, μ.real (A i) ^ (1 - p.toReal⁻¹) * ‖c i‖ ≤ 1) (f : Lp E p μ) :
    ‖WithLp.toLp p fun i => c i • ∫ a in A i, f a ∂μ‖ ≤ ‖f‖ := by
  have hle (i : ι) : ‖c i • ∫ a in A i, f a ∂μ‖ₑ ≤ eLpNorm f p (μ.restrict (A i)) :=
    eNorm_smul_setIntegral_le Fact.out (hμA i) (hc i) f
  have hfin (i : ι) : eLpNorm f p (μ.restrict (A i)) ≠ ∞ :=
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (Lp.eLpNorm_lt_top f)).ne
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i => ?_) (norm_nonneg f)
    rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
    exact (hle i).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hf := Lp.aestronglyMeasurable f
  -- the `p`-th powers of the cell bounds add up to at most `‖f‖_p ^ p`
  have hsum : ∑ i, eLpNorm f p (μ.restrict (A i)) ^ p.toReal ≤ eLpNorm f p μ ^ p.toReal := by
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hf,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hf.restrict, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp'.ne', ENNReal.rpow_one]
    calc ∑ i, ∫⁻ a in A i, ‖f a‖ₑ ^ p.toReal ∂μ = ∫⁻ a in ⋃ i, A i, ‖f a‖ₑ ^ p.toReal ∂μ := by
          rw [lintegral_iUnion hA hd, tsum_fintype]
      _ ≤ ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
  rw [PiLp.norm_eq_sum hp', Lp.norm_def]
  calc (∑ i, ‖c i • ∫ a in A i, f a ∂μ‖ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (∑ i, (eLpNorm f p (μ.restrict (A i))).toReal ^ p.toReal) ^ (1 / p.toReal) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity)
          (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) ?_ hp'.le)
          (by positivity)
        rw [← toReal_eNorm]
        exact ENNReal.toReal_mono (hfin i) (hle i)
    _ ≤ (eLpNorm f p μ).toReal := by
        rw [← Real.rpow_le_rpow_iff (by positivity) ENNReal.toReal_nonneg hp', ← Real.rpow_mul
          (Finset.sum_nonneg fun i _ => by positivity), one_div_mul_cancel hp'.ne', Real.rpow_one]
        calc ∑ i, (eLpNorm f p (μ.restrict (A i))).toReal ^ p.toReal
            = (∑ i, eLpNorm f p (μ.restrict (A i)) ^ p.toReal).toReal := by
              rw [ENNReal.toReal_sum fun i _ => ENNReal.rpow_ne_top_of_nonneg hp'.le (hfin i)]
              simp [ENNReal.toReal_rpow]
          _ ≤ (eLpNorm f p μ ^ p.toReal).toReal :=
              ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp'.le (Lp.eLpNorm_ne_top f)) hsum
          _ = (eLpNorm f p μ).toReal ^ p.toReal := (ENNReal.toReal_rpow _ _).symm

end CellBound

/-! ### Cell integrals on the sum of the Bochner couple -/

section SetIntegral

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  [CompleteSpace X₀] [CompleteSpace X₁]

/-- Integration over a set `A` of finite measure, `u ↦ ∫_A u`, as a map from the sum
`L^{p₀}(μ; X₀) + L^{p₁}(μ; X₁)` of the Bochner couple to the sum `X₀ + X₁`. It is induced by the
set integrals on the two endpoints (`bochnerSetIntegral_fstToSum`, `bochnerSetIntegral_sndToSum`)
and is the integral over `A` of the function `u` with values in `X₀ + X₁`
(`bochnerSetIntegral_eq_setIntegral`). -/
def bochnerSetIntegral {A : Set α} (hμA : μ A ≠ ∞) :
    (C.bochnerCouple p₀ p₁ μ).SumSpace →L[ℂ] C.SumSpace :=
  (C.bochnerCouple p₀ p₁ μ).sumLift (C.fstToSum.comp (Set.setIntegralLp A hμA.lt_top))
    (C.sndToSum.comp ((Set.setIntegralLp A hμA.lt_top).comp
      (bochnerUpperEndpoint ℂ X₁ p₁ μ).subtypeL)) fun x => by
    have hA : Fact (μ A < ∞) := ⟨hμA.lt_top⟩
    obtain ⟨⟨f, g⟩, hfg⟩ := x
    have hx := (C.mem_bochnerCouple_inter_iff).1 hfg
    simp only [ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
      Submodule.subtypeL_apply, interFst_apply, interSnd_apply] at hx ⊢
    rw [← (C.fstToSum).integral_comp_comm ((Lp.memLp f).restrict A |>.integrable Fact.out),
      ← (C.sndToSum).integral_comp_comm
        ((Lp.memLp (g : Lp X₁ p₁ μ)).restrict A |>.integrable Fact.out)]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hx] with a ha
    exact C.sumSpaceEmbed_injective (by simpa using ha)

variable {p₀ p₁}

@[simp]
theorem bochnerSetIntegral_fstToSum {A : Set α} (hμA : μ A ≠ ∞) (f : Lp X₀ p₀ μ) :
    C.bochnerSetIntegral p₀ p₁ hμA ((C.bochnerCouple p₀ p₁ μ).fstToSum f) =
      C.fstToSum (∫ a in A, f a ∂μ) := by
  simp [bochnerSetIntegral]

@[simp]
theorem bochnerSetIntegral_sndToSum {A : Set α} (hμA : μ A ≠ ∞)
    (g : bochnerUpperEndpoint ℂ X₁ p₁ μ) :
    C.bochnerSetIntegral p₀ p₁ hμA ((C.bochnerCouple p₀ p₁ μ).sndToSum g) =
      C.sndToSum (∫ a in A, (g : Lp X₁ p₁ μ) a ∂μ) := by
  simp [bochnerSetIntegral]

/-- `bochnerSetIntegral` lies over the set integral: if an element `u` of the sum of the Bochner
couple is, in `L¹ + L^∞`, the function `g` with values in `X₀ + X₁`, then the integral of `u` over
`A` is that of `g`. -/
theorem bochnerSetIntegral_eq_setIntegral {q : ℝ≥0∞} [Fact (1 ≤ q)] {A : Set α}
    (hμA : μ A ≠ ∞) {u : (C.bochnerCouple p₀ p₁ μ).SumSpace} {g : Lp C.SumSpace q μ}
    (hug : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed u = L1AddLinfty.ofLp g) :
    C.bochnerSetIntegral p₀ p₁ hμA u = ∫ a in A, g a ∂μ := by
  have hA : Fact (μ A < ∞) := ⟨hμA.lt_top⟩
  obtain ⟨f₀, f₁, rfl⟩ := (C.bochnerCouple p₀ p₁ μ).exists_fstToSum_add_sndToSum_eq u
  have hint {r : ℝ≥0∞} [Fact (1 ≤ r)] (f : Lp C.SumSpace r μ) : IntegrableOn f A μ :=
    (Lp.memLp f).restrict A |>.integrable Fact.out
  -- in `L¹ + L^∞` the element is the sum of the two endpoint functions
  have hg : ⇑(C.fstToSum.compLp f₀) + ⇑(C.sndToSum.compLp (f₁ : Lp X₁ p₁ μ)) =ᵐ[μ] ⇑g := by
    refine (L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_iff ℂ).1 ?_
    simpa only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
      bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply,
      L1AddLinfty.sumSpaceEmbed_ofLp] using
      congrArg (CompatibleCouple.l1Linfty ℂ C.SumSpace μ).sumSpaceEmbed hug
  rw [map_add, bochnerSetIntegral_fstToSum, bochnerSetIntegral_sndToSum,
    integral_congr_ae (ae_restrict_of_ae hg.symm), integral_add' (hint _) (hint _),
    integral_congr_ae (ae_restrict_of_ae (C.fstToSum.coeFn_compLp f₀)),
    integral_congr_ae (ae_restrict_of_ae (C.sndToSum.coeFn_compLp (f₁ : Lp X₁ p₁ μ))),
    C.fstToSum.integral_comp_comm ((Lp.memLp f₀).restrict A |>.integrable Fact.out),
    C.sndToSum.integral_comp_comm ((Lp.memLp (f₁ : Lp X₁ p₁ μ)).restrict A |>.integrable Fact.out)]

end SetIntegral

/-! ### From the Bochner couple to the cell values -/

section CellValues

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}
  [CompleteSpace X₀] [CompleteSpace X₁] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Set α} (hμA : ∀ i, μ (A i) ≠ ∞)

/-- A combination of the coordinate inclusions `PiLp.singleCLM` is the family of its
coefficients. -/
private theorem sum_smul_singleCLM {q : ℝ≥0∞} {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (w : ι → ℂ) (y : ι → X) :
    ∑ i, w i • PiLp.singleCLM q ℂ (fun _ : ι => X) i (y i) = WithLp.toLp q fun i => w i • y i := by
  ext j
  simp [Pi.single_apply]

/-- The analytic family `z ↦ (μ(A i) ^ (-((1 - z) a₀ + z a₁)) ∫_{A i} (·))ᵢ` from the Bochner
couple to the couple `(ℓ^{p₀}(X₀), ℓ^{p₁}(X₁))`. -/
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
`(μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ`, where `1 / p = (1 - θ) / p₀ + θ / p₁`
(`toSum_bochnerToPiLpComplexMethod`). It is induced by the analytic family of weights
`μ(A i) ^ ((1 - z) / p₀ + z / p₁)` and, for pairwise disjoint sets, does not increase norms
(`norm_bochnerToPiLpComplexMethod_le`). -/
def bochnerToPiLpComplexMethod :
    (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ →L[ℂ] (C.piLp ι p₀ p₁).ComplexMethodSpace θ :=
  ComplexMethodSpace.analyticFamilyMap θ
    (isBoundedAnalyticFamily_weightedSetIntegral C p₀ p₁ hμA (1 - p₀.toReal⁻¹) (1 - p₁.toReal⁻¹))

variable {p₀ p₁}

/-- The map to the cell values lies over the weighted cell integrals
`u ↦ (μ(A i) ^ ((1 - θ) / p₀ + θ / p₁ - 1) ∫_{A i} u)ᵢ` of the sum spaces. -/
theorem toSum_bochnerToPiLpComplexMethod (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    ComplexMethodSpace.toSum (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      ∑ i, C.sumSingle p₀ p₁ i
        (((μ.real (A i) ^ ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
          C.bochnerSetIntegral p₀ p₁ (hμA i) (ComplexMethodSpace.toSum v)) := by
  rw [bochnerToPiLpComplexMethod, ComplexMethodSpace.toSum_analyticFamilyMap]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ← map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rcases eq_or_ne (μ (A i)) 0 with h0 | h0
  · -- on a null set the cell integral vanishes
    obtain ⟨x₀, x₁, hx⟩ := (C.bochnerCouple p₀ p₁ μ).exists_fstToSum_add_sndToSum_eq
      (ComplexMethodSpace.toSum v)
    simp [← hx, Measure.restrict_eq_zero.2 h0]
  · have hm : 0 < μ.real (A i) := ENNReal.toReal_pos h0 (hμA i)
    congr 1
    rw [weight, Real.rpow_def_of_pos hm, ofReal_exp]
    push_cast
    ring_nf

variable {hμA}

/-- **The map to the cell values does not increase norms.** For pairwise disjoint measurable sets
`A i` of finite measure,
`‖(μ(A i) ^ (1 / p) ⨍_{A i} f)ᵢ‖_{[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ} ≤
‖f‖_{[L^{p₀}(X₀), L^{p₁}(X₁)]_θ}`. For `θ` outside `[0, 1]` both spaces are zero. -/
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
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply, sum_smul_singleCLM, one_mul]
    exact norm_toLp_smul_setIntegral_le hA hμA hd (fun i => hc₀ i t) x
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
      Submodule.subtypeL_apply, sum_smul_singleCLM, one_mul]
    rw [← Submodule.norm_coe]
    exact norm_toLp_smul_setIntegral_le hA hμA hd (fun i => hc₁ i t) (x : Lp X₁ p₁ μ)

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
/-- The integral of `f = ∑ i, 𝟙_{A i} x i` over the cell `A i` is `μ(A i) x i`. -/
private theorem bochnerSetIntegral_eq_measureReal_smul (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace)
    {u : (C.bochnerCouple p₀ p₁ μ).SumSpace}
    (hu : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed u =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) (i : ι) :
    C.bochnerSetIntegral p₀ p₁ (hμA i) u = μ.real (A i) • x i := by
  classical
  rw [C.bochnerSetIntegral_eq_setIntegral (hμA i) hu, ← Set.setIntegralLp_apply (𝕜 := ℂ) _
    (hμA i).lt_top, map_sum, Finset.sum_eq_single i]
  · rw [Set.setIntegralLp_apply, setIntegral_indicatorConstLp (hA i), inter_self]
  · intro j _ hj
    rw [Set.setIntegralLp_apply, setIntegral_indicatorConstLp (hA i),
      Disjoint.inter_eq (hd hj), measureReal_empty, zero_smul]
  · simp

/-- **The cell values of a simple function.** Let `f = ∑ i, 𝟙_{A i} x i` for pairwise disjoint
measurable sets `A i` of finite measure and `x i ∈ X₀ + X₁`, and let `1 / p = (1 - θ) / p₀ + θ / p₁`
with `p < ∞`. The map to the cell values sends `f`, seen in `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ`, to the
family `(μ(A i) ^ (1 / p) x i)ᵢ`. -/
theorem toSum_bochnerToPiLpComplexMethod_of_eq_sum_indicatorConstLp
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ι → C.SumSpace) {v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ}
    (hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) :
    ComplexMethodSpace.toSum (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v) =
      ∑ i, C.sumSingle p₀ p₁ i (((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i) := by
  have hp₀ (r : ℝ≥0∞) [Fact (1 ≤ r)] : r⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (one_pos.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_top.1 (by
    rw [hp]; exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp₀ p₀),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp₀ p₁)⟩)) hp_top
  have hint := C.bochnerSetIntegral_eq_measureReal_smul hA hd x hv
  have hnull (i : ι) (h0 : μ (A i) = 0) : ((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i = 0 := by
    simp [measureReal_def, h0, Real.zero_rpow (inv_pos.2 hp').ne']
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · -- outside `[0, 1]` the element is zero, so `x i = 0` on every cell of positive measure
    obtain rfl := ComplexMethodSpace.eq_zero_of_notMem hθ v
    simp only [map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rcases eq_or_ne (μ (A i)) 0 with h0 | h0
    · rw [hnull i h0, map_zero]
    · have hx := hint i
      simp only [map_zero] at hx
      rw [eq_comm, smul_eq_zero_iff_right (r := μ.real (A i))
        (ENNReal.toReal_pos h0 (hμA i)).ne'] at hx
      rw [hx, smul_zero, map_zero]
  rw [not_not] at hθ
  have ha : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ :=
    inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne' (one_pos.trans_le Fact.out).ne' hθ hp
  rw [toSum_bochnerToPiLpComplexMethod, ← ha]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [hint, ← Complex.coe_smul, smul_smul, ← ofReal_mul]
  rcases eq_or_ne (μ (A i)) 0 with h0 | h0
  · simp [measureReal_def, h0, Real.zero_rpow (inv_pos.2 hp').ne']
  · have hm : 0 < μ.real (A i) := ENNReal.toReal_pos h0 (hμA i)
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]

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
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) {i : ι}
    (hi : μ (A i) ≠ 0) :
    ∃ y : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum y = x i ∧
      μ.real (A i) ^ p.toReal⁻¹ * ‖y‖ ≤ ‖v‖ := by
  classical
  have hint := C.bochnerSetIntegral_eq_measureReal_smul hA hd x hv i
  have hm₀ : 0 < μ.real (A i) := ENNReal.toReal_pos hi (hμA i)
  by_cases hθ : θ ∉ Icc (0 : ℝ) 1
  · -- outside `[0, 1]` the element is zero, and so is its value on a cell of positive measure
    obtain rfl := ComplexMethodSpace.eq_zero_of_notMem hθ v
    simp only [map_zero] at hint
    rw [eq_comm, smul_eq_zero_iff_right (r := μ.real (A i)) hm₀.ne'] at hint
    exact ⟨0, by rw [map_zero, hint], by simp⟩
  rw [not_not] at hθ
  have ha : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ :=
    inv_toReal_eq_of_inv_eq (one_pos.trans_le Fact.out).ne' (one_pos.trans_le Fact.out).ne' hθ hp
  have hm : 0 < μ.real (A i) ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hm₀ _
  have hw : ((μ.real (A i) ^ ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ - 1) : ℝ) : ℂ) •
      μ.real (A i) • x i = ((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ) • x i := by
    rw [← Complex.coe_smul, smul_smul, ← ofReal_mul, ← ha, ← Real.rpow_add_one hm₀.ne',
      sub_add_cancel]
  set w := ComplexMethodSpace.piLpProj p₀ p₁ i (C.bochnerToPiLpComplexMethod p₀ p₁ hμA v)
  refine ⟨((μ.real (A i) ^ p.toReal⁻¹ : ℝ) : ℂ)⁻¹ • w, ?_, ?_⟩
  · rw [map_smul, ComplexMethodSpace.toSum_piLpProj, toSum_bochnerToPiLpComplexMethod, map_sum,
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), sumProj_sumSingle,
      Pi.single_eq_same, hint, hw, inv_smul_smul₀ (ofReal_ne_zero.2 hm.ne')]
  · rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hm.le, mul_inv_cancel_left₀ hm.ne']
    exact (ComplexMethodSpace.norm_piLpProj_le _ _).trans
      (C.norm_bochnerToPiLpComplexMethod_le hA hd v)

end CellValues

end TauCeti.CompatibleCouple
