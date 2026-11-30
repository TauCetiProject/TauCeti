/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Multiplication
public import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
public import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.Topology.Sets.Opens

/-!
# Vector-valued local Rellich compactness

For a finite-dimensional target, restriction of a weakly differentiable `Lᵖ` field to an open
set compactly contained in its domain is compact for every `1 ≤ p ≤ ∞`. No boundary condition or
boundedness of the ambient domain is required. The graph-space version retains an arbitrary
preceding space and field-selection map, so it also applies to higher weak-derivative steps.

`TauCeti.WeakDerivStep.restrictBaseL` restricts the selected field, and
`TauCeti.WeakDerivStep.isCompactOperator_restrictBaseL` proves its compactness. The proof
projects to scalar coordinates using `toW1pL`, applies
`TauCeti.W1p.isCompactOperator_valueL_restrictL`, and reconstructs the field in a finite basis
through `TauCeti.isCompactOperator_of_forall_isCompactOperator_compLpL_comp`.
Finite dimensionality of the target is essential: constant fields valued in an infinite
orthonormal sequence already obstruct local norm compactness.

Multiplying the selected field by an `L∞` function vanishing off a compact subset of the domain is
compact as well (`TauCeti.WeakDerivStep.isCompactOperator_multiplicationOperator_comp_prevL`), for
any base: the product only sees the field on a compactly contained open set, where it agrees with
the extension by zero of a compact restriction. In particular multiplication by a smooth function
with compact support in the domain, followed by the field, is compact
(`TauCeti.WeakDerivStep.isCompactOperator_comp_prevL_comp_smulLeftCLM`), over any base commuting
with multiplication by `L∞` functions. This localizes compactness on unbounded domains such as the
whole space.

In particular this supplies compact restriction of `W^{1,2}(ℝ,F)` paths to bounded intervals
(`TauCeti.WeakDerivStep.isCompactOperator_smul_restrictBaseL`), the compact error term in the
Fredholm estimates for first-order trajectory operators.

## Reference

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 9.16 (Rellich--Kondrachov); the vector-valued extension is coordinatewise.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff

variable {E F X : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {mu : Measure E} [mu.IsAddHaarMeasure] {Omega V : Opens E}
  {p : ENNReal} [Fact (1 ≤ p)]

/-- Restriction to a compactly contained open subset is compact for a finite-dimensional target
and `1 ≤ p ≤ ∞`. The preceding space need not be complete. -/
theorem isCompactOperator_restrictBaseL [FiniteDimensional ℝ F]
    (base : X →L[ℝ] Lp F p (mu.restrict Omega))
    (hVc : IsCompact (closure (V : Set E))) (hVO : closure (V : Set E) ⊆ Omega) :
    IsCompactOperator (restrictBaseL base (SetLike.coe_subset_coe.mp
      (subset_closure.trans hVO))) := by
  let hV : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  refine isCompactOperator_of_forall_isCompactOperator_compLpL_comp ℝ fun ℓ ↦ ?_
  have heq : (ℓ.compLpL p (mu.restrict V)).comp (restrictBaseL base hV) =
      ((W1p.valueL (mu := mu) (Omega := V) (p := p)).comp (W1p.restrictL hV)).comp
        (toW1pL base ℓ) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    refine ((ℓ.coeFn_compLpL (restrictBaseL base hV u)).trans
      ((restrictBaseL_apply_ae base hV u).fun_comp ℓ)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (W1p.value_restrictL_ae hV _).symm
    rw [value_toW1pL]
    exact (ℓ.coeFn_compLpL (base (prev base u))).symm.filter_mono
      (ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hV)))
  rw [← ContinuousLinearMap.coe_comp, heq]
  exact (W1p.isCompactOperator_valueL_restrictL hVc hVO).comp_clm (toW1pL base ℓ)

/-- **Compactness of localization by a multiplier.** For finite-dimensional `F` and `1 ≤ p ≤ ∞`,
let `a ∈ L∞(Ω)` vanish almost everywhere off a compact subset `K` of `Ω`. For any base
`base : X → Lᵖ(Ω, F)`, the map sending `u` in the graph space over `base` to the field
`a · base u ∈ Lᵖ(Ω, F)` is compact. No boundedness of `Ω` is needed. -/
theorem isCompactOperator_multiplicationOperator_comp_prevL [FiniteDimensional ℝ F]
    (base : X →L[ℝ] Lp F p (mu.restrict Omega)) {a : Lp ℝ ∞ (mu.restrict Omega)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) (ha : ∀ᵐ x ∂mu.restrict Omega, x ∉ K → a x = 0) :
    IsCompactOperator ((Lp.multiplicationOperator a).comp (base.comp (prevL base))) := by
  obtain ⟨V, hKV, hVΩ, hVc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  have hV : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  let ext := (TauCeti.extendByZeroLpₗᵢ (F := F) (p := p) ℝ mu
    V.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hV)).toContinuousLinearMap
  -- The product `a · base u` only sees `base u` on `V`, where `base u` agrees with the extension
  -- by zero of its restriction to `V`.
  have heq : (Lp.multiplicationOperator a).comp (base.comp (prevL base)) =
      ((Lp.multiplicationOperator a).comp ext).comp (restrictBaseL base hV) := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply, prevL_apply, ext,
      LinearIsometry.coe_toContinuousLinearMap]
    filter_upwards [Lp.multiplicationOperator_ae a (base (prev base u)),
      Lp.multiplicationOperator_ae a (TauCeti.extendByZeroLpₗᵢ ℝ mu
        V.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hV)
        (restrictBaseL base hV u)),
      TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem ℝ V.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hV) (restrictBaseL base hV u),
      ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).1
        (restrictBaseL_apply_ae base hV u)), ha] with x h₁ h₂ h₃ h₄ h₅
    by_cases hx : x ∈ V
    · rw [h₁, h₂, h₃ hx, h₄ hx]
    · rw [h₁, h₂, h₅ fun hxK ↦ hx (hKV hxK), zero_smul, zero_smul]
  rw [heq, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_restrictBaseL base hVc hVΩ).clm_comp _

/-- **Compactness of localization by a cutoff.** For finite-dimensional `F`, `1 ≤ p ≤ ∞`, a base
`T : Lᵖ(Ω, D) → Lᵖ(Ω, F)` commuting with multiplication by `L∞` functions, and a smooth `ψ` with
compact support inside `Ω`, the map sending `u` in the graph space over `T` to the field
`T (ψ u) = ψ T u ∈ Lᵖ(Ω, F)` is compact. For the identity base this is the map
`u ↦ ψ u` on `W^{1,p}(Ω, F)`. No boundedness of `Ω` is needed. -/
theorem isCompactOperator_comp_prevL_comp_smulLeftCLM [FiniteDimensional ℝ F] {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {T : Lp D p (mu.restrict Omega) →L[ℝ] Lp F p (mu.restrict Omega)}
    (hT : ∀ (a : Lp ℝ ∞ (mu.restrict Omega)) g,
      T (Lp.multiplicationOperator a g) = Lp.multiplicationOperator a (T g))
    {ψ : E → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Omega) (h₀ : ∃ C, ∀ x ∈ Omega, ‖ψ x‖ ≤ C)
    (h₁ : ∃ C, ∀ x ∈ Omega, ‖fderiv ℝ ψ x‖ ≤ C) (hc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Omega) :
    IsCompactOperator ((T.comp (prevL T)).comp (smulLeftCLM ψ hψ h₀ h₁ hT)) := by
  have hΩ := Omega.isOpen.measurableSet
  have heq : (T.comp (prevL T)).comp (smulLeftCLM ψ hψ h₀ h₁ hT) =
      (Lp.multiplicationOperator (linftyOfContinuousOn mu hψ.continuousOn hΩ h₀)).comp
        (T.comp (prevL T)) :=
    ContinuousLinearMap.ext fun u ↦ by simp [hT]
  rw [heq]
  refine isCompactOperator_multiplicationOperator_comp_prevL T hc.isCompact hψΩ ?_
  filter_upwards [coeFn_linftyOfContinuousOn (μ := mu) hψ.continuousOn hΩ h₀] with x hx hxK
  rw [hx, image_eq_zero_of_notMem_tsupport hxK]

/-- Restriction of `W^{1,2}(ℝ, F)` paths to a bounded interval, scaled by a constant, is
compact. -/
theorem isCompactOperator_smul_restrictBaseL [FiniteDimensional ℝ F] (K R : ℝ) :
    IsCompactOperator (K • restrictBaseL
      (ContinuousLinearMap.id ℝ (Lp F 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
      (V := ⟨Ioo (-R) R, isOpen_Ioo⟩) le_top) := by
  rw [FunLike.coe_smul]
  exact (isCompactOperator_restrictBaseL _
    (Metric.isBounded_Ioo (-R) R).isCompact_closure (by simp)).smul K

end TauCeti.WeakDerivStep
