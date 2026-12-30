/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel.Order
import TauCeti.Analysis.CStarAlgebra.CauchySchwarz
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Integration of bounded Borel symbols against a POVM

For a positive operator-valued measure `E` on `X` acting on a complex Hilbert space `H`, this file
constructs the operator integral `E.integral : BoundedBorelFunction X →CP (H →L[ℂ] H)` as a
unital completely positive map.

On a simple symbol `s`, the integral is the finite sum `∑ c ∈ s.range, c • E(s ⁻¹' {c})`.
This module implements the shared extension construction for both POVMs and PVMs (which
specialize it in `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Integral.lean` by adding
multiplicativity): we build the simple-function integral via `SimpleFunc.setToSimpleFunc` and
extend it by continuity via `LinearMap.extendOfNorm`. The C⋆-algebra norm bound
`Finset.norm_sum_smul_le_of_nonneg` gives the contraction bound
`‖E.simpleIntegral s‖ ≤ ‖s‖` for the supremum norm. Simple symbols are dense in
`BoundedBorelFunction X`, so the integral extends uniquely by continuity (`LinearMap.extendOfNorm`)
to a bounded linear map whose diagonal matrix elements are Bochner integrals against `E.diag ξ`.
Positivity follows directly from the pointwise order characterization
`BoundedBorelFunction.nonneg_iff`, and complete positivity follows from commutativity of the
domain (`PositiveLinearMap.toCompletelyPositiveMapOfCommDomain`).

## Main declarations

* `TauCeti.PosOpValMeasure.integral`: the integration map
  `BoundedBorelFunction X →CP (H →L[ℂ] H)`.
* `TauCeti.PosOpValMeasure.sum_effect_preimage_singleton`: the fibre effects of a simple function
  sum to `1`.
* `TauCeti.PosOpValMeasure.continuous_integral`, `norm_integral_le`, `eq_integral_of_continuous`:
  continuity, contractivity, and uniqueness from simple symbols.
* `TauCeti.PosOpValMeasure.integral_ofSimpleFunc`, `integral_ofSimpleFunc_map`,
  `integral_indicator`, `integral_one`, `integral_algebraMap`: values on simple symbols,
  partitioned symbols, indicators, the unit, and scalars.
* `TauCeti.PosOpValMeasure.integral_mem_closure_span_effect`,
  `topologicalClosure_span_integral_eq`, `intertwines_integral_of_intertwines_effect`: closed-span
  and intertwining properties for bounded Borel integrals.
* `TauCeti.PosOpValMeasure.integral_diag_eq_inner_integral`: diagonal matrix elements are
  integrals against `E.diag ξ`.
* `TauCeti.PosOpValMeasure.compress_integral`, `integral_map`: compatibility with isometric
  compression and measurable pushforward.

## Provenance

The simple-function extension construction and the change-of-variables proof (`integral_map`)
generalize and are adapted from `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Integral.lean`
and `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Map.lean` (AIQ-Kitware DKPS formalization,
Copyright (c) 2026 Kitware, Inc., Apache-2.0).

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Chapter 4.
* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  Theorem 4.
* AIQ-Kitware, *DKPS formalization*,
  https://github.com/AIQ-Kitware/aiq-dkps-formalization.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace ENNReal ComplexOrder CStarAlgebra

namespace TauCeti
namespace PosOpValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Simple symbols -/

open scoped Classical in
/-- The effect field of `E`, extended by zero to non-measurable sets. -/
private def effectOrZero (E : PosOpValMeasure X H) (B : Set X) : H →L[ℂ] H :=
  if hB : MeasurableSet B then E.effect B hB else 0

private theorem effectOrZero_of_measurableSet (E : PosOpValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) : E.effectOrZero B = E.effect B hB := by
  simp [effectOrZero, hB]

/-- The real-linear set function `B ↦ (c ↦ c • E(B))` extended by `SimpleFunc.setToSimpleFunc`. -/
private def smulEffect (E : PosOpValMeasure X H) (B : Set X) : ℂ →L[ℝ] H →L[ℂ] H :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight (E.effectOrZero B)

private theorem smulEffect_apply (E : PosOpValMeasure X H) (B : Set X) (c : ℂ) :
    E.smulEffect B c = c • E.effectOrZero B :=
  rfl

private theorem finMeasAdditive_smulEffect (E : PosOpValMeasure X H) :
    FinMeasAdditive (0 : Measure X) E.smulEffect := by
  intro s t hs ht _ _ hst
  ext c : 1
  simp [smulEffect_apply, effectOrZero_of_measurableSet E (hs.union ht),
    effectOrZero_of_measurableSet E hs, effectOrZero_of_measurableSet E ht,
    E.effect_union hs ht hst]

private theorem setToSimpleFunc_smulEffect_add (E : PosOpValMeasure X H) (s t : SimpleFunc X ℂ) :
    (s + t).setToSimpleFunc E.smulEffect =
      s.setToSimpleFunc E.smulEffect + t.setToSimpleFunc E.smulEffect :=
  SimpleFunc.setToSimpleFunc_add _ E.finMeasAdditive_smulEffect integrable_zero_measure
    integrable_zero_measure

/-- The integral of simple symbols against `E`, as a complex-linear map. -/
private def simpleIntegral (E : PosOpValMeasure X H) : SimpleFunc X ℂ →ₗ[ℂ] (H →L[ℂ] H) where
  toFun s := s.setToSimpleFunc E.smulEffect
  map_add' := E.setToSimpleFunc_smulEffect_add
  map_smul' c s :=
    SimpleFunc.setToSimpleFunc_smul E.smulEffect E.finMeasAdditive_smulEffect
      (fun a B b => by simp [smulEffect_apply, smul_smul]) c integrable_zero_measure

private theorem simpleIntegral_apply (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.simpleIntegral s =
      ∑ c ∈ s.range, c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  simp only [simpleIntegral, LinearMap.coe_mk, AddHom.coe_mk, SimpleFunc.setToSimpleFunc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smulEffect_apply, effectOrZero_of_measurableSet]

/-- The effects of the fibres of a simple function sum to the identity operator. -/
theorem sum_effect_preimage_singleton (E : PosOpValMeasure X H) {α : Type*}
    (s : SimpleFunc X α) :
    ∑ c ∈ s.range, E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) = 1 := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  rw [sum_apply, inner_sum]
  simp only [E.inner_effect, ← measureReal_def, ← Complex.ofReal_sum]
  rw [sum_measureReal_preimage_singleton s.range (fun c _ => s.measurableSet_fiber c)]
  simp [SimpleFunc.coe_range, Set.preimage_range, ContinuousLinearMap.one_def]

/-- Diagonal matrix elements of the integral of a simple symbol are integrals against `E.diag ξ`. -/
private theorem integral_diag_eq_inner_simpleIntegral (E : PosOpValMeasure X H)
    (s : SimpleFunc X ℂ) (ξ : H) : ∫ x, s x ∂(E.diag ξ) = ⟪ξ, E.simpleIntegral s ξ⟫_ℂ := by
  rw [← s.integral_eq_integral (SimpleFunc.integrable_of_isFiniteMeasure s),
    SimpleFunc.integral_eq, simpleIntegral_apply]
  simp [inner_sum, inner_smul_right, E.inner_effect, measureReal_def, mul_comm]

/-- The integral of a simple symbol is bounded in operator norm by its supremum norm, via the
C⋆-algebra Cauchy–Schwarz norm bound applied to the fibre effects. -/
private theorem norm_simpleIntegral_le (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    ‖E.simpleIntegral s‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
  rw [simpleIntegral_apply]
  refine (Finset.norm_sum_smul_le_of_nonneg (D := H →L[ℂ] H) s.range id
    (fun c => E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c))
    (fun _ _ => E.effect_nonneg _ _) (norm_nonneg (BoundedBorelFunction.ofSimpleFunc s))
    fun c hc => ?_).trans ?_
  · obtain ⟨x, hx⟩ := s.mem_range.mp hc
    simpa [hx] using BoundedBorelFunction.norm_coe_le_norm (BoundedBorelFunction.ofSimpleFunc s) x
  · rw [E.sum_effect_preimage_singleton s, ContinuousLinearMap.one_def]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-! ## Extension to all bounded Borel symbols -/

private def integralCLM (E : PosOpValMeasure X H) :
    BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H) :=
  E.simpleIntegral.extendOfNorm BoundedBorelFunction.ofSimpleFunc.toLinearMap

private theorem integralCLM_ofSimpleFunc (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.integralCLM (BoundedBorelFunction.ofSimpleFunc s) = E.simpleIntegral s :=
  LinearMap.extendOfNorm_eq BoundedBorelFunction.denseRange_ofSimpleFunc
    ⟨1, fun s => by simpa using E.norm_simpleIntegral_le s⟩ s

private theorem integral_diag_eq_inner_integralCLM (E : PosOpValMeasure X H)
    (f : BoundedBorelFunction X) (ξ : H) :
    ∫ x, f x ∂(E.diag ξ) = ⟪ξ, E.integralCLM f ξ⟫_ℂ := by
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f ?_ fun s => ?_
  · refine isClosed_eq ?_ (continuous_const.inner (E.integralCLM.continuous.clm_apply
      continuous_const))
    exact continuous_iff_continuousAt.mpr fun g =>
      continuousAt_of_dominated (bound := fun _ => ‖g‖ + 1)
        (Eventually.of_forall fun h => h.measurable.aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds g zero_lt_one) fun h hh =>
          Eventually.of_forall fun x => by
            have hlt : ‖h - g‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hh
            exact (BoundedBorelFunction.norm_coe_le_norm h x).trans
              (by linarith [norm_le_norm_sub_add h g]))
        (integrable_const _)
        (Eventually.of_forall fun x => (BoundedBorelFunction.continuous_eval x).continuousAt)
  · rw [integralCLM_ofSimpleFunc, ← E.integral_diag_eq_inner_simpleIntegral s ξ]
    simp only [BoundedBorelFunction.ofSimpleFunc_apply]

private theorem integralCLM_nonneg (E : PosOpValMeasure X H) {f : BoundedBorelFunction X}
    (hf : 0 ≤ f) : 0 ≤ E.integralCLM f := by
  rw [BoundedBorelFunction.nonneg_iff] at hf
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff_complex _).mpr fun ξ => ?_)
  have hint : 0 ≤ ∫ x, f x ∂(E.diag ξ) := integral_nonneg (f := fun x => f x) hf
  have hdiag : ⟪E.integralCLM f ξ, ξ⟫_ℂ = starRingEnd ℂ (∫ x, f x ∂(E.diag ξ)) := by
    rw [E.integral_diag_eq_inner_integralCLM f ξ, inner_conj_symm]
  rw [hdiag, Complex.eq_coe_norm_of_nonneg hint, Complex.conj_ofReal]
  exact ⟨by simp, by simp⟩

/-- The **integral** of a bounded Borel symbol against a POVM `E`, as a unital completely
positive map `BoundedBorelFunction X →CP (H →L[ℂ] H)`. -/
def integral (E : PosOpValMeasure X H) : BoundedBorelFunction X →CP (H →L[ℂ] H) :=
  (PositiveLinearMap.mk₀ E.integralCLM.toLinearMap
    fun _ hf => E.integralCLM_nonneg hf).toCompletelyPositiveMapOfCommDomain

/-- Evaluating `E.integral` agrees with the underlying continuous linear extension. -/
private theorem integral_eq_integralCLM (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    E.integral f = E.integralCLM f := by
  simp only [integral, PositiveLinearMap.coe_toCompletelyPositiveMapOfCommDomain]
  rfl

/-- Integration against a POVM is continuous for the supremum norm on symbols. -/
theorem continuous_integral (E : PosOpValMeasure X H) : Continuous E.integral :=
  map_continuous E.integral

/-- A continuous map agreeing with `E.integral` on simple symbols equals `E.integral`. -/
theorem eq_integral_of_continuous (E : PosOpValMeasure X H)
    {Φ : BoundedBorelFunction X → H →L[ℂ] H} (hΦ : Continuous Φ)
    (h : ∀ s, Φ (BoundedBorelFunction.ofSimpleFunc s) =
      E.integral (BoundedBorelFunction.ofSimpleFunc s)) :
    Φ = ⇑E.integral :=
  funext fun f => BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
    (isClosed_eq hΦ E.continuous_integral) h

/-- Diagonal matrix elements of `E.integral f` are Bochner integrals against `E.diag ξ`. -/
theorem integral_diag_eq_inner_integral (E : PosOpValMeasure X H)
    (f : BoundedBorelFunction X) (ξ : H) :
    ∫ x, f x ∂(E.diag ξ) = ⟪ξ, E.integral f ξ⟫_ℂ := by
  rw [E.integral_eq_integralCLM]
  exact E.integral_diag_eq_inner_integralCLM f ξ

/-- The integral of a simple symbol `s` is `∑ c ∈ s.range, c • E(s ⁻¹' {c})`. -/
theorem integral_ofSimpleFunc (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.integral (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  rw [integral_eq_integralCLM, integralCLM_ofSimpleFunc, simpleIntegral_apply]

/-- The integral of the indicator of a measurable set `B` is the effect `E(B)`. -/
@[simp]
theorem integral_indicator (E : PosOpValMeasure X H) {B : Set X} (hB : MeasurableSet B) :
    E.integral (BoundedBorelFunction.indicator B hB 1) = E.effect B hB := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  rw [← E.integral_diag_eq_inner_integral, E.inner_effect]
  simp_rw [BoundedBorelFunction.indicator_apply, FunLike.coe_one, Pi.one_def]
  rw [MeasureTheory.integral_indicator_const _ hB, measureReal_def, Complex.real_smul, mul_one]

/-- The integral of the symbol `g ∘ s`, for a simple function `s` with values in any type, is
the combination `∑ g c • E(s ⁻¹' {c})` of the effects of the fibres of `s`. -/
theorem integral_ofSimpleFunc_map {β : Type*} (E : PosOpValMeasure X H) (s : SimpleFunc X β)
    (g : β → ℂ) :
    E.integral (BoundedBorelFunction.ofSimpleFunc (s.map g)) =
      ∑ c ∈ s.range, g c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  rw [s.map_eq_sum_restrict_const g, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SimpleFunc.restrict_eq_piecewise _ (s.measurableSet_fiber c),
    BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero, map_smul, E.integral_indicator]

/-- Every integral against `E` lies in the operator-norm closure of the complex linear span of the
measurable-set effects of `E`. -/
theorem integral_mem_closure_span_effect (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    E.integral f ∈
      closure (Submodule.span ℂ {p | ∃ B hB, E.effect B hB = p} : Set (H →L[ℂ] H)) := by
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp => exact isClosed_closure.preimage E.continuous_integral
  | ih s =>
    refine subset_closure ?_
    rw [integral_ofSimpleFunc]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)

/-- For any POVM `E` and any family of vectors `v : ι → H`, the closed linear span of the bounded
Borel integrals `E.integral g (v i)` equals the closed linear span of the effects
`E.effect B hB (v i)`. -/
theorem topologicalClosure_span_integral_eq {ι : Type*} (E : PosOpValMeasure X H) (v : ι → H) :
    (Submodule.span ℂ {x : H |
      ∃ (g : BoundedBorelFunction X) (i : ι), x = E.integral g (v i)}).topologicalClosure =
    (Submodule.span ℂ {x : H |
      ∃ (B : Set X) (hB : MeasurableSet B) (i : ι),
        x = E.effect B hB (v i)}).topologicalClosure := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨g, i, rfl⟩
    exact Continuous.apply_mem_of_mem_topologicalClosure_span
      (f := ContinuousLinearMap.apply ℂ H (v i))
      (ContinuousLinearMap.apply ℂ H (v i)).continuous
      (Submodule.isClosed_topologicalClosure _)
      (by
        rintro _ ⟨B, hB, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨B, hB, i, rfl⟩))
      (E.integral_mem_closure_span_effect g)
  · refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨B, hB, i, rfl⟩
    exact ⟨BoundedBorelFunction.indicator B hB 1, i, by simp⟩

/-- If a bounded linear operator `U : H →L[ℂ] H'` intertwines the effects of two POVMs `E` and
`F`, then it intertwines their bounded Borel integrals. -/
theorem intertwines_integral_of_intertwines_effect
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (E : PosOpValMeasure X H) (F : PosOpValMeasure X H') (U : H →L[ℂ] H')
    (hUEF : ∀ (B : Set X) (hB : MeasurableSet B) (x : H),
      U (E.effect B hB x) = F.effect B hB (U x))
    (g : BoundedBorelFunction X) (x : H) :
    U (E.integral g x) = F.integral g (U x) := by
  induction g using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq
      (U.continuous.comp (E.continuous_integral.clm_apply continuous_const))
      (F.continuous_integral.clm_apply continuous_const)
  | ih s =>
    rw [E.integral_ofSimpleFunc, F.integral_ofSimpleFunc, sum_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [hUEF]

/-- Integrating the constant symbol `1` gives the identity operator. -/
@[simp]
theorem integral_one (E : PosOpValMeasure X H) : E.integral 1 = 1 := by
  rw [← BoundedBorelFunction.indicator_univ (1 : BoundedBorelFunction X),
    E.integral_indicator MeasurableSet.univ, E.effect_univ, ContinuousLinearMap.one_def]

/-- Integration against a POVM is a contraction for the supremum norm. -/
theorem norm_integral_le (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    ‖E.integral f‖ ≤ ‖f‖ :=
  (CompletelyPositiveMapClass.norm_map_one_le_one_iff E.integral).mp
    (by rw [E.integral_one, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le) f

/-- Integrating a constant scalar symbol gives that scalar multiple of the identity. -/
@[simp]
theorem integral_algebraMap (E : PosOpValMeasure X H) (c : ℂ) :
    E.integral (algebraMap ℂ (BoundedBorelFunction X) c) = c • (1 : H →L[ℂ] H) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, E.integral_one]

/-- Compressing a POVM by an isometry compresses its integration map. -/
theorem compress_integral {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (f : BoundedBorelFunction X) :
    (E.compress V).integral f = (E.integral f).compression V.toContinuousLinearMap := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  rw [← (E.compress V).integral_diag_eq_inner_integral, compress_diag,
    ContinuousLinearMap.inner_compression_apply, ← E.integral_diag_eq_inner_integral,
    V.coe_toContinuousLinearMap]

/-- **Change of variables** for POVM integration. -/
theorem integral_map {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (κ : X → Y) (hκ : Measurable κ) (f : BoundedBorelFunction Y) :
    (E.map κ hκ).integral f = E.integral (BoundedBorelFunction.compStarAlgHom' κ hκ f) := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  rw [← (E.map κ hκ).integral_diag_eq_inner_integral, map_diag,
    ← E.integral_diag_eq_inner_integral]
  simpa only [BoundedBorelFunction.compStarAlgHom'_apply] using
    MeasureTheory.integral_map hκ.aemeasurable f.measurable.aestronglyMeasurable

end PosOpValMeasure

end TauCeti
