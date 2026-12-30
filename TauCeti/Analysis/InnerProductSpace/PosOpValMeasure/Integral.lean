/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.FinMeasAdditive
import TauCeti.Analysis.CStarAlgebra.CauchySchwarz
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Integration of bounded Borel symbols against a POVM

For a positive operator-valued measure `E` on `X` acting on a complex Hilbert space `H`, this file
constructs the operator integral `E.integral : BoundedBorelFunction X →CP (H →L[ℂ] H)` as a
unital completely positive map.

On a simple symbol `s`, the integral is the finite sum `∑ c ∈ s.range, c • E(s ⁻¹' {c})`.
This module implements the shared extension construction for both POVMs and PVMs (which
specialize it in `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Integral.lean` by adding
multiplicativity): we build the simple-function integral via `SimpleFunc.setToSimpleFunc` and
extend it by continuity via `LinearMap.extendOfNorm`. Writing
`A i = CFC.sqrt (A i) * CFC.sqrt (A i)` for positive operators summing to `1`, the C⋆-algebra
Cauchy–Schwarz inequality (`Finset.norm_sum_mul_sq_le`) gives the contraction bound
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
  have hmeas := (s.sum_range_measure_preimage_singleton (E.diag ξ)).symm
  have hsum_eq : ∑ c ∈ s.range, (((E.diag ξ) (s ⁻¹' {c})).toReal : ℂ) =
      (((E.diag ξ) Set.univ).toReal : ℂ) := by
    rw [hmeas, ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
    push_cast
    rfl
  rw [sum_apply, inner_sum]
  simp_rw [E.inner_effect]
  rw [hsum_eq, ← E.inner_effect Set.univ MeasurableSet.univ ξ, E.effect_univ,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Diagonal matrix elements of the integral of a simple symbol are integrals against `E.diag ξ`. -/
private theorem integral_diag_eq_inner_simpleIntegral (E : PosOpValMeasure X H)
    (s : SimpleFunc X ℂ) (ξ : H) : ∫ x, s x ∂(E.diag ξ) = ⟪ξ, E.simpleIntegral s ξ⟫_ℂ := by
  rw [← s.integral_eq_integral (SimpleFunc.integrable_of_isFiniteMeasure s),
    SimpleFunc.integral_eq, simpleIntegral_apply]
  simp [inner_sum, inner_smul_right, E.inner_effect, measureReal_def, mul_comm]

/-- If positive operators `A i` over `s` sum to `1` and `‖c i‖ ≤ M` on `s` (with `0 ≤ M`), then
`‖∑ i ∈ s, c i • A i‖ ≤ M`, via the C⋆-algebra Cauchy–Schwarz inequality on `CFC.sqrt (A i)`. -/
private theorem norm_sum_smul_le_of_nonneg_of_sum_eq_one {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → H →L[ℂ] H) (hA : ∀ i ∈ s, 0 ≤ A i) (hsum : ∑ i ∈ s, A i = 1)
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i ∈ s, ‖c i‖ ≤ M) :
    ‖∑ i ∈ s, c i • A i‖ ≤ M := by
  let r : ι → H →L[ℂ] H := fun i => CFC.sqrt (A i)
  have hr_sq {i : ι} (hi : i ∈ s) : r i * r i = A i := CFC.sqrt_mul_sqrt_self (A i) (hA i hi)
  have hr_star (i : ι) : star (r i) = r i :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (A i))).star_eq
  have hAB : ∑ i ∈ s, (c i • r i) * r i = ∑ i ∈ s, c i • A i :=
    Finset.sum_congr rfl fun i hi => by rw [smul_mul_assoc, hr_sq hi]
  have hBB : ∑ i ∈ s, star (r i) * r i = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun i hi => by rw [hr_star, hr_sq hi]
  have hAA_le : ∑ i ∈ s, (c i • r i) * star (c i • r i) ≤ (M ^ 2 : ℝ) • (1 : H →L[ℂ] H) := by
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [star_smul, hr_star, smul_mul_smul_comm, hr_sq hi]
    have hcoeff : c i * star (c i) = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcoeff, Complex.coe_smul]
    exact smul_le_smul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2) (hA i hi)
  have hAA_nonneg : 0 ≤ ∑ i ∈ s, (c i • r i) * star (c i • r i) :=
    Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _
  have hnorm_AA : ‖∑ i ∈ s, (c i • r i) * star (c i • r i)‖ ≤ M ^ 2 := by
    refine (ContinuousLinearMap.norm_le_norm_of_nonneg_of_le hAA_nonneg hAA_le).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg M)]
    exact mul_le_of_le_one_right (sq_nonneg M) ContinuousLinearMap.norm_id_le
  have hcs := Finset.norm_sum_mul_sq_le s (fun i => c i • r i) r
  rw [hAB, hBB] at hcs
  have hsq : ‖∑ i ∈ s, c i • A i‖ ^ 2 ≤ M ^ 2 :=
    hcs.trans ((mul_le_mul hnorm_AA ContinuousLinearMap.norm_id_le (norm_nonneg _)
      (sq_nonneg M)).trans_eq (mul_one _))
  exact (sq_le_sq₀ (norm_nonneg _) hM).mp hsq

/-- The integral of a simple symbol is bounded in operator norm by its supremum norm, via the
C⋆-algebra Cauchy–Schwarz inequality applied to the square roots of the fibre effects. -/
private theorem norm_simpleIntegral_le (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    ‖E.simpleIntegral s‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
  rw [simpleIntegral_apply]
  refine norm_sum_smul_le_of_nonneg_of_sum_eq_one s.range id
    (fun c => E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c))
    (fun _ _ => E.effect_nonneg _ _) (E.sum_effect_preimage_singleton s)
    (norm_nonneg _) fun c hc => ?_
  obtain ⟨x, hx⟩ := s.mem_range.mp hc
  simpa [hx] using BoundedBorelFunction.norm_coe_le_norm (BoundedBorelFunction.ofSimpleFunc s) x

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
  have hdiag : ⟪E.integralCLM f ξ, ξ⟫_ℂ = starRingEnd ℂ (∫ x, f x ∂(E.diag ξ)) := by
    rw [E.integral_diag_eq_inner_integralCLM f ξ, inner_conj_symm]
  have hint_eq : ∫ x, f x ∂(E.diag ξ) = ((∫ x, (f x).re ∂(E.diag ξ) : ℝ) : ℂ) := by
    have hfun : (fun x => f x) = fun x => ((f x).re : ℂ) :=
      funext fun x => Complex.ext rfl (Complex.nonneg_iff.mp (hf x)).2.symm
    rw [hfun, integral_complex_ofReal]
  rw [hdiag, hint_eq, Complex.conj_ofReal]
  exact ⟨by simp, integral_nonneg fun x => (Complex.nonneg_iff.mp (hf x)).1⟩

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
  have h : BoundedBorelFunction.ofSimpleFunc (s.map g) = ∑ c ∈ s.range,
      g c • BoundedBorelFunction.indicator (s ⁻¹' {c}) (s.measurableSet_fiber c) 1 := by
    ext x
    rw [sum_apply, Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
  simp [h, map_sum]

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
