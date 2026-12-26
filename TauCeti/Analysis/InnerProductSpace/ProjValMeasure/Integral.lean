/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.FinMeasAdditive
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integration of bounded Borel symbols against a projection-valued measure

For a projection-valued measure `P` on `X` acting on a complex Hilbert space `H`, this file
constructs the operator integral `P.integral f = ∫ f dP` of a bounded Borel symbol
`f : BoundedBorelFunction X` as a unital star algebra homomorphism
`BoundedBorelFunction X →⋆ₐ[ℂ] (H →L[ℂ] H)`.

On a simple symbol taking the value `c` on the measurable fibre `s ⁻¹' {c}`, the integral is
the finite sum `∑ c • P(s ⁻¹' {c})`. Because the fibres are disjoint, the projections
`P(s ⁻¹' {c})` are mutually orthogonal, and the diagonal matrix element of this sum against `ξ`
is the integral of `s` against the diagonal measure `P.diag ξ`. This gives the contraction
bound `‖∫ s dP‖ ≤ ‖s‖` for the supremum norm. Simple symbols are dense among bounded Borel
symbols, so the integral extends uniquely by continuity; in particular it does not depend on
the choice of partition or of uniformly approximating simple symbols. The algebraic laws pass
to the limit.

The vector measure `B ↦ P(B) ξ` need not have finite variation, so this integral is not an
instance of integration against a vector measure; the construction instead uses Mathlib's
extension of additive set functions to simple functions, `SimpleFunc.setToSimpleFunc`, and the
continuous extension `LinearMap.extendOfNorm`.

## Main declarations

* `ProjValMeasure.integral`: the integral against `P`, a unital star algebra homomorphism.
* `ProjValMeasure.integral_ofSimpleFunc`: the integral of a simple symbol is the finite sum of
  its values times the projections of its fibres.
* `ProjValMeasure.integral_ofSimpleFunc_map`: the integral of `g ∘ s` for a simple function `s`
  is the combination `∑ g c • P(s ⁻¹' {c})` of the projections of its fibres.
* `ProjValMeasure.sum_proj_preimage_singleton`: the projections of the fibres of a simple function
  sum to the identity.
* `ProjValMeasure.eq_integral_of_continuous`: a continuous map agreeing with the integral on
  simple symbols is the integral.
* `ProjValMeasure.integral_indicator`, `ProjValMeasure.proj_mul_integral`, and
  `ProjValMeasure.integral_mul_proj`: the integral of a measurable indicator is the projection, and
  composing a projection with an integral restricts the symbol to that set.
* `ProjValMeasure.integral_mul_proj_of_eqOn`: if the symbol is constant on a measurable set,
  its integral acts by that scalar on the range of the corresponding projection.
* `ProjValMeasure.forall_commute_integral_iff`: an operator commutes with every integral iff it
  commutes with every projection.
* `ProjValMeasure.integral_mem_closure_span_proj`: every integral lies in the norm closure of the
  complex linear span of the measurable-set projections.
* `ProjValMeasure.integral_diag_eq_inner_integral` and `ProjValMeasure.inner_integral_star_left`:
  diagonal matrix elements of the integral and moving `P.integral (star g)` across the inner
  product.
* `ProjValMeasure.norm_integral_le`: a pointwise bound on the symbol bounds the operator norm.
* `ProjValMeasure.norm_integral_diag_sub_le` and `ProjValMeasure.abs_integral_diag_sub_le`:
  Lipschitz bounds for integrals against `P.diag` as a function of the vector.
* `ProjValMeasure.norm_sq_integral_apply`, `ProjValMeasure.enorm_sq_integral_apply`, and
  `ProjValMeasure.enorm_integral_apply_eq_eLpNorm`: the vector norm identities
  `‖(∫ f dP) ξ‖ ^ 2 = ∫ ‖f x‖ ^ 2 d(P.diag ξ)(x)`,
  `‖(∫ f dP) ξ‖ₑ ^ 2 = ∫⁻ ‖f x‖ₑ ^ 2 d(P.diag ξ)(x)`, and
  `‖(∫ f dP) ξ‖ₑ = eLpNorm f 2 (P.diag ξ)`.
* `ProjValMeasure.diag_integral`: the diagonal measure of `(∫ f dP) ξ` is `P.diag ξ` with density
  `x ↦ ‖f x‖ₑ ^ 2`.
* `ProjValMeasure.integral_apply_eq_zero_iff`: `(∫ f dP) ξ = 0` iff `f = 0` almost everywhere
  for `P.diag ξ`.
* `ProjValMeasure.isSelfAdjoint_integral_ofRealFunction`: real-valued bounded Borel symbols
  integrate to self-adjoint operators.
* `ProjValMeasure.integral_exp`: exponential compatibility
  `P.integral (NormedSpace.exp f) = NormedSpace.exp (P.integral f)`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 12.21.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265, 2012,
  Section 4.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Simple symbols -/

open scoped Classical in
/-- The projection field of `P`, extended by zero to non-measurable sets. -/
private def projOrZero (P : ProjValMeasure X H) (B : Set X) : H →L[ℂ] H :=
  if hB : MeasurableSet B then P.proj B hB else 0

private theorem projOrZero_of_measurableSet (P : ProjValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) : P.projOrZero B = P.proj B hB := by
  simp [projOrZero, hB]

/-- The real-linear set function `B ↦ (c ↦ c • P(B))` that `setToSimpleFunc` extends to simple
symbols. -/
private def smulProj (P : ProjValMeasure X H) (B : Set X) : ℂ →L[ℝ] H →L[ℂ] H :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight (P.projOrZero B)

private theorem smulProj_apply (P : ProjValMeasure X H) (B : Set X) (c : ℂ) :
    P.smulProj B c = c • P.projOrZero B :=
  rfl

private theorem smulProj_empty (P : ProjValMeasure X H) : P.smulProj ∅ = 0 := by
  ext c : 1
  simp [smulProj_apply, projOrZero_of_measurableSet P MeasurableSet.empty]

/-- Finite additivity of `smulProj`. The zero measure is used so that every simple symbol is
integrable and every measurable set qualifies. -/
private theorem finMeasAdditive_smulProj (P : ProjValMeasure X H) :
    FinMeasAdditive (0 : Measure X) P.smulProj := by
  intro s t hs ht _ _ hst
  ext c : 1
  simp [smulProj_apply, projOrZero_of_measurableSet P (hs.union ht),
    projOrZero_of_measurableSet P hs, projOrZero_of_measurableSet P ht, P.proj_union hs ht hst]

private theorem setToSimpleFunc_smulProj_add (P : ProjValMeasure X H) (s t : SimpleFunc X ℂ) :
    (s + t).setToSimpleFunc P.smulProj =
      s.setToSimpleFunc P.smulProj + t.setToSimpleFunc P.smulProj :=
  SimpleFunc.setToSimpleFunc_add _ P.finMeasAdditive_smulProj integrable_zero_measure
    integrable_zero_measure

private theorem setToSimpleFunc_smulProj_piecewise (P : ProjValMeasure X H) (c : ℂ) {B : Set X}
    (hB : MeasurableSet B) :
    (SimpleFunc.piecewise B hB (SimpleFunc.const X c) 0).setToSimpleFunc P.smulProj =
      c • P.proj B hB := by
  rw [← SimpleFunc.const_zero, SimpleFunc.setToSimpleFunc_indicator _ P.smulProj_empty hB,
    smulProj_apply, projOrZero_of_measurableSet P hB]

/-- The integral of simple symbols against `P`, as a unital star algebra homomorphism. -/
private def simpleIntegral (P : ProjValMeasure X H) : (SimpleFunc X ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun s := s.setToSimpleFunc P.smulProj
  map_zero' := SimpleFunc.setToSimpleFunc_zero_apply _
  map_add' := P.setToSimpleFunc_smulProj_add
  map_one' := by
    simp [← SimpleFunc.const_one,
      SimpleFunc.setToSimpleFunc_const _ P.smulProj_empty, smulProj_apply,
      projOrZero_of_measurableSet P MeasurableSet.univ, ContinuousLinearMap.one_def]
  map_mul' s t := by
    induction s using SimpleFunc.induction with
    | const c hA =>
      induction t using SimpleFunc.induction with
      | const d hB =>
        simp only [SimpleFunc.const_zero, SimpleFunc.piecewise_zero_mul_piecewise_zero,
          SimpleFunc.const_mul_const, setToSimpleFunc_smulProj_piecewise, smul_mul_smul_comm,
          P.proj_inter]
      | add _ ht₁ ht₂ =>
        rw [mul_add, setToSimpleFunc_smulProj_add,
          setToSimpleFunc_smulProj_add, mul_add, ht₁, ht₂]
    | add _ hs₁ hs₂ =>
      rw [add_mul, setToSimpleFunc_smulProj_add,
        setToSimpleFunc_smulProj_add, add_mul, hs₁, hs₂]
  commutes' c := by
    have hc : algebraMap ℂ (SimpleFunc X ℂ) c = SimpleFunc.const X c := by
      ext; simp [Algebra.algebraMap_eq_smul_one]
    simp [hc, SimpleFunc.setToSimpleFunc_const _ P.smulProj_empty, smulProj_apply,
      projOrZero_of_measurableSet P MeasurableSet.univ, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.one_def]
  map_star' s := by
    induction s using SimpleFunc.induction with
    | const c hA =>
      simp only [SimpleFunc.const_zero, SimpleFunc.star_piecewise, SimpleFunc.star_const,
        star_zero, setToSimpleFunc_smulProj_piecewise, star_smul,
        (P.isSelfAdjoint_proj _ hA).star_eq]
    | add _ hs₁ hs₂ =>
      rw [star_add, setToSimpleFunc_smulProj_add,
        setToSimpleFunc_smulProj_add, star_add, hs₁, hs₂]

private theorem simpleIntegral_eq_setToSimpleFunc (P : ProjValMeasure X H)
    (s : SimpleFunc X ℂ) : P.simpleIntegral s = s.setToSimpleFunc P.smulProj :=
  rfl

private theorem simpleIntegral_apply (P : ProjValMeasure X H) (s : SimpleFunc X ℂ) :
    P.simpleIntegral s =
      ∑ c ∈ s.range, c • P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  rw [simpleIntegral_eq_setToSimpleFunc, SimpleFunc.setToSimpleFunc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smulProj_apply, projOrZero_of_measurableSet]

/-- Diagonal matrix elements of the integral of a simple symbol are integrals against the
diagonal measures. -/
private theorem integral_diag_eq_inner_simpleIntegral (P : ProjValMeasure X H)
    (s : SimpleFunc X ℂ) (ξ : H) : ∫ x, s x ∂(P.diag ξ) = ⟪ξ, P.simpleIntegral s ξ⟫_ℂ := by
  rw [← s.integral_eq_integral (SimpleFunc.integrable_of_isFiniteMeasure s),
    SimpleFunc.integral_eq, simpleIntegral_apply]
  simp [inner_sum, inner_smul_right, P.inner_proj, measureReal_def, mul_comm]

/-- The integral of a simple symbol is bounded in operator norm by its supremum norm. -/
private theorem norm_simpleIntegral_le (P : ProjValMeasure X H) (s : SimpleFunc X ℂ) :
    ‖P.simpleIntegral s‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
  -- `‖(∫ s dP) ξ‖ ^ 2 = ⟪ξ, (∫ |s| ^ 2 dP) ξ⟫ = ∫ |s| ^ 2 d(P.diag ξ) ≤ ‖s‖ ^ 2 ‖ξ‖ ^ 2`.
  have hbound (x : X) :
      ‖(star s * s) x‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ ^ 2 := by
    have hx := BoundedBorelFunction.norm_coe_le_norm (BoundedBorelFunction.ofSimpleFunc s) x
    rw [BoundedBorelFunction.ofSimpleFunc_apply] at hx
    simpa [sq] using mul_le_mul hx hx (norm_nonneg _) (norm_nonneg _)
  have hsq :
      ‖P.simpleIntegral s ξ‖ ^ 2 ≤ (‖BoundedBorelFunction.ofSimpleFunc s‖ * ‖ξ‖) ^ 2 := by
    have hinner : (‖P.simpleIntegral s ξ‖ ^ 2 : ℂ) = ∫ x, (star s * s) x ∂(P.diag ξ) := by
      rw [integral_diag_eq_inner_simpleIntegral, inner_star_mul_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have := norm_integral_le_of_norm_le_const (μ := P.diag ξ) (Eventually.of_forall hbound)
    rw [← hinner, P.diag_real_univ] at this
    simpa [mul_pow] using this
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-! ## The integral of a bounded Borel symbol -/

/-- The integral against `P` as a continuous linear map: the continuous extension of the simple
integral from the dense subspace of simple symbols. -/
private def integralCLM (P : ProjValMeasure X H) :
    BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H) :=
  P.simpleIntegral.toLinearMap.extendOfNorm BoundedBorelFunction.ofSimpleFunc.toLinearMap

private theorem integralCLM_ofSimpleFunc (P : ProjValMeasure X H) (s : SimpleFunc X ℂ) :
    P.integralCLM (BoundedBorelFunction.ofSimpleFunc s) = P.simpleIntegral s :=
  LinearMap.extendOfNorm_eq BoundedBorelFunction.denseRange_ofSimpleFunc
    ⟨1, fun s => by simpa using P.norm_simpleIntegral_le s⟩ s

/-- The **integral** of a bounded Borel symbol against a projection-valued measure `P`,
`P.integral f = ∫ f dP`, as a unital star algebra homomorphism. It is characterised by
`integral_ofSimpleFunc` on simple symbols and its continuity (`continuous_integral`); see
`eq_integral_of_continuous`. -/
def integral (P : ProjValMeasure X H) : BoundedBorelFunction X →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := P.integralCLM
  map_zero' := map_zero P.integralCLM
  map_add' := map_add P.integralCLM
  map_one' := by
    rw [← map_one BoundedBorelFunction.ofSimpleFunc, integralCLM_ofSimpleFunc, map_one]
  map_mul' f g := by
    induction f, g using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on₂ with
    | hp =>
      exact isClosed_eq (P.integralCLM.continuous.comp (continuous_fst.mul continuous_snd))
        ((P.integralCLM.continuous.comp continuous_fst).mul
          (P.integralCLM.continuous.comp continuous_snd))
    | h s t => simp only [← map_mul, integralCLM_ofSimpleFunc]
  commutes' c := by
    rw [← AlgHomClass.commutes BoundedBorelFunction.ofSimpleFunc c, integralCLM_ofSimpleFunc,
      AlgHomClass.commutes]
  map_star' f := by
    induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
    | hp =>
      exact isClosed_eq (P.integralCLM.continuous.comp continuous_star)
        (continuous_star.comp P.integralCLM.continuous)
    | ih s => simp only [← map_star, integralCLM_ofSimpleFunc]

private theorem integral_ofSimpleFunc_eq_simpleIntegral (P : ProjValMeasure X H)
    (s : SimpleFunc X ℂ) :
    P.integral (BoundedBorelFunction.ofSimpleFunc s) = P.simpleIntegral s :=
  P.integralCLM_ofSimpleFunc s

/-- The integral against `P` is continuous for the supremum norm on symbols, so uniform limits of
symbols have the limiting integral. -/
theorem continuous_integral (P : ProjValMeasure X H) : Continuous P.integral :=
  P.integralCLM.continuous

/-- A continuous map on bounded Borel symbols that agrees with `P.integral` on simple symbols is
`P.integral`, since simple symbols are dense. -/
theorem eq_integral_of_continuous (P : ProjValMeasure X H)
    {Φ : BoundedBorelFunction X → H →L[ℂ] H} (hΦ : Continuous Φ)
    (h : ∀ s, Φ (BoundedBorelFunction.ofSimpleFunc s) =
      P.integral (BoundedBorelFunction.ofSimpleFunc s)) :
    Φ = ⇑P.integral :=
  funext fun f => BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
    (isClosed_eq hΦ P.continuous_integral) h

/-- The integral of a simple symbol `s` is `∑ c • P(s ⁻¹' {c})`, the sum running over the values
of `s`. -/
theorem integral_ofSimpleFunc (P : ProjValMeasure X H) (s : SimpleFunc X ℂ) :
    P.integral (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, c • P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) :=
  (P.integral_ofSimpleFunc_eq_simpleIntegral s).trans (P.simpleIntegral_apply s)

/-- Integrating a constant scalar symbol gives the corresponding scalar multiple of the identity. -/
@[simp]
theorem integral_algebraMap (P : ProjValMeasure X H) (c : ℂ) :
    P.integral (algebraMap ℂ (BoundedBorelFunction X) c) = c • (1 : H →L[ℂ] H) := by
  rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]

/-- The integral of the indicator of a measurable set `B` is the projection `P(B)`. -/
@[simp]
theorem integral_indicator (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B) :
    P.integral (BoundedBorelFunction.indicator B hB 1) = P.proj B hB := by
  rw [← one_smul ℂ (BoundedBorelFunction.indicator B hB 1),
    ← BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
    integral_ofSimpleFunc_eq_simpleIntegral]
  exact (P.setToSimpleFunc_smulProj_piecewise 1 hB).trans (one_smul ℂ _)

/-- The integral of the symbol `g ∘ s`, for a simple function `s` with values in any type, is the
combination `∑ g c • P(s ⁻¹' {c})` of the projections of the fibres of `s`. -/
theorem integral_ofSimpleFunc_map {β : Type*} (P : ProjValMeasure X H) (s : SimpleFunc X β)
    (g : β → ℂ) :
    P.integral (BoundedBorelFunction.ofSimpleFunc (s.map g)) =
      ∑ c ∈ s.range, g c • P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  -- The symbol `g ∘ s` is the combination of the indicators of the fibres of `s`.
  have h : BoundedBorelFunction.ofSimpleFunc (s.map g) = ∑ c ∈ s.range,
      g c • BoundedBorelFunction.indicator (s ⁻¹' {c}) (s.measurableSet_fiber c) 1 := by
    ext x
    rw [sum_apply, Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
  simp [h, map_sum]

/-- The projections `P(s ⁻¹' {c})` of the fibres of a simple function `s` sum to the identity:
the fibres partition `X`. -/
theorem sum_proj_preimage_singleton {β : Type*} (P : ProjValMeasure X H) (s : SimpleFunc X β) :
    ∑ c ∈ s.range, P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) = 1 := by
  have h : BoundedBorelFunction.ofSimpleFunc (s.map fun _ ↦ (1 : ℂ)) = 1 := by
    ext x
    simp
  simpa [h] using (P.integral_ofSimpleFunc_map s fun _ ↦ 1).symm

/-- Multiplying an operator integral on the left by `P(B)` restricts the symbol to `B`. -/
theorem proj_mul_integral (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (f : BoundedBorelFunction X) :
    P.proj B hB * P.integral f = P.integral (BoundedBorelFunction.indicator B hB f) := by
  rw [← P.integral_indicator hB, ← map_mul, BoundedBorelFunction.indicator_one_mul]

/-- Multiplying an operator integral on the right by `P(B)` restricts the symbol to `B`. -/
theorem integral_mul_proj (P : ProjValMeasure X H) (f : BoundedBorelFunction X) {B : Set X}
    (hB : MeasurableSet B) :
    P.integral f * P.proj B hB = P.integral (BoundedBorelFunction.indicator B hB f) := by
  rw [← P.integral_indicator hB, ← map_mul, BoundedBorelFunction.mul_indicator_one]

/-- If `f` equals `c` on `B`, its integral acts by `c` on the range of `P(B)`. -/
theorem integral_mul_proj_of_eqOn (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    {B : Set X} (hB : MeasurableSet B) {c : ℂ} (hf : Set.EqOn f (fun _ => c) B) :
    P.integral f * P.proj B hB = c • P.proj B hB := by
  rw [P.integral_mul_proj, ← P.integral_indicator, ← map_smul]
  congr 1
  ext x
  simp only [smul_apply, BoundedBorelFunction.indicator_apply, FunLike.coe_one,
    Set.indicator_congr hf, Set.smul_indicator_one_apply]

/-- Applying `P(B)` to `(∫ f dP) ξ` gives `(∫ 1_B f dP) ξ`. -/
theorem proj_integral_apply (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (f : BoundedBorelFunction X) (ξ : H) :
    P.proj B hB (P.integral f ξ) = P.integral (BoundedBorelFunction.indicator B hB f) ξ := by
  rw [← mul_apply_eq_comp, P.proj_mul_integral]

/-- Applying `∫ f dP` to `P(B) ξ` gives `(∫ 1_B f dP) ξ`. -/
theorem integral_proj_apply (P : ProjValMeasure X H) (f : BoundedBorelFunction X) {B : Set X}
    (hB : MeasurableSet B) (ξ : H) :
    P.integral f (P.proj B hB ξ) = P.integral (BoundedBorelFunction.indicator B hB f) ξ := by
  rw [← mul_apply_eq_comp, P.integral_mul_proj]

/-- An operator commutes with the integral of every bounded Borel symbol iff it commutes with the
projection of every measurable set: integrals of simple symbols are linear combinations of
projections, and simple symbols are dense. -/
theorem forall_commute_integral_iff (P : ProjValMeasure X H) (A : H →L[ℂ] H) :
    (∀ f, Commute A (P.integral f)) ↔ ∀ B hB, Commute A (P.proj B hB) := by
  refine ⟨fun h B hB => P.integral_indicator hB ▸ h _, fun h f => ?_⟩
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.mul P.continuous_integral)
      (P.continuous_integral.mul continuous_const)
  | ih s =>
    rw [integral_ofSimpleFunc]
    exact Commute.sum_right _ _ _ fun c _ => (h _ _).smul_right c

/-- Every integral against `P` lies in the operator-norm closure of the complex linear span of the
measurable-set projections of `P`. -/
theorem integral_mem_closure_span_proj (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.integral f ∈
      closure (Submodule.span ℂ {p | ∃ B hB, P.proj B hB = p} : Set (H →L[ℂ] H)) := by
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp => exact isClosed_closure.preimage P.continuous_integral
  | ih s =>
    refine subset_closure ?_
    rw [integral_ofSimpleFunc]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)

/-- Diagonal matrix elements of the integral are integrals against the diagonal measures:
`∫ f d(P.diag ξ) = ⟪ξ, (∫ f dP) ξ⟫`. -/
theorem integral_diag_eq_inner_integral (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (ξ : H) : ∫ x, f x ∂(P.diag ξ) = ⟪ξ, P.integral f ξ⟫_ℂ := by
  obtain ⟨s, hs_le, hs⟩ := BoundedBorelFunction.exists_seq_tendsto_ofSimpleFunc f
  have hcont : Continuous fun g => ⟪ξ, P.integral g ξ⟫_ℂ :=
    continuous_const.inner ((ContinuousLinearMap.apply ℂ H ξ).continuous.comp
      P.continuous_integral)
  refine tendsto_nhds_unique (f := fun n => ∫ x, s n x ∂(P.diag ξ)) (l := atTop) ?_
    (((hcont.tendsto f).comp hs).congr fun n => ?_)
  · -- Dominated convergence, with the constant bound `‖f‖` and pointwise convergence.
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (s n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hs_le n)) (Eventually.of_forall fun x => ?_)
    rw [BoundedBorelFunction.tendsto_iff_tendstoUniformly] at hs
    simpa using hs.tendsto_at x
  · rw [Function.comp_apply, integral_ofSimpleFunc_eq_simpleIntegral,
      integral_diag_eq_inner_simpleIntegral]

/-- Moving `P.integral` with conjugated symbol across the inner product. -/
theorem inner_integral_star_left (P : ProjValMeasure X H) (g : BoundedBorelFunction X)
    (y x : H) :
    ⟪P.integral (star g) y, x⟫_ℂ = ⟪y, P.integral g x⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- A pointwise bound `‖f x‖ ≤ M` on a symbol bounds the operator norm of its integral. This
includes an empty space, where every symbol and every operator integral has norm zero. -/
theorem norm_integral_le (P : ProjValMeasure X H) {f : BoundedBorelFunction X} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) : ‖P.integral f‖ ≤ M :=
  (NonUnitalStarAlgHom.norm_apply_le P.integral f).trans
    ((BoundedBorelFunction.norm_le hM).2 hf)

/-- Perturbation bound for integrals against diagonal measures:
`‖∫ f d(P.diag η) - ∫ f d(P.diag ξ)‖ ≤ ‖f‖ * (‖η‖ + ‖ξ‖) * ‖η - ξ‖`. -/
theorem norm_integral_diag_sub_le (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (ξ η : H) :
    ‖(∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ)‖ ≤ ‖f‖ * (‖η‖ + ‖ξ‖) * ‖η - ξ‖ := by
  have hnorm : ‖P.integral f‖ ≤ ‖f‖ := NonUnitalStarAlgHom.norm_apply_le P.integral f
  have heq : (∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ) =
      ⟪η - ξ, P.integral f η⟫_ℂ + ⟪ξ, P.integral f (η - ξ)⟫_ℂ := by
    rw [P.integral_diag_eq_inner_integral, P.integral_diag_eq_inner_integral,
      inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [heq]
  calc ‖⟪η - ξ, P.integral f η⟫_ℂ + ⟪ξ, P.integral f (η - ξ)⟫_ℂ‖
    _ ≤ ‖⟪η - ξ, P.integral f η⟫_ℂ‖ + ‖⟪ξ, P.integral f (η - ξ)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖η - ξ‖ * ‖P.integral f η‖ + ‖ξ‖ * ‖P.integral f (η - ξ)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖η - ξ‖ * (‖f‖ * ‖η‖) + ‖ξ‖ * (‖f‖ * ‖η - ξ‖) := by
        gcongr
        · exact ((P.integral f).le_opNorm η).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
        · exact ((P.integral f).le_opNorm (η - ξ)).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    _ = ‖f‖ * (‖η‖ + ‖ξ‖) * ‖η - ξ‖ := by ring

/-- Perturbation bound for integrals of bounded measurable real-valued functions against diagonal
measures: `|∫ f d(P.diag η) - ∫ f d(P.diag ξ)| ≤ C * (‖η‖ + ‖ξ‖) * ‖η - ξ‖`. -/
theorem abs_integral_diag_sub_le (P : ProjValMeasure X H) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ x, |f x| ≤ C) (ξ η : H) :
    |(∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ)| ≤ C * (‖η‖ + ‖ξ‖) * ‖η - ξ‖ := by
  let fB : BoundedBorelFunction X :=
    BoundedBorelFunction.ofFunction (fun x ↦ (f x : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)
      ⟨C, hC, fun x ↦ by simpa [Complex.norm_real] using hfC x⟩
  have hfB_norm : ‖fB‖ ≤ C :=
    (BoundedBorelFunction.norm_le hC).mpr fun x ↦ by simpa [fB, Complex.norm_real] using hfC x
  have heq : ‖(((∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ) : ℝ) : ℂ)‖ =
      ‖(∫ x, fB x ∂(P.diag η)) - ∫ x, fB x ∂(P.diag ξ)‖ := by
    push_cast
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [fB, BoundedBorelFunction.ofFunction_apply]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  refine (P.norm_integral_diag_sub_le fB ξ η).trans ?_
  gcongr

/-- **Vector norm identity** for the integral against a projection-valued measure:
`‖(∫ f dP) ξ‖ ^ 2 = ∫ ‖f x‖ ^ 2 d(P.diag ξ)(x)`. -/
theorem norm_sq_integral_apply (P : ProjValMeasure X H) (f : BoundedBorelFunction X) (ξ : H) :
    ‖P.integral f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(P.diag ξ) := by
  rw [norm_sq_apply_eq_re_inner_star_mul P.integral ξ f,
    ← P.integral_diag_eq_inner_integral]
  simp only [_root_.mul_apply, BoundedBorelFunction.star_apply, RCLike.star_def,
    integral_conj_mul_self, RCLike.ofReal_re]

/-- The integral of `f` vanishes on `ξ` exactly when `f` vanishes almost everywhere for the
diagonal measure `P.diag ξ`. -/
theorem integral_apply_eq_zero_iff (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (ξ : H) : P.integral f ξ = 0 ↔ ⇑f =ᵐ[P.diag ξ] 0 := by
  rw [← norm_eq_zero, ← pow_eq_zero_iff (n := 2) two_ne_zero, norm_sq_integral_apply,
    integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (f.integrable_norm_pow (P.diag ξ) 2)]
  simp [EventuallyEq]

/-- The diagonal measure of `(∫ g dP) ξ` is `P.diag ξ` weighted by `x ↦ ‖g x‖ₑ ^ 2`. -/
@[simp]
theorem diag_integral (P : ProjValMeasure X H) (g : BoundedBorelFunction X) (ξ : H) :
    P.diag (P.integral g ξ) = (P.diag ξ).withDensity fun x => ‖g x‖ₑ ^ 2 := by
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (P.diag ξ) := g.integrable_norm_pow (P.diag ξ) 2
  ext B hB
  have hind : (fun x => ‖BoundedBorelFunction.indicator B hB g x‖ ^ 2) =
      B.indicator fun x => ‖g x‖ ^ 2 := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  calc
    P.diag (P.integral g ξ) B = ENNReal.ofReal ((P.diag (P.integral g ξ) B).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (∫ x in B, ‖g x‖ ^ 2 ∂(P.diag ξ)) := by
      rw [← P.norm_sq_proj_apply B hB, P.proj_integral_apply hB g ξ, P.norm_sq_integral_apply,
        hind, MeasureTheory.integral_indicator hB]
    _ = ∫⁻ x in B, ‖g x‖ₑ ^ 2 ∂(P.diag ξ) := by
      simpa only [ENNReal.rpow_two] using
        MeasureTheory.ofReal_setIntegral_norm_sq_eq hint.integrableOn
    _ = ((P.diag ξ).withDensity fun x => ‖g x‖ₑ ^ 2) B := (withDensity_apply _ hB).symm

/-- Integrating a real-valued bounded Borel symbol against a projection-valued measure yields a
self-adjoint operator. -/
theorem isSelfAdjoint_integral_ofRealFunction (P : ProjValMeasure X H) (g : X → ℝ)
    (hg : Measurable g) (hbound) :
    IsSelfAdjoint (P.integral (BoundedBorelFunction.ofRealFunction g hg hbound)) :=
  (BoundedBorelFunction.isSelfAdjoint_ofRealFunction g hg hbound).map P.integral

/-- **Exponential compatibility of projection-valued measure integrals.** For every bounded Borel
symbol `f : BoundedBorelFunction X`, `∫ exp f dP = exp (∫ f dP)`. -/
theorem integral_exp (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.integral (NormedSpace.exp f) = NormedSpace.exp (P.integral f) := by
  let +nondep : NormedAlgebra ℚ (BoundedBorelFunction X) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp P.integral P.continuous_integral f

/-- The squared extended norm of `(∫ g dP) ξ` is the second moment of `‖g‖ₑ` against
`P.diag ξ`. -/
theorem enorm_sq_integral_apply (P : ProjValMeasure X H) (g : BoundedBorelFunction X)
    (ξ : H) :
    ‖P.integral g ξ‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂(P.diag ξ) := by
  rw [← P.diag_univ, P.diag_integral, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- The extended norm of `(∫ g dP) ξ` is the `L²` seminorm `eLpNorm g 2 (P.diag ξ)`. -/
theorem enorm_integral_apply_eq_eLpNorm (P : ProjValMeasure X H) (g : BoundedBorelFunction X)
    (ξ : H) :
    ‖P.integral g ξ‖ₑ = eLpNorm g 2 (P.diag ξ) := by
  refine ENNReal.rpow_left_injective (show (2 : ℝ) ≠ 0 by norm_num) ?_
  dsimp only
  rw [ENNReal.rpow_two, P.enorm_sq_integral_apply,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      g.measurable.aestronglyMeasurable, ← ENNReal.rpow_mul]
  simp

end ProjValMeasure
end TauCeti
