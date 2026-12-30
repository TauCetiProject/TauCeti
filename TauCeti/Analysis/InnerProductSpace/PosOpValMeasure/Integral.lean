/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.FinMeasAdditive
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.MeasureTheory.Function.BoundedBorel.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CauchySchwarz
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integration of bounded Borel symbols against a POVM

For a positive operator-valued measure `E` on `X` acting on a complex Hilbert space `H`, this file
constructs the operator integral `E.integral : BoundedBorelFunction X →CP (H →L[ℂ] H)` as a
unital completely positive map.

On a simple symbol `s`, the integral is the finite sum `∑ c ∈ s.range, c • E(s ⁻¹' {c})`.
Following the extension pattern of
`TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Integral.lean`, we construct it via
`SimpleFunc.setToSimpleFunc` and `LinearMap.extendOfNorm`. Writing
`E(s ⁻¹' {c}) = √E(s ⁻¹' {c}) * √E(s ⁻¹' {c})`, the C⋆-algebra Cauchy–Schwarz inequality
(`Finset.norm_sum_mul_sq_le`) gives the contraction bound `‖E.simpleIntegral s‖ ≤ ‖s‖` for the
supremum norm. Simple symbols are dense in `BoundedBorelFunction X`, so the integral extends
uniquely by continuity (`LinearMap.extendOfNorm`) to a bounded linear map whose diagonal matrix
elements are Bochner integrals against `E.diag ξ`. Positivity follows directly from the pointwise
order characterization `BoundedBorelFunction.nonneg_iff`, and complete positivity follows from
commutativity of the domain (`PositiveLinearMap.toCompletelyPositiveMapOfCommDomain`).

## Main declarations

* `TauCeti.PosOpValMeasure.integral`: the integration map
  `BoundedBorelFunction X →CP (H →L[ℂ] H)`.
* `TauCeti.PosOpValMeasure.continuous_integral`, `norm_integral_le`, `eq_integral_of_continuous`:
  continuity, contractivity, and uniqueness from simple symbols.
* `TauCeti.PosOpValMeasure.integral_ofSimpleFunc`, `integral_indicator`, `integral_one`,
  `integral_algebraMap`: values on simple symbols, indicators, the unit, and scalars.
* `TauCeti.PosOpValMeasure.integral_diag_eq_inner_integral`: diagonal matrix elements are
  integrals against `E.diag ξ`.
* `TauCeti.ProjValMeasure.toPosOpValMeasure_integral`: compatibility with PVM integration.
* `TauCeti.PosOpValMeasure.compress_integral`, `integral_map`: compatibility with isometric
  compression and measurable pushforward.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Chapter 4.
* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  Theorem 4.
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

private theorem smulEffect_empty (E : PosOpValMeasure X H) : E.smulEffect ∅ = 0 := by
  ext c : 1
  simp [smulEffect_apply, effectOrZero_of_measurableSet E MeasurableSet.empty]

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

private theorem setToSimpleFunc_smulEffect_piecewise (E : PosOpValMeasure X H) (c : ℂ)
    {B : Set X} (hB : MeasurableSet B) :
    (SimpleFunc.piecewise B hB (SimpleFunc.const X c) 0).setToSimpleFunc E.smulEffect =
      c • E.effect B hB := by
  rw [← SimpleFunc.const_zero, SimpleFunc.setToSimpleFunc_indicator _ E.smulEffect_empty hB,
    smulEffect_apply, effectOrZero_of_measurableSet E hB]

/-- The integral of simple symbols against `E`, as a complex-linear map. -/
private def simpleIntegral (E : PosOpValMeasure X H) : SimpleFunc X ℂ →ₗ[ℂ] (H →L[ℂ] H) where
  toFun s := s.setToSimpleFunc E.smulEffect
  map_add' := E.setToSimpleFunc_smulEffect_add
  map_smul' c s := by
    induction s using SimpleFunc.induction with
    | const d hB =>
      rename_i B
      have hsmul : c • SimpleFunc.piecewise B hB (SimpleFunc.const X d) (SimpleFunc.const X 0) =
          SimpleFunc.piecewise B hB (SimpleFunc.const X (c * d)) (SimpleFunc.const X 0) := by
        ext x
        by_cases hx : x ∈ B <;> simp [SimpleFunc.piecewise_apply, hx]
      rw [RingHom.id_apply, hsmul, SimpleFunc.const_zero,
        setToSimpleFunc_smulEffect_piecewise, setToSimpleFunc_smulEffect_piecewise, smul_smul]
    | add _ hs₁ hs₂ =>
      rw [smul_add, setToSimpleFunc_smulEffect_add, setToSimpleFunc_smulEffect_add,
        smul_add, hs₁, hs₂]

private theorem simpleIntegral_apply (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.simpleIntegral s =
      ∑ c ∈ s.range, c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  change s.setToSimpleFunc E.smulEffect = _
  rw [SimpleFunc.setToSimpleFunc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smulEffect_apply, effectOrZero_of_measurableSet]

/-- The effects of the fibres of a simple function sum to the identity operator. -/
private theorem sum_effect_preimage_singleton (E : PosOpValMeasure X H) {α : Type*}
    (s : SimpleFunc X α) :
    ∑ c ∈ s.range, E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) = 1 := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  have hpart : (⋃ c ∈ s.range, s ⁻¹' {c}) = Set.univ := by
    ext x
    simp
  have hdisj : Set.Pairwise (s.range : Set α)
      (Disjoint on fun c : α => s ⁻¹' ({c} : Set α)) := fun a _ b _ hab =>
    Set.disjoint_left.mpr fun _ hxa hxb => hab (hxa.symm.trans hxb)
  have hmeas : E.diag ξ Set.univ = ∑ c ∈ s.range, E.diag ξ (s ⁻¹' {c}) := by
    rw [← hpart, measure_biUnion_finset hdisj (fun c _ => s.measurableSet_fiber c)]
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

/-- The integral of a simple symbol is bounded in operator norm by its supremum norm, via the
C⋆-algebra Cauchy–Schwarz inequality applied to the square roots of the fibre effects. -/
private theorem norm_simpleIntegral_le (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    ‖E.simpleIntegral s‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
  let S := BoundedBorelFunction.ofSimpleFunc s
  let e : ℂ → H →L[ℂ] H := fun c =>
    if c ∈ s.range then E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) else 0
  let r : ℂ → H →L[ℂ] H := fun c => CFC.sqrt (e c)
  have he_nonneg (c : ℂ) : 0 ≤ e c := by
    by_cases hc : c ∈ s.range
    · simp only [e, hc, ↓reduceIte]; exact E.effect_nonneg _ _
    · simp only [e, hc, ↓reduceIte, le_refl]
  have hr_sq (c : ℂ) : r c * r c = e c := CFC.sqrt_mul_sqrt_self (e c) (he_nonneg c)
  have hr_star (c : ℂ) : star (r c) = r c :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (e c))).star_eq
  have hAB : ∑ c ∈ s.range, (c • r c) * r c = E.simpleIntegral s := by
    rw [simpleIntegral_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [smul_mul_assoc, hr_sq]
    simp only [e, hc, ↓reduceIte]
  have hBB : ∑ c ∈ s.range, star (r c) * r c = 1 := by
    rw [← E.sum_effect_preimage_singleton s]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hr_star, hr_sq]
    simp only [e, hc, ↓reduceIte]
  have hAA_le : ∑ c ∈ s.range, (c • r c) * star (c • r c) ≤ (‖S‖ ^ 2 : ℝ) • (1 : H →L[ℂ] H) := by
    rw [← E.sum_effect_preimage_singleton s, Finset.smul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [star_smul, hr_star, smul_mul_smul_comm, hr_sq]
    simp only [e, hc, ↓reduceIte]
    have hcoeff : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcoeff, Complex.coe_smul]
    have hc_le : ‖c‖ ≤ ‖S‖ := by
      obtain ⟨x, hx⟩ := s.mem_range.mp hc
      simpa [S, hx] using BoundedBorelFunction.norm_coe_le_norm S x
    exact smul_le_smul_of_nonneg_right (by nlinarith [norm_nonneg c]) (E.effect_nonneg _ _)
  have hAA_nonneg : 0 ≤ ∑ c ∈ s.range, (c • r c) * star (c • r c) :=
    Finset.sum_nonneg fun c _ => mul_star_self_nonneg _
  have hnorm_AA : ‖∑ c ∈ s.range, (c • r c) * star (c • r c)‖ ≤ ‖S‖ ^ 2 := by
    refine (ContinuousLinearMap.norm_le_norm_of_nonneg_of_le hAA_nonneg hAA_le).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) ContinuousLinearMap.norm_id_le
  have hcs := Finset.norm_sum_mul_sq_le s.range (fun c => c • r c) r
  rw [hAB, hBB] at hcs
  have hsq : ‖E.simpleIntegral s‖ ^ 2 ≤ ‖S‖ ^ 2 :=
    hcs.trans ((mul_le_mul hnorm_AA ContinuousLinearMap.norm_id_le (norm_nonneg _)
      (sq_nonneg _)).trans_eq (mul_one _))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ## Extension to all bounded Borel symbols -/

private def integralCLM (E : PosOpValMeasure X H) :
    BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H) :=
  E.simpleIntegral.extendOfNorm BoundedBorelFunction.ofSimpleFunc.toLinearMap

private theorem integralCLM_ofSimpleFunc (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.integralCLM (BoundedBorelFunction.ofSimpleFunc s) = E.simpleIntegral s :=
  LinearMap.extendOfNorm_eq BoundedBorelFunction.denseRange_ofSimpleFunc
    ⟨1, fun s => by simpa using E.norm_simpleIntegral_le s⟩ s

private theorem norm_integralCLM_le (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    ‖E.integralCLM f‖ ≤ ‖f‖ := by
  have h := LinearMap.opNorm_extendOfNorm_le
    (f := E.simpleIntegral) (e := BoundedBorelFunction.ofSimpleFunc.toLinearMap)
    BoundedBorelFunction.denseRange_ofSimpleFunc
    zero_le_one (fun s => by simpa using E.norm_simpleIntegral_le s)
  simpa using (E.integralCLM.le_opNorm f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg f))

private theorem integral_diag_eq_inner_integralCLM (E : PosOpValMeasure X H)
    (f : BoundedBorelFunction X) (ξ : H) :
    ∫ x, f x ∂(E.diag ξ) = ⟪ξ, E.integralCLM f ξ⟫_ℂ := by
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f ?_ fun s => ?_
  · refine isClosed_eq ?_ (continuous_const.inner (E.integralCLM.continuous.clm_apply
      continuous_const))
    exact continuous_iff_continuousAt.mpr fun g => by
      refine Metric.continuousAt_iff.mpr fun ε hε => ?_
      let M : ℝ := (E.diag ξ).real Set.univ + 1
      have hMpos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
      refine ⟨ε / M, div_pos hε hMpos, fun {h} hdist => ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      rw [← integral_sub (h.integrable _) (g.integrable _)]
      calc ‖∫ x, (h - g) x ∂(E.diag ξ)‖
          ≤ ‖h - g‖ * (E.diag ξ).real Set.univ :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
              BoundedBorelFunction.norm_coe_le_norm (h - g) x)
        _ < (ε / M) * M := by
            have h1 : ‖h - g‖ * (E.diag ξ).real Set.univ ≤ (ε / M) * (E.diag ξ).real Set.univ :=
              mul_le_mul_of_nonneg_right hdist.le ENNReal.toReal_nonneg
            have h2 : (ε / M) * (E.diag ξ).real Set.univ < (ε / M) * M :=
              mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hMpos)
            exact h1.trans_lt h2
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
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
theorem continuous_integral (E : PosOpValMeasure X H) : Continuous E.integral := by
  have heq : ⇑E.integral = ⇑E.integralCLM := funext E.integral_eq_integralCLM
  rw [heq]
  exact E.integralCLM.continuous

/-- Integration against a POVM is a contraction for the supremum norm. -/
theorem norm_integral_le (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    ‖E.integral f‖ ≤ ‖f‖ := by
  rw [E.integral_eq_integralCLM]
  exact E.norm_integralCLM_le f

/-- A continuous map agreeing with `E.integral` on simple symbols equals `E.integral`. -/
theorem eq_integral_of_continuous (E : PosOpValMeasure X H)
    {Φ : BoundedBorelFunction X → H →L[ℂ] H} (hΦ : Continuous Φ)
    (h : ∀ s, Φ (BoundedBorelFunction.ofSimpleFunc s) =
      E.integral (BoundedBorelFunction.ofSimpleFunc s)) :
    Φ = ⇑E.integral :=
  funext fun f => BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
    (isClosed_eq hΦ E.continuous_integral) h

/-- The integral of a simple symbol `s` is `∑ c ∈ s.range, c • E(s ⁻¹' {c})`. -/
theorem integral_ofSimpleFunc (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.integral (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  rw [integral_eq_integralCLM, integralCLM_ofSimpleFunc, simpleIntegral_apply]

/-- The integral of the indicator of a measurable set `B` is the effect `E(B)`. -/
@[simp]
theorem integral_indicator (E : PosOpValMeasure X H) {B : Set X} (hB : MeasurableSet B) :
    E.integral (BoundedBorelFunction.indicator B hB 1) = E.effect B hB := by
  rw [← one_smul ℂ (BoundedBorelFunction.indicator B hB 1),
    ← BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero, integral_eq_integralCLM,
    integralCLM_ofSimpleFunc]
  exact (E.setToSimpleFunc_smulEffect_piecewise 1 hB).trans (one_smul ℂ _)

/-- Integrating the constant symbol `1` gives the identity operator. -/
@[simp]
theorem integral_one (E : PosOpValMeasure X H) : E.integral 1 = 1 := by
  rw [← BoundedBorelFunction.indicator_univ (1 : BoundedBorelFunction X),
    E.integral_indicator MeasurableSet.univ, E.effect_univ, ContinuousLinearMap.one_def]

/-- Integrating a constant scalar symbol gives that scalar multiple of the identity. -/
@[simp]
theorem integral_algebraMap (E : PosOpValMeasure X H) (c : ℂ) :
    E.integral (algebraMap ℂ (BoundedBorelFunction X) c) = c • (1 : H →L[ℂ] H) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, E.integral_one]

/-- Diagonal matrix elements of `E.integral f` are Bochner integrals against `E.diag ξ`. -/
theorem integral_diag_eq_inner_integral (E : PosOpValMeasure X H)
    (f : BoundedBorelFunction X) (ξ : H) :
    ∫ x, f x ∂(E.diag ξ) = ⟪ξ, E.integral f ξ⟫_ℂ := by
  rw [E.integral_eq_integralCLM]
  exact E.integral_diag_eq_inner_integralCLM f ξ

/-- Compressing a POVM by an isometry compresses its integration map. -/
theorem compress_integral {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (f : BoundedBorelFunction X) :
    (E.compress V).integral f =
      V.toContinuousLinearMap.adjoint.comp ((E.integral f).comp V.toContinuousLinearMap) := by
  have hcont : Continuous fun g : BoundedBorelFunction X =>
      V.toContinuousLinearMap.adjoint.comp ((E.integral g).comp V.toContinuousLinearMap) :=
    (ContinuousLinearMap.compL ℂ H K H V.toContinuousLinearMap.adjoint).continuous.comp
      (((ContinuousLinearMap.compL ℂ H K K).flip V.toContinuousLinearMap).continuous.comp
        E.continuous_integral)
  refine congrFun ((E.compress V).eq_integral_of_continuous hcont fun s => ?_).symm f
  rw [integral_ofSimpleFunc, integral_ofSimpleFunc]
  ext ξ
  simp [map_sum, map_smul, compress_effect]

/-- **Change of variables** for POVM integration. -/
theorem integral_map {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (κ : X → Y) (hκ : Measurable κ) (f : BoundedBorelFunction Y) :
    (E.map κ hκ).integral f = E.integral (BoundedBorelFunction.compStarAlgHom' κ hκ f) := by
  refine (congrFun ((E.map κ hκ).eq_integral_of_continuous
    (E.continuous_integral.comp (map_continuous _)) fun s => ?_) f).symm
  rw [Function.comp_apply]
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    simp [BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      BoundedBorelFunction.compStarAlgHom'_indicator]
  | add _ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]

end PosOpValMeasure

namespace ProjValMeasure

/-- Integrating against `P.toPosOpValMeasure` agrees with integrating against `P`. -/
@[simp]
theorem toPosOpValMeasure_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.toPosOpValMeasure.integral f = P.integral f := by
  refine congrFun
    (P.toPosOpValMeasure.eq_integral_of_continuous P.continuous_integral fun s => ?_).symm f
  rw [PosOpValMeasure.integral_ofSimpleFunc, P.integral_ofSimpleFunc]
  simp only [toPosOpValMeasure_effect]

end ProjValMeasure

end TauCeti
