/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.FinMeasAdditive
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Integration of bounded Borel symbols against a positive operator-valued measure

For a positive operator-valued measure `E` on `X` acting on a complex Hilbert space `H`, this file
constructs the operator integral `E.integral f = ∫ f dE` of a bounded Borel symbol
`f : BoundedBorelFunction X` as a continuous complex-linear map
`BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H)`.

On a simple symbol taking the value `c` on the measurable fibre `s ⁻¹' {c}`, the integral is the
finite sum `∑ c • E(s ⁻¹' {c})`. Its diagonal matrix element against `ξ` is the integral of `s`
against the diagonal measure `E.diag ξ`, which by complex polarization and the parallelogram law
gives the operator-norm bound `‖∫ s dE‖ ≤ 2 ‖s‖`. Simple symbols are dense in
`BoundedBorelFunction X`, so the integral extends uniquely by continuity. It is unital,
star-preserving, and positive (sending pointwise nonnegative symbols to positive operators). The
sharp contraction bound `‖E.integral f‖ ≤ ‖f‖` follows from Naimark dilation.

## Main declarations

* `PosOpValMeasure.integral`: the operator integral `BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H)`.
* `PosOpValMeasure.integral_ofSimpleFunc`, `integral_indicator`, `integral_one`,
  `integral_algebraMap`: values on simple symbols, indicators, the unit, and constants.
* `PosOpValMeasure.eq_integral_of_continuous`: uniqueness of a continuous extension from simple
  symbols.
* `PosOpValMeasure.integral_diag_eq_inner_integral`: diagonal matrix elements are Bochner
  integrals against `E.diag ξ`.
* `PosOpValMeasure.integral_star`: the integral preserves the involution.
* `PosOpValMeasure.isPositive_integral_of_nonneg` and `integral_nonneg_of_nonneg`: positivity.
* `PosOpValMeasure.integral_toPosOpValMeasure`: compatibility with `ProjValMeasure.integral`.
* `PosOpValMeasure.integral_map`: change of variables under measurable pushforward.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexOrder InnerProductSpace ENNReal

namespace TauCeti
namespace PosOpValMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Simple symbols -/

open scoped Classical in
/-- The effect field of `E`, extended by zero to non-measurable sets. -/
private def effectOrZero (E : PosOpValMeasure X H) (B : Set X) : H →L[ℂ] H :=
  if hB : MeasurableSet B then E.effect B hB else 0

private theorem effectOrZero_of_measurableSet (E : PosOpValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) : E.effectOrZero B = E.effect B hB := by
  simp [effectOrZero, hB]

/-- The real-linear set function `B ↦ (c ↦ c • E(B))` extended by `setToSimpleFunc`. -/
private def smulEffect (E : PosOpValMeasure X H) (B : Set X) : ℂ →L[ℝ] H →L[ℂ] H :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight (E.effectOrZero B)

private theorem smulEffect_apply (E : PosOpValMeasure X H) (B : Set X) (c : ℂ) :
    E.smulEffect B c = c • E.effectOrZero B :=
  (rfl)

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
    | @const d B hB =>
      have hsmul : c • SimpleFunc.piecewise B hB (SimpleFunc.const X d) 0 =
          SimpleFunc.piecewise B hB (SimpleFunc.const X (c * d)) 0 := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      simp only [RingHom.id_apply, SimpleFunc.const_zero, hsmul,
        setToSimpleFunc_smulEffect_piecewise, smul_smul]
    | add _ hs₁ hs₂ =>
      simp only [RingHom.id_apply] at hs₁ hs₂ ⊢
      rw [smul_add, setToSimpleFunc_smulEffect_add, setToSimpleFunc_smulEffect_add,
        smul_add, hs₁, hs₂]

private theorem simpleIntegral_apply (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.simpleIntegral s =
      ∑ c ∈ s.range, c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  rw [simpleIntegral, LinearMap.coe_mk, AddHom.coe_mk, SimpleFunc.setToSimpleFunc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smulEffect_apply, effectOrZero_of_measurableSet]

/-- Diagonal matrix elements of the integral of a simple symbol are integrals against the
diagonal measures. -/
private theorem integral_diag_eq_inner_simpleIntegral (E : PosOpValMeasure X H)
    (s : SimpleFunc X ℂ) (ξ : H) : ∫ x, s x ∂(E.diag ξ) = ⟪ξ, E.simpleIntegral s ξ⟫_ℂ := by
  rw [← s.integral_eq_integral (SimpleFunc.integrable_of_isFiniteMeasure s),
    SimpleFunc.integral_eq, simpleIntegral_apply]
  simp [inner_sum, inner_smul_right, E.inner_effect, measureReal_def, mul_comm]

/-- Elementary bound `‖∫ s dE‖ ≤ 2 ‖s‖` on simple symbols, via polarization and the
parallelogram law. -/
private theorem norm_simpleIntegral_le (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    ‖E.simpleIntegral s‖ ≤ 2 * ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun x y hx hy => ?_
  have hdiag (v : H) :
      ‖⟪v, E.simpleIntegral s v⟫_ℂ‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ * ‖v‖ ^ 2 := by
    rw [← E.integral_diag_eq_inner_simpleIntegral s v]
    have hbound (t : X) : ‖s t‖ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
      simpa [BoundedBorelFunction.ofSimpleFunc_apply] using
        BoundedBorelFunction.norm_coe_le_norm (BoundedBorelFunction.ofSimpleFunc s) t
    simpa [E.diag_real_univ v] using
      norm_integral_le_of_norm_le_const (μ := E.diag v) (Eventually.of_forall hbound)
  have hpol : ‖⟪y, E.simpleIntegral s x⟫_ℂ‖ ≤
      (‖⟪x + y, E.simpleIntegral s (x + y)⟫_ℂ‖ +
        ‖⟪x - y, E.simpleIntegral s (x - y)⟫_ℂ‖ +
        ‖⟪x + Complex.I • y, E.simpleIntegral s (x + Complex.I • y)⟫_ℂ‖ +
        ‖⟪x - Complex.I • y, E.simpleIntegral s (x - Complex.I • y)⟫_ℂ‖) / 4 :=
    LinearMap.norm_inner_le_add (E.simpleIntegral s).toLinearMap y x
  have hpar₁ : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℂ x y
    rw [hx, hy] at h
    linarith
  have hpar₂ : ‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℂ x (Complex.I • y)
    rw [norm_smul, Complex.norm_I, one_mul, hx, hy] at h
    linarith
  have hre : RCLike.re ⟪E.simpleIntegral s x, y⟫_ℂ ≤ ‖⟪y, E.simpleIntegral s x⟫_ℂ‖ := by
    rw [← inner_conj_symm]
    exact (Complex.re_le_norm (star ⟪y, E.simpleIntegral s x⟫_ℂ)).trans_eq (norm_star _)
  have hsum : ‖⟪x + y, E.simpleIntegral s (x + y)⟫_ℂ‖ +
      ‖⟪x - y, E.simpleIntegral s (x - y)⟫_ℂ‖ +
      ‖⟪x + Complex.I • y, E.simpleIntegral s (x + Complex.I • y)⟫_ℂ‖ +
      ‖⟪x - Complex.I • y, E.simpleIntegral s (x - Complex.I • y)⟫_ℂ‖ ≤
      8 * ‖BoundedBorelFunction.ofSimpleFunc s‖ := by
    calc _ ≤ ‖BoundedBorelFunction.ofSimpleFunc s‖ * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 +
            (‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2)) := by
          linarith [hdiag (x + y), hdiag (x - y), hdiag (x + Complex.I • y),
            hdiag (x - Complex.I • y)]
      _ = 8 * ‖BoundedBorelFunction.ofSimpleFunc s‖ := by rw [hpar₁, hpar₂]; ring
  linarith [hre, hpol, hsum]

/-! ## The integral of a bounded Borel symbol -/

/-- The **integral** of a bounded Borel symbol against a positive operator-valued measure `E`,
`E.integral f = ∫ f dE`, as a continuous complex-linear map. It is characterized by
`integral_ofSimpleFunc` on simple symbols and its continuity; see `eq_integral_of_continuous`. -/
def integral (E : PosOpValMeasure X H) : BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H) :=
  E.simpleIntegral.extendOfNorm BoundedBorelFunction.ofSimpleFunc.toLinearMap

private theorem integral_ofSimpleFunc_eq_simpleIntegral (E : PosOpValMeasure X H)
    (s : SimpleFunc X ℂ) :
    E.integral (BoundedBorelFunction.ofSimpleFunc s) = E.simpleIntegral s :=
  LinearMap.extendOfNorm_eq BoundedBorelFunction.denseRange_ofSimpleFunc
    ⟨2, fun s => E.norm_simpleIntegral_le s⟩ s

/-- A continuous map on bounded Borel symbols that agrees with `E.integral` on simple symbols is
`E.integral`, since simple symbols are dense. -/
theorem eq_integral_of_continuous (E : PosOpValMeasure X H)
    {Φ : BoundedBorelFunction X → H →L[ℂ] H} (hΦ : Continuous Φ)
    (h : ∀ s, Φ (BoundedBorelFunction.ofSimpleFunc s) =
      E.integral (BoundedBorelFunction.ofSimpleFunc s)) :
    Φ = ⇑E.integral :=
  funext fun f => BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
    (isClosed_eq hΦ E.integral.continuous) h

/-- The integral of a simple symbol `s` is `∑ c • E(s ⁻¹' {c})`. -/
theorem integral_ofSimpleFunc (E : PosOpValMeasure X H) (s : SimpleFunc X ℂ) :
    E.integral (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, c • E.effect (s ⁻¹' {c}) (s.measurableSet_fiber c) :=
  (E.integral_ofSimpleFunc_eq_simpleIntegral s).trans (E.simpleIntegral_apply s)

/-- The integral of the indicator of a measurable set `B` is the effect `E(B)`. -/
@[simp]
theorem integral_indicator (E : PosOpValMeasure X H) {B : Set X} (hB : MeasurableSet B) :
    E.integral (BoundedBorelFunction.indicator B hB 1) = E.effect B hB := by
  rw [← one_smul ℂ (BoundedBorelFunction.indicator B hB 1),
    ← BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
    integral_ofSimpleFunc_eq_simpleIntegral]
  exact (E.setToSimpleFunc_smulEffect_piecewise 1 hB).trans (one_smul ℂ _)

/-- Integrating the constant symbol `1` yields the identity operator. -/
@[simp]
theorem integral_one (E : PosOpValMeasure X H) : E.integral 1 = 1 := by
  have h1 : (1 : BoundedBorelFunction X) =
      BoundedBorelFunction.indicator Set.univ MeasurableSet.univ 1 := by
    ext x; simp
  rw [h1, E.integral_indicator MeasurableSet.univ, E.effect_univ, ContinuousLinearMap.one_def]

/-- Integrating a constant scalar symbol gives the corresponding scalar multiple of the identity. -/
@[simp]
theorem integral_algebraMap (E : PosOpValMeasure X H) (c : ℂ) :
    E.integral (algebraMap ℂ (BoundedBorelFunction X) c) = c • (1 : H →L[ℂ] H) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, E.integral_one]

/-- Diagonal matrix elements of the integral are Bochner integrals against the diagonal measures:
`∫ x, f x ∂(E.diag ξ) = ⟪ξ, E.integral f ξ⟫_ℂ`. -/
theorem integral_diag_eq_inner_integral (E : PosOpValMeasure X H) (f : BoundedBorelFunction X)
    (ξ : H) : ∫ x, f x ∂(E.diag ξ) = ⟪ξ, E.integral f ξ⟫_ℂ := by
  obtain ⟨s, hs_le, hs⟩ := BoundedBorelFunction.exists_seq_tendsto_ofSimpleFunc f
  have hcont : Continuous fun g => ⟪ξ, E.integral g ξ⟫_ℂ :=
    continuous_const.inner ((ContinuousLinearMap.apply ℂ H ξ).continuous.comp E.integral.continuous)
  refine tendsto_nhds_unique (f := fun n => ∫ x, s n x ∂(E.diag ξ)) (l := atTop) ?_
    (((hcont.tendsto f).comp hs).congr fun n => ?_)
  · refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (s n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hs_le n)) (Eventually.of_forall fun x => ?_)
    rw [BoundedBorelFunction.tendsto_iff_tendstoUniformly] at hs
    simpa using hs.tendsto_at x
  · rw [Function.comp_apply, integral_ofSimpleFunc_eq_simpleIntegral,
      integral_diag_eq_inner_simpleIntegral]

/-- The integral against a POVM preserves the involution. -/
@[simp]
theorem integral_star (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    E.integral (star f) = star (E.integral f) := by
  have h := congrFun (E.eq_integral_of_continuous (Φ := fun g => star (E.integral (star g)))
    (continuous_star.comp (E.integral.continuous.comp continuous_star)) fun s => by
      induction s using SimpleFunc.induction with
      | @const c B hB =>
        rw [← map_star BoundedBorelFunction.ofSimpleFunc,
          SimpleFunc.const_zero, SimpleFunc.star_piecewise, SimpleFunc.star_const, star_zero,
          BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
          BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
          map_smul, map_smul, E.integral_indicator hB, star_smul,
          (E.isSelfAdjoint_effect B hB).star_eq, star_star]
      | add _ hs₁ hs₂ =>
        simp only [map_add, star_add, hs₁, hs₂]) (star f)
  simpa using h.symm

/-- The integral of a pointwise nonnegative bounded Borel symbol is a positive operator. -/
theorem isPositive_integral_of_nonneg (E : PosOpValMeasure X H) {f : BoundedBorelFunction X}
    (hf : ∀ x, 0 ≤ f x) : (E.integral f).IsPositive := by
  have hstar : star f = f := by
    ext x
    obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (hf x)
    exact Complex.ext (by simp) (by simp [← him])
  have hsa : IsSelfAdjoint (E.integral f) := by
    rw [IsSelfAdjoint, ← E.integral_star, hstar]
  refine (ContinuousLinearMap.isPositive_iff' _).mpr ⟨hsa, fun ξ => ?_⟩
  rw [← inner_conj_symm, ← E.integral_diag_eq_inner_integral f ξ]
  have hfeq : (fun x => f x) = fun x => ((f x).re : ℂ) := funext fun x => by
    obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (hf x)
    exact Complex.ext rfl (by simp [← him])
  rw [hfeq]
  have hofReal : (∫ x, ((f x).re : ℂ) ∂(E.diag ξ)) = ((∫ x, (f x).re ∂(E.diag ξ) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal]
  exact star_nonneg_iff.mpr <| Complex.nonneg_iff.mpr
    ⟨by simpa using integral_nonneg fun x => (Complex.nonneg_iff.mp (hf x)).1, by simp⟩

/-- The integral of a pointwise nonnegative bounded Borel symbol is nonnegative in the Loewner
order. -/
theorem integral_nonneg_of_nonneg (E : PosOpValMeasure X H) {f : BoundedBorelFunction X}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ E.integral f :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (E.isPositive_integral_of_nonneg hf)

/-- Integrating against `P.toPosOpValMeasure` agrees with `ProjValMeasure.integral`. -/
@[simp]
theorem integral_toPosOpValMeasure (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.toPosOpValMeasure.integral f = P.integral f := by
  refine (congrFun (P.toPosOpValMeasure.eq_integral_of_continuous P.continuous_integral fun s => ?_)
    f).symm
  rw [P.integral_ofSimpleFunc, P.toPosOpValMeasure.integral_ofSimpleFunc]
  simp only [ProjValMeasure.toPosOpValMeasure_effect]

/-- **Change of variables** for the integral against a POVM: integrating a bounded Borel symbol
`f` on `Y` against `E.map g hg` is integrating its pullback `f ∘ g` against `E`. -/
theorem integral_map (E : PosOpValMeasure X H) (g : X → Y) (hg : Measurable g)
    (f : BoundedBorelFunction Y) :
    (E.map g hg).integral f = E.integral (BoundedBorelFunction.compStarAlgHom' g hg f) := by
  have hcont : Continuous (BoundedBorelFunction.compStarAlgHom' g hg) :=
    AddMonoidHomClass.continuous_of_bound (BoundedBorelFunction.compStarAlgHom' g hg) 1 fun h => by
      rw [one_mul]
      exact (BoundedBorelFunction.norm_le (norm_nonneg h)).mpr fun x => by
        rw [BoundedBorelFunction.compStarAlgHom'_apply]
        exact BoundedBorelFunction.norm_coe_le_norm h (g x)
  refine (congrFun ((E.map g hg).eq_integral_of_continuous
    (E.integral.continuous.comp hcont) fun s => ?_) f).symm
  rw [Function.comp_apply]
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    simp [BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      BoundedBorelFunction.compStarAlgHom'_indicator]
  | add _ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]

end PosOpValMeasure
end TauCeti
