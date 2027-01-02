/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.SegmentIncrement
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import TauCeti.Topology.Instances.ENNReal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.MeasureTheory.Function.LpSeminorm.FDeriv
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Basic.ENNReal.Real
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The `Lᵖ` translation estimate

This file develops continuous translation of `Lᵖ` functions on a space with continuous addition
carrying a right-invariant measure, translation equivalences on additive groups, and the
quantitative translation estimate for `C¹` functions on a real normed space:

`‖u(· + h) - u‖_p ≤ ‖h‖ ‖Du‖_p`.

Translation of `Lᵖ` classes is a linear isometric equivalence, it is an action of the additive
group, and for `1 ≤ p < ∞` it is strongly continuous. The translation increments of any `Lᵖ`
function tend to zero for every `p < ∞`, including the quasi-normed range `p < 1`, by density of
simple functions. The translation estimate is the quantitative form of this continuity
for a `C¹` function, and needs no integrability of the function itself.

## Main declarations

* `MeasureTheory.Lp.continuous_compMeasurePreserving_add_right`: strong continuity of translation
  of `Lᵖ` classes for `p < ∞`.
* `MeasureTheory.Measure.translateLp`: translation by a group element as a linear
  isometric equivalence of `Lᵖ`.
* `MeasureTheory.Measure.coeFn_translateLp`, `MeasureTheory.MemLp.coeFn_translateLp_toLp`:
  translation is almost everywhere precomposition by addition.
* `MeasureTheory.Measure.coeFn_translateLp_ae_eq`: translates of almost everywhere equal
  functions are almost everywhere equal, also between different exponents.
* `MeasureTheory.MemLp.restrict_Ici_indicator_comp_sub`: the translate
  `u ↦ f(u - t₀) 1_{u ≥ t₀}`, for any real `t₀`, of a function in `Lᵖ` on `[0, ∞)` is again in
  `Lᵖ` on `[0, ∞)`.
* `ContinuousLinearMap.compLpL_translateLp`: translation commutes with postcomposition by a
  continuous linear map.
* `MeasureTheory.Measure.translateLp_zero`, `MeasureTheory.Measure.translateLp_symm`,
  `MeasureTheory.Measure.translateLp_add`: translation is an action of the additive group.
* `MeasureTheory.Measure.integral_translateLp`: change of variables in a pairing with a translated
  `Lᵖ` class.
* `MeasureTheory.Measure.continuous_translateLp`: strong continuity of `translateLp` for `p < ∞`.
* `TauCeti.integrable_smul_translateLp`: for `p < ∞`, the translates of an `Lᵖ` function weighted
  by an integrable kernel form a Bochner-integrable `Lᵖ`-valued function.
* `MeasureTheory.Measure.tendsto_translateLp_of_tendsto`: translates of convergent `Lᵖ` classes
  by vanishing translations converge to the same limit.
* `MeasureTheory.Measure.enorm_translateLp_sub`: identifies the norm of an `Lᵖ` translation
  increment with its pointwise `eLpNorm`.
* `MeasureTheory.Measure.setLIntegral_eNorm_translateLp_sub_ne_top`,
  `MeasureTheory.Measure.lintegral_eNorm_mul_eLpNorm_sub_le`,
  `MeasureTheory.Measure.toReal_setLIntegral_eNorm_translateLp_sub`: integrals of the translation
  increments over a set: they are finite over a set of finite measure, they bound the increments
  integrated against a bounded kernel supported in the set, and over a ball they are a multiple of
  the average increment.
* `MeasureTheory.MemLp.comp_add_right_restrict_of_mapsTo`: translation preserves `Lᵖ` on a smaller
  domain whose translate stays in the original domain.
* `MeasureTheory.AEStronglyMeasurable.comp_add_right_restrict_of_mapsTo`,
  `Filter.EventuallyEq.comp_add_right_restrict_of_mapsTo`: the same for almost everywhere strong
  measurability and almost everywhere equality.
* `MeasureTheory.tendsto_measure_preimage_add_right_symmDiff_nhds_zero`: a set of finite measure
  moves continuously in measure under translation.
* `MeasureTheory.tendsto_eLpNorm_indicator_const_comp_add_sub`: translation increments of the
  indicator of a set of finite measure tend to zero, for every `p < ∞`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`: translation increments of an `Lᵖ` function
  tend to zero, for every `p < ∞`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_restrict_closedBall`: translates escaping to
  infinity tend to zero in `Lᵖ` on every ball, for `p < ∞`.
* `MeasureTheory.MemLp.ae_eq_zero_of_tendsto_eLpNorm_comp_add_sub`: translates of a nonzero `Lᵖ`
  function escaping to infinity have no `Lᵖ` limit, for `0 < p < ∞`.
* `MeasureTheory.Integrable.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub`: dominated
  convergence in `L¹` with translates `k (· - c i)` of one integrable function as moving bounds,
  for translations `c i` converging to `b`, when `k` is continuous at `x - b` for almost every
  `x`.
* `MeasureTheory.eLpNorm_comp_add_right`, `MeasureTheory.eLpNorm_comp_sub_right`: translation
  invariance of the `Lᵖ` seminorm.
* `MeasureTheory.eLpNorm_comp_add_right_restrict_preimage`: translation invariance of the `Lᵖ`
  seminorm on a set.
* `MeasureTheory.Measure.eLpNorm_translateLp`: translation of an `Lᵖ` class preserves its
  `Lᵠ` seminorm for every exponent `q`.
* `MeasureTheory.eLpNorm_comp_add_sub_le_two_mul`: a translation increment is at most twice the
  function.
* `TauCeti.eLpNorm_sum_comp_add_le`: a sum of translates `∑_{i ∈ s} g(· + v i)` has `Lᵖ` seminorm
  at most `N ^ (1/p - 1)₊ #s ‖g‖_p`, where `N` is the number of distinct shifts.
* `ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply`: the local translation estimate,
  bounding the increment on a set `K` by the directional derivative on a set containing the
  segments `[x, x + h]`, `x ∈ K`.
* `ContDiff.lintegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`: the global translation estimate.
* `ContDiff.lintegral_enorm_toLp_add_sub_rpow_le`: the translation estimate on a slice `{t} × E` of
  a product `WithLp p (G × E)`, in terms of the full derivative on that slice.
* `ContDiff.tendsto_eLpNorm_comp_add_sub`: continuity of translation in `Lᵖ` for a `C¹` function
  with `Lᵖ` derivative.
* `ContDiff.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv`: the second-order
  translation estimate, bounding a mixed second difference by the second derivative.
* `HasCompactSupport.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv`: difference quotients
  of a compactly supported `C¹` function converge in `Lᵖ` to its directional derivative.
* `LipschitzWith.eLpNorm_comp_add_sub_le`, `LipschitzWith.eLpNorm_inv_smul_comp_add_smul_sub_le`:
  the translation increments and difference quotients of a Lipschitz function are bounded in every
  `Lᵖ` by the measure of its support.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.3; L. C. Evans, *Partial Differential Equations*, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace MeasureTheory

namespace Lp

variable {E F : Type*} [Add E] [MeasurableSpace E] [TopologicalSpace E] [ContinuousAdd E]
  [BorelSpace E] [R1Space E] [NormedAddCommGroup F] {mu : Measure E} [mu.IsAddRightInvariant]
  [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_compMeasurePreserving_add_right (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ compMeasurePreserving (· + h) (measurePreserving_add_right mu h) f := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  exact continuous_const.compMeasurePreservingLp hT
    (fun h ↦ measurePreserving_add_right mu h) hp

end Lp

namespace Measure

section LpTranslation

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation by `h` on `Lᵖ`, as a linear isometric equivalence: almost everywhere it sends `f`
to `f (· + h)`, and its inverse is translation by `-h`. -/
def translateLp (mu : Measure E) [mu.IsAddRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : E) : Lp F p mu ≃ₗᵢ[ℝ] Lp F p mu :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_add_right mu h)
    (measurePreserving_add_right mu (-h))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Translation by `h` is almost everywhere precomposition by addition of `h`. -/
theorem coeFn_translateLp (h : E) (f : Lp F p mu) :
    ⇑(translateLp mu p h f) =ᵐ[mu] ⇑f ∘ (· + h) := by
  rw [translateLp]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Translations of almost everywhere equal functions are almost everywhere equal, also between
different exponents. -/
theorem coeFn_translateLp_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (h : E) {f : Lp F p mu}
    {g : Lp F q mu} (hfg : ⇑f =ᵐ[mu] ⇑g) :
    ⇑(translateLp mu p h f) =ᵐ[mu] ⇑(translateLp mu q h g) := by
  filter_upwards [coeFn_translateLp (mu := mu) h f, coeFn_translateLp (mu := mu) h g,
    (measurePreserving_add_right mu h).quasiMeasurePreserving.ae_eq_comp hfg] with z h₁ h₂ h₃
  rw [h₁, h₂]
  exact h₃

/-- Translation commutes with postcomposition by a continuous linear map. -/
theorem _root_.ContinuousLinearMap.compLpL_translateLp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) (h : E) (f : Lp F p mu) :
    L.compLpL p mu (translateLp mu p h f) = translateLp mu p h (L.compLpL p mu f) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (translateLp mu p h f), coeFn_translateLp (mu := mu) h f,
    coeFn_translateLp (mu := mu) h (L.compLpL p mu f),
    (measurePreserving_add_right mu h).quasiMeasurePreserving.tendsto_ae.eventually
      (L.coeFn_compLpL f)] with x hL htr htrL hLtr
  rw [hL, htr, htrL]
  exact hLtr.symm

/-- Translation commutes with scalar multiplication on the target space. -/
@[simp]
theorem translateLp_smul {R : Type*} [NormedRing R] [Module R F] [IsBoundedSMul R F]
    (mu : Measure E) [mu.IsAddRightInvariant] (h : E) (c : R) (f : Lp F p mu) :
    translateLp mu p h (c • f) = c • translateLp mu p h f := by
  simp only [translateLp, Lp.compMeasurePreservingₗᵢEquiv_apply, Lp.compMeasurePreserving_smul]

/-- Translating by `h₁ + h₂` is translating by `h₂` and then by `h₁`, so these
equivalences give a left action even when addition is not commutative. -/
theorem translateLp_add (h₁ h₂ : E) :
    translateLp (F := F) mu p (h₁ + h₂) = (translateLp mu p h₂).trans (translateLp mu p h₁) := by
  refine LinearIsometryEquiv.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_translateLp (mu := mu) (h₁ + h₂) f,
    coeFn_translateLp (mu := mu) h₁ (translateLp mu p h₂ f),
    (measurePreserving_add_right mu h₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp (mu := mu) h₂ f)] with x hx hy hz
  simp only [Function.comp_apply] at hx hy hz
  rw [hx, LinearIsometryEquiv.trans_apply, hy, hz]
  exact congrArg _ (add_assoc _ _ _).symm

/-- Translation by zero is the identity on `Lᵖ`. -/
@[simp]
theorem translateLp_zero (f : Lp F p mu) : translateLp mu p 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp (mu := mu) 0 f] with x hx
  simpa only [Function.comp_apply, add_zero] using hx

/-- The inverse of translation by `h` is translation by `-h`. -/
@[simp]
theorem translateLp_symm (h : E) :
    (translateLp (F := F) mu p h).symm = translateLp mu p (-h) :=
  LinearIsometryEquiv.ext fun f => (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    rw [← LinearIsometryEquiv.trans_apply, ← translateLp_add, add_neg_cancel, translateLp_zero]

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_translateLp [TopologicalSpace E] [ContinuousAdd E] [BorelSpace E] [R1Space E]
    [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ translateLp mu p h f := by
  simpa only [translateLp, Lp.compMeasurePreservingₗᵢEquiv_apply] using
    Lp.continuous_compMeasurePreserving_add_right hp f

/-- Translations by vectors tending to zero of `Lᵖ` classes converging to `g` converge to `g`,
when `p < ∞`. -/
theorem tendsto_translateLp_of_tendsto [TopologicalSpace E] [ContinuousAdd E] [BorelSpace E]
    [R1Space E] [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] (hp : p ≠ ∞)
    {I : Type*} {l : Filter I} {h : I → E} (hh : Filter.Tendsto h l (nhds 0))
    {A : I → Lp F p mu} {g : Lp F p mu} (hA : Filter.Tendsto A l (nhds g)) :
    Filter.Tendsto (fun i ↦ translateLp mu p (h i) (A i)) l (nhds g) := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  have key : Filter.Tendsto (fun i ↦ translateLp mu p (h i) (A i)) l
      (nhds (translateLp mu p 0 g)) := by
    simp only [translateLp, Lp.compMeasurePreservingₗᵢEquiv_apply]
    exact hA.compMeasurePreservingLp ((hT.tendsto 0).comp hh)
      (fun i ↦ measurePreserving_add_right mu (h i)) (measurePreserving_add_right mu 0) hp
  rwa [translateLp_zero] at key

/-- The `Lᵖ` extended norm of a translation increment is its pointwise `eLpNorm`. -/
theorem enorm_translateLp_sub (h : E) (f : Lp F p mu) :
    ‖translateLp mu p h f - f‖ₑ = eLpNorm (fun x ↦ f (x + h) - f x) p mu := by
  have hae : ⇑(translateLp mu p h f - f) =ᵐ[mu] fun x ↦ f (x + h) - f x := by
    filter_upwards [Lp.coeFn_sub (translateLp mu p h f) f,
      coeFn_translateLp (mu := mu) h f] with x hx hy
    rw [hx, Pi.sub_apply, hy]
    rfl
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae]

/-- The integral of the translation increments `‖f(· + h) - f‖ₚ` of `f ∈ Lᵖ` over a set of finite
measure is finite. -/
theorem setLIntegral_eNorm_translateLp_sub_ne_top {s : Set E} (hs : mu s ≠ ∞) (f : Lp F p mu) :
    ∫⁻ h in s, ‖translateLp mu p h f - f‖ₑ ∂mu ≠ ∞ := by
  refine (setLIntegral_lt_top_of_le_nnreal hs ⟨2 * ‖f‖₊, fun h _ ↦ ?_⟩).ne
  refine eNorm_sub_le.trans_eq ?_
  rw [LinearIsometryEquiv.eNorm_map, ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul, eNorm_eq_nnNorm]

/-- A kernel `k` supported in a measurable set `s` and bounded by `c` integrates the translation
increments of `f ∈ Lᵖ` to at most `c ∫_s ‖f(· + h) - f‖ₚ dh`. -/
theorem lintegral_eNorm_mul_eLpNorm_sub_le {G : Type*} [NormedAddCommGroup G] {k : E → G}
    {s : Set E} (hs : MeasurableSet s) (hks : Function.support k ⊆ s) {c : ℝ}
    (hkc : ∀ y, ‖k y‖ ≤ c) (f : Lp F p mu) :
    ∫⁻ y, ‖k y‖ₑ * eLpNorm (fun x ↦ f (x + y) - f x) p mu ∂mu ≤
      ENNReal.ofReal c * ∫⁻ h in s, ‖translateLp mu p h f - f‖ₑ ∂mu := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hs]
  refine lintegral_mono fun y ↦ ?_
  rw [← enorm_translateLp_sub]
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, ← ofReal_norm]
    gcongr
    exact hkc y
  · rw [indicator_of_notMem hy, Function.notMem_support.1 fun h ↦ hy (hks h), eNorm_zero,
      zero_mul]

/-- **Change of variables for a translated `Lᵖ` class**: pairing the translate of `f` by `h` with
a weight `g` is pairing `f` with the weight translated by `-h`,
`∫ g x (f (x + h)) = ∫ g (x - h) (f x)`. -/
theorem integral_translateLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E → F → G) (h : E) (f : Lp F p mu) :
    ∫ x, g x (translateLp mu p h f x) ∂mu = ∫ x, g (x - h) (f x) ∂mu := by
  calc ∫ x, g x (translateLp mu p h f x) ∂mu = ∫ x, (fun y ↦ g (y - h) (f y)) (x + h) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_translateLp (mu := mu) h f] with x hx
        simp [hx]
    _ = ∫ x, g (x - h) (f x) ∂mu :=
        integral_add_right_eq_self (μ := mu) (fun y ↦ g (y - h) (f y)) h

end LpTranslation

/-- The integral of the translation increments `‖f(· + h) - f‖ₚ` of `f ∈ Lᵖ` over the ball
`B(0, t)` is `μ(B(0, t)) = t ^ d μ(B(0, 1))` times their average, where `d` is the dimension. -/
theorem toReal_setLIntegral_eNorm_translateLp_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp F p mu) {t : ℝ} (ht : 0 < t) :
    (∫⁻ h in Metric.ball (0 : E) t, ‖translateLp mu p h f - f‖ₑ ∂mu).toReal =
      t ^ Module.finrank ℝ E * mu.real (Metric.ball (0 : E) 1) *
        ⨍ h in Metric.ball (0 : E) t, ‖translateLp mu p h f - f‖ ∂mu := by
  have hτ : Continuous fun h : E ↦ translateLp mu p h f - f :=
    (continuous_translateLp hp f).sub continuous_const
  rw [← mu.addHaar_real_ball_of_pos 0 ht, ← smul_eq_mul,
    measure_smul_setAverage _ measure_ball_lt_top.ne,
    integral_norm_eq_lintegral_eNorm hτ.aestronglyMeasurable]

end Measure

namespace MemLp

/-- The translate of the `Lᵖ` class of `f` by `h` is almost everywhere `f (· + h)`. -/
theorem coeFn_translateLp_toLp {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E}
    [mu.IsAddRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → F} (hf : MemLp f p mu) (h : E) :
    ⇑(mu.translateLp p h (hf.toLp f)) =ᵐ[mu] fun x ↦ f (x + h) :=
  (Measure.coeFn_translateLp h (hf.toLp f)).trans
    ((measurePreserving_add_right mu h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

section

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

/-- An `Lᵖ` function remains `Lᵖ` after translation on any set whose translate lies in the
original domain. This is the restricted-domain counterpart of precomposition by
`MeasureTheory.Measure.translateLp`. -/
theorem comp_add_right_restrict_of_mapsTo [TopologicalSpace F] [ContinuousENorm F]
    {Omega V : Set E} {h : E} {f : E → F}
    (hf : MemLp f p (mu.restrict Omega)) (hVO : MapsTo (· + h) V Omega) :
    MemLp (fun x => f (x + h)) p (mu.restrict V) :=
  (hf.comp_measurePreserving ((measurePreserving_add_right mu h).restrict_preimage_emb
    (measurableEmbedding_addRight h) Omega)).mono_measure
    (Measure.restrict_mono_set mu hVO.subset_preimage)

/-- Almost everywhere strong measurability survives translation on any set whose translate lies
in the original domain. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.comp_add_right_restrict_of_mapsTo
    [TopologicalSpace F] {Omega V : Set E} {h : E} {f : E → F}
    (hf : AEStronglyMeasurable f (mu.restrict Omega)) (hVO : MapsTo (· + h) V Omega) :
    AEStronglyMeasurable (fun x => f (x + h)) (mu.restrict V) :=
  (hf.comp_measurePreserving ((measurePreserving_add_right mu h).restrict_preimage_emb
    (measurableEmbedding_addRight h) Omega)).mono_measure
    (Measure.restrict_mono_set mu hVO.subset_preimage)

/-- Almost everywhere equality survives translation on any set whose translate lies in the
original domain: if `f = g` almost everywhere on `Ω` and `V + h ⊆ Ω`, then `f (· + h) = g (· + h)`
almost everywhere on `V`. -/
theorem _root_.Filter.EventuallyEq.comp_add_right_restrict_of_mapsTo {Omega V : Set E} {h : E}
    {f g : E → F} (hfg : f =ᵐ[mu.restrict Omega] g) (hVO : MapsTo (· + h) V Omega) :
    (fun x => f (x + h)) =ᵐ[mu.restrict V] fun x => g (x + h) :=
  ae_restrict_of_ae_restrict_of_subset hVO.subset_preimage
    (((measurePreserving_add_right mu h).restrict_preimage_emb
      (measurableEmbedding_addRight h) Omega).quasiMeasurePreserving.ae_eq_comp hfg)

end

/-- If `f` is in `Lᵖ` on `[0, ∞)`, then so is its translate `u ↦ f(u - t₀) 1_{u ≥ t₀}`, for any
real `t₀`. -/
theorem restrict_Ici_indicator_comp_sub {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] {p : ℝ≥0∞} {f : ℝ → F}
    (hf : MemLp f p (volume.restrict (Ici 0))) (t₀ : ℝ) :
    MemLp ((Ici t₀).indicator fun u ↦ f (u - t₀)) p (volume.restrict (Ici 0)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ici]
  simp only [sub_eq_add_neg]
  exact hf.comp_add_right_restrict_of_mapsTo fun u hu ↦ by simpa using hu.1

variable {E F : Type*} [AddZeroClass E] [MeasurableSpace E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

/-- A set of finite measure moves continuously in measure under translation: the measure of the
symmetric difference of `s` and its translate by `h` tends to zero as `h → 0`. -/
theorem _root_.MeasureTheory.tendsto_measure_preimage_add_right_symmDiff_nhds_zero
    [TopologicalSpace E] [ContinuousAdd E] [BorelSpace E] [R1Space E]
    [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] {s : Set E}
    (hs : NullMeasurableSet s mu) (hμs : mu s ≠ ∞) :
    Filter.Tendsto (fun h : E ↦ mu (((fun x ↦ x + h) ⁻¹' s) ∆ s)) (nhds 0) (nhds 0) := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  simpa [T] using tendsto_measure_symmDiff_preimage_nhds_zero (hT.tendsto 0)
    (Filter.Eventually.of_forall fun h ↦ measurePreserving_add_right mu h)
    (measurePreserving_add_right mu 0) hs hμs

/-- Translation increments of the indicator of a set of finite measure tend to zero in `Lᵖ` as the
translation tends to zero, for every `p < ∞`: the increment is supported on the symmetric
difference of the set and its translate. -/
theorem _root_.MeasureTheory.tendsto_eLpNorm_indicator_const_comp_add_sub [TopologicalSpace E]
    [ContinuousAdd E] [BorelSpace E] [R1Space E] [mu.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure mu] [NormedAddCommGroup F] (hp' : p ≠ ∞) {s : Set E}
    (hs : MeasurableSet s) (hμs : mu s ≠ ∞) (c : F) :
    Filter.Tendsto (fun h : E ↦ eLpNorm (fun x ↦ s.indicator (fun _ ↦ c) (x + h) -
      s.indicator (fun _ ↦ c) x) p mu) (nhds 0) (nhds 0) := by
  have hmeas : AEStronglyMeasurable (s.indicator fun _ ↦ c) mu :=
    (memLp_indicator_const p hs.nullMeasurableSet c (Or.inr hμs)).aestronglyMeasurable
  have hinc (h : E) : AEStronglyMeasurable
      (fun x ↦ s.indicator (fun _ ↦ c) (x + h) - s.indicator (fun _ ↦ c) x) mu :=
    (hmeas.comp_measurePreserving (measurePreserving_add_right mu h)).sub hmeas
  rcases eq_or_ne p 0 with rfl | hp0
  · exact tendsto_const_nhds.congr fun h ↦ (eLpNorm_exponent_zero (hinc h)).symm
  have hsd := tendsto_measure_preimage_add_right_symmDiff_nhds_zero hs.nullMeasurableSet hμs
  have hlim : Filter.Tendsto (fun h ↦ ‖c‖ₑ * mu (((fun x ↦ x + h) ⁻¹' s) ∆ s) ^ (1 / p.toReal))
      (nhds 0) (nhds 0) := by
    have hr : 0 < 1 / p.toReal := one_div_pos.2 (ENNReal.toReal_pos hp0 hp')
    have := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (hsd.ennrpow_const (1 / p.toReal))
      (Or.inr ENNReal.coe_ne_top)
    rwa [ENNReal.zero_rpow_of_pos hr, mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun h ↦ (eLpNorm_mono (hinc h) fun x ↦ ?_).trans (eLpNorm_indicator_const_le c p
      ((measurable_add_const h hs).symmDiff hs).nullMeasurableSet)
  by_cases h₁ : x + h ∈ s <;> by_cases h₂ : x ∈ s <;>
    simp [Set.indicator, Set.mem_symmDiff, h₁, h₂]

/-- Translation increments of an `Lᵖ` function tend to zero as the translation tends to zero,
for every `p < ∞`, including the quasi-normed range `p < 1`. -/
theorem tendsto_eLpNorm_comp_add_sub [TopologicalSpace E] [ContinuousAdd E] [BorelSpace E]
    [R1Space E] [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] [NormedAddCommGroup F]
    {u : E → F} (hu : MemLp u p mu) (hp' : p ≠ ∞) :
    Filter.Tendsto (fun h : E ↦ eLpNorm (fun x ↦ u (x + h) - u x) p mu) (nhds 0) (nhds 0) := by
  -- The property to propagate from indicators to all of `Lᵖ` by density.
  let P : (E → F) → Prop := fun g ↦ MemLp g p mu ∧
    Filter.Tendsto (fun h : E ↦ eLpNorm (fun x ↦ g (x + h) - g x) p mu) (nhds 0) (nhds 0)
  have hadd (f g : E → F) (hf : P f) (hg : P g) : P (f + g) := by
    refine ⟨hf.1.add hg.1, ?_⟩
    have hlim := ENNReal.Tendsto.const_mul (hf.2.add hg.2) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    rw [add_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun h ↦ le_of_eq_of_le (congrArg (eLpNorm · p mu) (funext fun x ↦ ?_)) (eLpNorm_add_le' p)
    simp only [Pi.add_apply]
    abel
  -- Density: approximate `u` by `g` with `P g`, and split the increment of `u` into the
  -- translate of `u - g`, the increment of `g`, and `g - u`.
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η₁, hη₁, H₁⟩ := exists_Lp_half F mu p hε.ne'
  obtain ⟨η₂, hη₂, H₂⟩ := exists_Lp_half F mu p hη₁.ne'
  obtain ⟨g, hug, hg⟩ := hu.induction_dense hp' P (fun c s hs hμs δ _ ↦
    ⟨_, by simp, memLp_indicator_const p hs.nullMeasurableSet c (Or.inr hμs.ne),
      tendsto_eLpNorm_indicator_const_comp_add_sub hp' hs hμs.ne c⟩) hadd (lt_min hη₁ hη₂).ne'
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hg.2) η₂ hη₂] with h hh
  have hshift : eLpNorm (fun x ↦ (u - g) (x + h)) p mu = eLpNorm (u - g) p mu :=
    eLpNorm_comp_measurePreserving (hu.sub hg.1).aestronglyMeasurable
      (measurePreserving_add_right mu h)
  have hgu : eLpNorm (g - u) p mu ≤ η₂ := by
    rw [eLpNorm_sub_comm]
    exact hug.trans (min_le_right _ _)
  refine le_of_eq_of_le (congrArg (eLpNorm · p mu) (funext fun x ↦ ?_))
    (H₁ _ _ (hshift.trans_le (hug.trans (min_le_left _ _))) (H₂ _ _ hh hgu).le).le
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

section Escape

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd E] {mu : Measure E} [mu.IsAddRightInvariant] [NormedAddCommGroup F]
  {p : ℝ≥0∞} {ι : Type*} {l : Filter ι} {f : E → F} {h : ι → E}

/-- **Translates escaping to infinity vanish locally.** If `‖h i‖ → ∞` and `f ∈ Lᵖ` with
`p < ∞`, the `Lᵖ` seminorm of the translate `f (· + h i)` over a fixed ball tends to zero. -/
theorem tendsto_eLpNorm_comp_add_restrict_closedBall [l.IsCountablyGenerated] (hf : MemLp f p mu)
    (hp : p ≠ ∞) (hh : Filter.Tendsto (fun i ↦ ‖h i‖) l Filter.atTop) (R : ℝ) :
    Filter.Tendsto (fun i ↦ eLpNorm (fun x ↦ f (x + h i)) p (mu.restrict (Metric.closedBall 0 R)))
      l (nhds 0) := by
  -- Over `closedBall 0 R` the translate by `h i` is `f` itself over `closedBall (h i) R`.
  have hcov (i : ι) : eLpNorm (fun x ↦ f (x + h i)) p (mu.restrict (Metric.closedBall 0 R)) =
      eLpNorm f p (mu.restrict (Metric.closedBall (h i) R)) := by
    have hpre : (· + h i) ⁻¹' Metric.closedBall (h i) R = Metric.closedBall 0 R := by
      ext x
      simp [dist_eq_norm]
    have hmp := (measurePreserving_add_right mu (h i)).restrict_preimage_emb
      (measurableEmbedding_addRight (h i)) (Metric.closedBall (h i) R)
    rw [hpre] at hmp
    exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable.restrict hmp
  simp only [hcov]
  -- Each point eventually leaves the escaping balls, so dominated convergence applies.
  have hout (y : E) : ∀ᶠ i in l, y ∉ Metric.closedBall (h i) R := by
    filter_upwards [hh.eventually_gt_atTop (‖y‖ + R)] with i hi hy
    have hy' : ‖y - h i‖ ≤ R := mem_closedBall_iff_norm.1 hy
    have := norm_sub_norm_le (h i) y
    rw [norm_sub_rev] at hy'
    linarith
  have H := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := mu) (l := l) (C := 1) hp
    (f := fun i ↦ (Metric.closedBall (h i) R).indicator f) (g := 0)
    (Filter.Eventually.of_forall fun i ↦
      hf.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
    hf
    (Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul]
      exact eNorm_indicator_le_eNorm_self _ x)
    (Filter.Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' <|
      (hout y).mono fun i hi ↦ (Set.indicator_of_notMem hi f).symm)
  simpa only [sub_zero, eLpNorm_indicator_eq_eLpNorm_restrict
    measurableSet_closedBall.nullMeasurableSet] using H

/-- **Translates escaping to infinity have no `Lᵖ` limit.** If `‖h i‖ → ∞`, `0 < p < ∞` and the
translates `f (· + h i)` of `f ∈ Lᵖ` converge in `Lᵖ` to some `g`, then `f = 0` almost
everywhere. -/
theorem ae_eq_zero_of_tendsto_eLpNorm_comp_add_sub [l.NeBot] [l.IsCountablyGenerated] {g : E → F}
    (hf : MemLp f p mu) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hh : Filter.Tendsto (fun i ↦ ‖h i‖) l Filter.atTop)
    (hg : Filter.Tendsto (fun i ↦ eLpNorm (fun x ↦ f (x + h i) - g x) p mu) l (nhds 0)) :
    f =ᵐ[mu] 0 := by
  -- On each ball the translates tend both to `0` and to `g`.
  have hball (R : ℝ) : g =ᵐ[mu.restrict (Metric.closedBall 0 R)] 0 :=
    (ae_eq_of_tendsto_eLpNorm_sub hp0 Measure.restrict_le_self
      (w := fun i x ↦ f (x + h i)) (f := 0)
      (by simpa only [sub_zero] using tendsto_eLpNorm_comp_add_restrict_closedBall hf hp hh R)
      hg).symm
  have hg0 : g =ᵐ[mu] 0 := by
    rw [← Measure.restrict_univ (μ := mu), ← Metric.iUnion_closedBall_nat (0 : E),
      Filter.EventuallyEq, ae_restrict_iUnion_iff]
    exact fun n ↦ hball n
  -- The translates all have the norm of `f`, and they tend to `g = 0`.
  have hnorm (i : ι) : eLpNorm f p mu = eLpNorm (fun x ↦ f (x + h i) - g x) p mu := by
    rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (measurePreserving_add_right mu (h i))]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hg0] with x hx
    simp [hx]
  rw [← eLpNorm_eq_zero_iff hp0]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hnorm) hg

end Escape

end MemLp

/-- The `Lᵖ` seminorm is invariant under translation for a right-invariant measure:
`‖f (· + h)‖_p = ‖f‖_p`, for every function `f` and every exponent `p`. -/
theorem eLpNorm_comp_add_right {E ε : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {mu : Measure E} [mu.IsAddRightInvariant] [TopologicalSpace ε] [ContinuousENorm ε]
    {p : ℝ≥0∞} (f : E → ε) (h : E) :
    eLpNorm (fun x ↦ f (x + h)) p mu = eLpNorm f p mu := by
  have hmap := (measurableEmbedding_addRight h).eLpNorm_map_measure (g := f) (p := p) (μ := mu)
  rw [(measurePreserving_add_right mu h).map_eq] at hmap
  exact hmap.symm

/-- For a right-invariant measure, translation preserves the `Lᵖ` seminorm on a set: the seminorm
of `f (· + h)` on the preimage of `t` is that of `f` on `t`. -/
theorem eLpNorm_comp_add_right_restrict_preimage {E ε : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] {mu : Measure E} [mu.IsAddRightInvariant] [TopologicalSpace ε]
    [ContinuousENorm ε] {p : ℝ≥0∞} (f : E → ε) (h : E) (t : Set E) :
    eLpNorm (fun x ↦ f (x + h)) p (mu.restrict ((· + h) ⁻¹' t)) = eLpNorm f p (mu.restrict t) := by
  have hmap := (measurableEmbedding_addRight h).eLpNorm_map_measure (g := f) (p := p)
    (μ := mu.restrict ((· + h) ⁻¹' t))
  rw [((measurePreserving_add_right mu h).restrict_preimage_emb
    (measurableEmbedding_addRight h) t).map_eq] at hmap
  exact hmap.symm

/-- The `Lᵖ` seminorm is invariant under translation for a right-invariant measure:
`‖f (· - h)‖_p = ‖f‖_p`, for every function `f` and every exponent `p`. -/
theorem eLpNorm_comp_sub_right {E ε : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {mu : Measure E} [mu.IsAddRightInvariant] [TopologicalSpace ε] [ContinuousENorm ε]
    {p : ℝ≥0∞} (f : E → ε) (h : E) :
    eLpNorm (fun x ↦ f (x - h)) p mu = eLpNorm f p mu := by
  simpa only [sub_eq_add_neg] using eLpNorm_comp_add_right f (-h)

/-- Translation of an `Lᵖ` class preserves its `Lᵠ` seminorm for every exponent `q`:
`‖f (· + h)‖_q = ‖f‖_q`. -/
@[simp]
theorem Measure.eLpNorm_translateLp {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E}
    [mu.IsAddRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : E) (f : Lp F p mu) (q : ℝ≥0∞) :
    eLpNorm (mu.translateLp p h f) q mu = eLpNorm f q mu := by
  rw [eLpNorm_congr_ae (coeFn_translateLp h f), Function.comp_def, eLpNorm_comp_add_right]

/-- A translation increment is at most twice the function: `‖u(· + h) - u‖_p ≤ 2 ‖u‖_p` for
`1 ≤ p` and a right-invariant measure. -/
theorem eLpNorm_comp_add_sub_le_two_mul {E F : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd E] {mu : Measure E} [mu.IsAddRightInvariant] [NormedAddCommGroup F]
    {p : ℝ≥0∞} {u : E → F} (hu : AEStronglyMeasurable u mu) (hp : 1 ≤ p) (h : E) :
    eLpNorm (fun x => u (x + h) - u x) p mu ≤ 2 * eLpNorm u p mu := by
  have htr : eLpNorm (fun x => u (x + h)) p mu = eLpNorm u p mu :=
    eLpNorm_comp_measurePreserving hu (measurePreserving_add_right mu h)
  calc eLpNorm (fun x => u (x + h) - u x) p mu
      ≤ eLpNorm (fun x => u (x + h)) p mu + eLpNorm u p mu := eLpNorm_sub_le hp
    _ = 2 * eLpNorm u p mu := by rw [htr, two_mul]

/-- The translation increments of a `K`-Lipschitz function are controlled by the measure of its
support: `‖f (· + h) - f‖_p ≤ (2 μ(tsupport f))^(1/p) K ‖h‖` for a right-invariant measure and
every exponent `p`. The increment vanishes off `tsupport f ∪ (tsupport f - h)`. -/
theorem _root_.LipschitzWith.eLpNorm_comp_add_sub_le {E F : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddRightInvariant] [NormedAddCommGroup F] {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (h : E) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (x + h) - f x) p mu ≤
      (2 * mu (tsupport f)) ^ p.toReal⁻¹ * ENNReal.ofReal (K * ‖h‖) := by
  refine (eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero (s := tsupport f ∪ (· + h) ⁻¹' tsupport f)
    (f := fun x => f (x + h) - f x) (C := K * ‖h‖)
    ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx => ?_) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · simp only [mem_union, mem_preimage, not_or] at hx
    simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
  · simpa [dist_eq_norm] using hf.dist_le_mul (x + h) x
  · gcongr
    calc mu (tsupport f ∪ (· + h) ⁻¹' tsupport f)
        ≤ mu (tsupport f) + mu ((· + h) ⁻¹' tsupport f) := measure_union_le _ _
      _ = 2 * mu (tsupport f) := by rw [measure_preimage_add_right, two_mul]

/-- The difference quotients of a `K`-Lipschitz function in a direction `v` are bounded in every
`Lᵖ` by the measure of its support: for `t ≠ 0`,
`‖t⁻¹ • (f (· + t • v) - f)‖_p ≤ (2 μ(tsupport f))^(1/p) K ‖v‖`, for a right-invariant measure. -/
theorem _root_.LipschitzWith.eLpNorm_inv_smul_comp_add_smul_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {mu : Measure E} [mu.IsAddRightInvariant] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (v : E) (p : ℝ≥0∞)
    {t : ℝ} (ht : t ≠ 0) :
    eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p mu ≤
      (2 * mu (tsupport f)) ^ p.toReal⁻¹ * ENNReal.ofReal (K * ‖v‖) := by
  rw [← Pi.smul_def, eLpNorm_const_smul]
  calc ‖t⁻¹‖ₑ * eLpNorm (fun x => f (x + t • v) - f x) p mu
      ≤ ‖t⁻¹‖ₑ * ((2 * mu (tsupport f)) ^ p.toReal⁻¹ * ENNReal.ofReal (K * ‖t • v‖)) := by
        gcongr
        exact hf.eLpNorm_comp_add_sub_le _ p
    _ = (2 * mu (tsupport f)) ^ p.toReal⁻¹ * ENNReal.ofReal (K * ‖v‖) := by
        have ht' : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
        rw [mul_left_comm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_smul, norm_inv]
        congr 2
        field_simp

/-- Translation is continuous in the `L¹` distance from a fixed translate. -/
theorem Integrable.continuous_integral_norm_translate_sub
    {G E : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] {μ : Measure G} [μ.IsAddRightInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {k : G → E} (hk : Integrable k μ) (b : G) :
    Continuous (fun c : G ↦ ∫ z : G, ‖k (z - c) - k (z - b)‖ ∂μ) := by
  let f : G → Lp E 1 μ := fun c ↦
    Lp.compMeasurePreserving (· + -c) (measurePreserving_add_right μ (-c)) (hk.toL1 k)
  have hf : Continuous f :=
    (Lp.continuous_compMeasurePreserving_add_right (by simp) (hk.toL1 k)).comp continuous_neg
  have hae (c : G) : f c =ᵐ[μ] fun z ↦ k (z - c) := by
    simpa only [f, sub_eq_add_neg, Function.comp_def] using
      (Lp.coeFn_compMeasurePreserving (hk.toL1 k) (measurePreserving_add_right μ (-c))).trans
        ((measurePreserving_add_right μ (-c)).quasiMeasurePreserving.ae_eq_comp hk.coeFn_toL1)
  have heq (c : G) : ‖f c - f b‖ = ∫ z : G, ‖k (z - c) - k (z - b)‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae
      (((Lp.coeFn_sub (f c) (f b)).trans ((hae c).sub (hae b))).fun_comp (fun x : E ↦ ‖x‖))
  exact ((hf.sub continuous_const).norm).congr heq

/-- Convergent shifts of an integrable function converge in `L¹`. -/
theorem Integrable.tendsto_integral_norm_translate_sub
    {G E α : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] {μ : Measure G} [μ.IsAddRightInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {k : G → E} (hk : Integrable k μ) {c : α → G} {b : G} {l : Filter α}
    (hc : Filter.Tendsto c l (nhds b)) :
    Filter.Tendsto (fun a ↦ ∫ z : G, ‖k (z - c a) - k (z - b)‖ ∂μ) l (nhds 0) := by
  simpa only [Function.comp_def, sub_self, norm_zero, integral_zero] using
    (hk.continuous_integral_norm_translate_sub b).continuousAt.tendsto.comp hc

open Filter Topology in
/-- **Dominated convergence with translated bounds.** Let `k` be integrable for a right-invariant
measure `μ` and let `c i → b` along a countably generated filter. Suppose that
`‖f i x‖ ≤ k (x - c i)` and `‖g x‖ ≤ k (x - b)` for almost every `x ∈ s`, that `f i → g` almost
everywhere on `s`, and that `k` is continuous at `x - b` for almost every `x ∈ s`. Then `f i → g`
in `L¹(s)`.

The bounds move with `i`, so dominated convergence does not apply directly; but the translates
`k (· - c i)` converge to `k (· - b)` both in `L¹` and almost everywhere on `s`, which is enough
(`MeasureTheory.tendsto_integral_norm_of_norm_le_of_tendsto_integral`). A typical `k` is a
locally integrable kernel with a singularity at `0`, cut off outside a large ball, and `f i` a
kernel with its pole at `c i`. -/
theorem Integrable.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub
    {G E ι : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] {μ : Measure G}
    [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {k : G → ℝ} (hk : Integrable k μ) {s : Set G} {l : Filter ι} [l.IsCountablyGenerated]
    {c : ι → G} {b : G} (hc : Tendsto c l (𝓝 b))
    (hkc : ∀ᵐ x ∂μ.restrict s, ContinuousAt k (x - b)) {f : ι → G → E} {g : G → E}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) (μ.restrict s))
    (hg : AEStronglyMeasurable g (μ.restrict s))
    (hfk : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict s, ‖f i x‖ ≤ k (x - c i))
    (hgk : ∀ᵐ x ∂μ.restrict s, ‖g x‖ ≤ k (x - b))
    (hfg : ∀ᵐ x ∂μ.restrict s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x in s, ‖f i x - g x‖ ∂μ) l (𝓝 0) := by
  have hkt (a : G) : Integrable (fun x ↦ k (x - a)) (μ.restrict s) :=
    (hk.comp_sub_right a).restrict
  -- The translated bounds converge in `L¹(μ)`, hence their integrals over `s` converge.
  have hint : Tendsto (fun i ↦ ∫ x in s, k (x - c i) ∂μ) l (𝓝 (∫ x in s, k (x - b) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hk.tendsto_integral_norm_translate_sub hc)
    rw [← integral_sub (hkt (c i)) (hkt b)]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_le_integral (((hk.comp_sub_right _).sub (hk.comp_sub_right b)).norm)
      (.of_forall fun _ ↦ norm_nonneg _)
  refine tendsto_integral_norm_of_norm_le_of_tendsto_integral
    (g := fun i x ↦ k (x - c i) + k (x - b)) (G := fun x ↦ k (x - b) + k (x - b))
    (hf.mono fun i hi ↦ hi.sub hg) (.of_forall fun i ↦ (hkt (c i)).add (hkt b))
    ((hkt b).add (hkt b)) (hfk.mono fun i hi ↦ ?_) (hfg.mono fun x hx ↦ ?_)
    (hkc.mono fun x hx ↦ ?_) ?_
  · filter_upwards [hi, hgk] with x hx hgx
    exact (norm_sub_le _ _).trans (add_le_add hx hgx)
  · simpa using hx.sub_const (g x)
  · exact (hx.tendsto.comp (tendsto_const_nhds.sub hc)).add_const _
  · simp_rw [integral_add (hkt _) (hkt b)]
    exact hint.add_const _

/-- For `p < ∞`, weighting the translates `f(· - y)` of an `Lᵖ` function by an integrable kernel
gives a Bochner-integrable `Lᵖ`-valued function of `y`. The kernel may take values in any normed
field acting on `F`, for instance `ℝ` or `ℂ`. The integrating measure may differ from the
translation-invariant measure defining the `Lᵖ` space. -/
theorem _root_.TauCeti.integrable_smul_translateLp {G F 𝕜 : Type*} [AddGroup G]
    [TopologicalSpace G] [ContinuousAdd G] [ContinuousNeg G] [R1Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedField 𝕜] [NormedSpace 𝕜 F] {μ : Measure G} [μ.IsAddRightInvariant]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {ν : Measure G} {k : G → 𝕜} (hk : Integrable k ν) (f : Lp F p μ) :
    Integrable (fun y ↦ k y • μ.translateLp p (-y) f) ν :=
  hk.smul_of_top_left <| memLp_top_of_bound
    ((Measure.continuous_translateLp hp f).comp continuous_neg).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)

end MeasureTheory

namespace TauCeti

open Finset in
/-- **A sum of translates** is controlled by its number of terms and its number of distinct shifts:
`‖∑_{i ∈ s} g(· + v i)‖_p ≤ N ^ (1/p - 1)₊ #s ‖g‖_p` with `N = #(s.image v)`, for a
translation-invariant measure. Translates with equal shifts add up without loss, and the
`ρ`-triangle inequality, `ρ = min 1 p`, over the `N` distinct shifts costs the factor
`N ^ (1/p - 1)₊`, which is `1` for `1 ≤ p`. -/
theorem eLpNorm_sum_comp_add_le {G F : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    [NormedAddCommGroup F] {μ : Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞} [DecidableEq G]
    {ι : Type*} (g : G → F) (s : Finset ι) (v : ι → G) :
    eLpNorm (∑ i ∈ s, fun x ↦ g (x + v i)) p μ ≤
      (#(s.image v) : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * #s * eLpNorm g p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · by_cases hg : AEStronglyMeasurable g μ
    · rw [eLpNorm_exponent_zero (Finset.aestronglyMeasurable_sum (f := fun i x ↦ g (x + v i)) _
        fun i _ ↦ hg.comp_measurePreserving (measurePreserving_add_right μ (v i)))]
      exact bot_le
    · rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · simp [eLpNorm_of_not_aestronglyMeasurable hg, hs.ne_empty]
  set ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  have hρ1 : ρ ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left 1 p)
  -- The multiplicities `n w` of the shifts `w` satisfy `∑ n w ^ ρ ≤ (N ^ (1/ρ - 1) ∑ n w) ^ ρ`,
  -- and they add up to `#s`.
  have hcount : ∑ w ∈ s.image v, (#{i ∈ s | v i = w} : ℝ≥0∞) ^ ρ ≤
      ((#(s.image v) : ℝ≥0∞) ^ (ρ⁻¹ - 1) * #s) ^ ρ := by
    have h := ENNReal.sum_rpow_le_rpow_card_rpow_mul_sum (s.image v)
      (fun w ↦ (#{i ∈ s | v i = w} : ℝ≥0∞)) hρ hρ1
    rwa [← Nat.cast_sum, ← card_eq_sum_card_image] at h
  rw [← ENNReal.toReal_min_one_inv_sub_one hp, ← ENNReal.rpow_le_rpow_iff hρ,
    sum_comp (fun w x ↦ g (x + w)) v]
  calc eLpNorm (∑ w ∈ s.image v, #{i ∈ s | v i = w} • fun x ↦ g (x + w)) p μ ^ ρ
      ≤ ∑ w ∈ s.image v, eLpNorm (#{i ∈ s | v i = w} • fun x ↦ g (x + w)) p μ ^ ρ :=
        eLpNorm_sum_rpow_min_le hp _ _
    _ ≤ ∑ w ∈ s.image v, (#{i ∈ s | v i = w} : ℝ≥0∞) ^ ρ * eLpNorm g p μ ^ ρ := by
        gcongr with w
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ.le, ← eLpNorm_comp_add_right g w]
        gcongr
        exact eLpNorm_nsmul_le _ _
    _ ≤ ((#(s.image v) : ℝ≥0∞) ^ (ρ⁻¹ - 1) * #s) ^ ρ * eLpNorm g p μ ^ ρ := by
        rw [← sum_mul]
        gcongr
    _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ hρ.le).symm

open Finset in
/-- For a right-translation-invariant measure, the sum over `i : Fin r → Fin m` satisfies
`‖∑ᵢ g(· + (∑ⱼ iⱼ) • h)‖_p ≤ (r (m - 1) + 1)^e m^r ‖g‖_p`,
where `e = (p⁻¹ - 1).toReal` equals `(1/p - 1)₊` for `p > 0`. The `m ^ r` terms use at most
`r * (m - 1) + 1` distinct shifts. This also applies to differences extended by zero. -/
theorem eLpNorm_sum_comp_add_sum_nsmul_le {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddRightInvariant] (g : G → F) (h : G) (m r : ℕ) :
    eLpNorm (∑ i : Fin r → Fin m, fun x ↦ g (x + (∑ j, (i j : ℕ)) • h)) p μ ≤
      ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * m ^ r * eLpNorm g p μ := by
  classical
  -- The shifts are the multiples `k • h` with `k ≤ r (m - 1)`.
  have hcard : #((univ : Finset (Fin r → Fin m)).image
      fun i ↦ (∑ j, (i j : ℕ)) • h) ≤ r * (m - 1) + 1 := by
    have hsub : (univ : Finset (Fin r → Fin m)).image (fun i ↦ (∑ j, (i j : ℕ)) • h) ⊆
        (Finset.range (r * (m - 1) + 1)).image fun k ↦ k • h := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      refine Finset.mem_image_of_mem (· • h) (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      calc ∑ j, (i j : ℕ) ≤ ∑ _j : Fin r, (m - 1) :=
            sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (i j).isLt
        _ = r * (m - 1) := by simp
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  refine (eLpNorm_sum_comp_add_le _ _ _).trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  -- the number of distinct shifts is compared by `hcard`, which `gcongr` uses as an assumption
  gcongr

end TauCeti

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}

/-- **The powered segment estimate in the direction of the increment.** For a `C¹` function and
`r ≥ 1`, the `r`-th power of `‖u(x + h) - u(x)‖` is bounded by the integral along `[x, x + h]`
of the `r`-th power of the directional derivative `Du · h`. -/
theorem ContDiff.enorm_sub_rpow_le_lintegral_fderiv_apply (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 1 ≤ r) (x h : E) :
    ‖u (x + h) - u x‖ₑ ^ r ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ ^ r := by
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have huniv : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have hsegment := TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply x h
    (fun t _ => (hu.differentiable one_ne_zero) (x + t • h))
  -- Jensen's inequality costs no measure factor because `Icc 0 1` has volume one.
  calc ‖u (x + h) - u x‖ₑ ^ r
      ≤ (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ) ^ r :=
        ENNReal.rpow_le_rpow hsegment hr0.le
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ ^ r := by
        simpa [huniv] using TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
          (μ := volume.restrict (Icc (0 : ℝ) 1)) (u := fun t : ℝ => ‖fderiv ℝ u (x + t • h) h‖ₑ) hr

end Calculus

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [SFinite mu] [mu.IsAddRightInvariant]
  {u : E → F}

/-- **The local translation estimate in `∫⁻` form**: for a `C¹` function and `1 ≤ r`, if every
segment `[x, x + h]` starting in `K` lies in the measurable set `T`, then

`∫_K ‖u(x + h) - u(x)‖ ^ r dx ≤ ∫_T ‖Du(x) h‖ ^ r dx`.

Only the directional derivative `Du · h` enters, and only on `T`. -/
theorem ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le (hu : ContDiff ℝ 1 u) {r : ℝ}
    (hr : 1 ≤ r) (h : E) {K T : Set E} (hT : MeasurableSet T)
    (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ T) :
    ∫⁻ x in K, ‖u (x + h) - u x‖ₑ ^ r ∂mu ≤ ∫⁻ x in T, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
  -- Cut the derivative off to `T` before exchanging the integrals over `x` and the segment.
  set g : E → ℝ≥0∞ := T.indicator fun y => ‖fderiv ℝ u y h‖ₑ ^ r
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const.comp (((hu.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).eNorm)).measurable.indicator hT
  have hjoint : Measurable fun z : E × ℝ => g (z.1 + z.2 • h) :=
    hg.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 + z.2 • h).measurable
  calc ∫⁻ x in K, ‖u (x + h) - u x‖ₑ ^ r ∂mu
      ≤ ∫⁻ x in K, (∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h)) ∂mu := by
        refine setLIntegral_mono hjoint.lintegral_prod_right' fun x hx => ?_
        refine (hu.enorm_sub_rpow_le_lintegral_fderiv_apply hr x h).trans
          (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
        simp [g, indicator_of_mem (hKT x hx t ht)]
    _ ≤ ∫⁻ x, (∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h)) ∂mu := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Icc (0 : ℝ) 1, (∫⁻ x, g (x + t • h) ∂mu) :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ x in T, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
        rw [setLIntegral_congr_fun measurableSet_Icc fun t _ =>
          lintegral_add_right_eq_self g (t • h), lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Icc, lintegral_indicator hT]
        simp

/-- **The translation estimate in `∫⁻` form**: for a `C¹` function and `1 ≤ r`,
`∫ ‖u(x + h) - u(x)‖ ^ r dx ≤ ‖h‖ ^ r ∫ ‖Du‖ ^ r`. -/
theorem ContDiff.lintegral_enorm_comp_add_sub_rpow_le (hu : ContDiff ℝ 1 u) {r : ℝ} (hr : 1 ≤ r)
    (h : E) :
    ∫⁻ x, ‖u (x + h) - u x‖ₑ ^ r ∂mu ≤ ‖h‖ₑ ^ r * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ r ∂mu := by
  have hr0 : (0 : ℝ) ≤ r := zero_le_one.trans hr
  calc ∫⁻ x, ‖u (x + h) - u x‖ₑ ^ r ∂mu
      ≤ ∫⁻ x, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
        simpa only [Measure.restrict_univ] using
          hu.setLIntegral_enorm_comp_add_sub_rpow_le (mu := mu) (K := univ) hr h
            MeasurableSet.univ fun _ _ _ _ => mem_univ _
    _ ≤ ∫⁻ x, (‖fderiv ℝ u x‖ₑ * ‖h‖ₑ) ^ r ∂mu := by
        gcongr with x
        exact ContinuousLinearMap.le_opENorm _ _
    _ = ‖h‖ₑ ^ r * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ r ∂mu := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0]
        rw [lintegral_mul_const' _ _ (by finiteness), mul_comm]

/-- **The translation estimate on a slice**: the increment of a `C¹` function on `WithLp p (G × E)`
under a translation by `h` of the second coordinate is, on the slice `{t} × E`, at most `‖h‖` times
its derivative there, in `Lʳ`. -/
theorem ContDiff.lintegral_enorm_toLp_add_sub_rpow_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : WithLp p (G × E) → F} (hu : ContDiff ℝ 1 u)
    (t : G) {r : ℝ} (hr : 1 ≤ r) (h : E) :
    ∫⁻ y, ‖u (WithLp.toLp p (t, y + h)) - u (WithLp.toLp p (t, y))‖ₑ ^ r ∂mu ≤
      ‖h‖ₑ ^ r * ∫⁻ y, ‖fderiv ℝ u (WithLp.toLp p (t, y))‖ₑ ^ r ∂mu := by
  have hg : ContDiff ℝ 1 (fun y : E ↦ u (WithLp.toLp p (t, y))) :=
    hu.comp (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  refine (hg.lintegral_enorm_comp_add_sub_rpow_le (mu := mu) hr h).trans ?_
  gcongr with y
  rw [eNorm_le_iff_norm_le]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  rw [TauCeti.fderiv_comp_toLp_snd (hu.differentiable one_ne_zero _)]
  simpa using (fderiv ℝ u (WithLp.toLp p (t, y))).le_opNorm (WithLp.toLp p (0, w))

/-- **The local `Lᵖ` translation estimate**: for a `C¹` function and `1 ≤ p ≤ ∞`, if every
segment `[x, x + h]` starting in `K` lies in the measurable set `T`, then

`‖u(· + h) - u‖_{Lᵖ(K)} ≤ ‖Du · h‖_{Lᵖ(T)}`.

Unlike `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`, the right-hand side sees only the
derivative in the direction `h`, and only on `T`: this is the form in which translation increments
of a function defined on a domain are controlled away from the boundary. -/
theorem ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply [SecondCountableTopology E]
    (hu : ContDiff ℝ 1 u) {p : ℝ≥0∞} (hp : 1 ≤ p) (h : E) {K T : Set E}
    (hT : MeasurableSet T) (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ T) :
    eLpNorm (fun x => u (x + h) - u x) p (mu.restrict K)
      ≤ eLpNorm (fun x => fderiv ℝ u x h) p (mu.restrict T) := by
  have hsub : Continuous fun x => u (x + h) - u x := by fun_prop
  have hfd : Continuous fun x => fderiv ℝ u x h :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  by_cases hp' : p = ∞
  · subst p
    rw [eLpNorm_exponent_top hsub.aestronglyMeasurable,
      eLpNorm_exponent_top hfd.aestronglyMeasurable]
    let C := eLpNormEssSup (fun x => fderiv ℝ u x h) (mu.restrict T)
    let g : E → ℝ≥0∞ := T.indicator fun x => ‖fderiv ℝ u x h‖ₑ
    have hg : Measurable g := hfd.eNorm.measurable.indicator hT
    have hgC : ∀ᵐ x ∂mu, g x ≤ C := by
      filter_upwards [(ae_restrict_iff' hT).1
        (ae_le_eLpNormEssSup (f := fun x => fderiv ℝ u x h))] with x hx
      by_cases hxT : x ∈ T
      · simpa only [g, indicator_of_mem hxT] using hx hxT
      · simp only [g, indicator_of_notMem hxT, zero_le]
    have hjoint : Measurable fun z : E × ℝ => g (z.1 + z.2 • h) :=
      hg.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 + z.2 • h).measurable
    -- Fubini transports the essential bound to almost every segment starting point.
    have hsegments : ∀ᵐ x ∂mu, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        g (x + t • h) ≤ C :=
      (Measure.ae_ae_comm (μ := mu) (ν := volume.restrict (Icc (0 : ℝ) 1))
        (p := fun x t => g (x + t • h) ≤ C)
        (measurableSet_le hjoint measurable_const)).2
        (Filter.Eventually.of_forall fun t =>
          (measurePreserving_add_right mu (t • h)).quasiMeasurePreserving.tendsto_ae.eventually hgC)
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    refine (ae_restrict_iff (measurableSet_le hsub.eNorm.measurable measurable_const)).2 ?_
    filter_upwards [hsegments] with x hx hxK
    calc ‖u (x + h) - u x‖ₑ
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ := by
          simpa only [ENNReal.rpow_one] using
            hu.enorm_sub_rpow_le_lintegral_fderiv_apply (r := 1) le_rfl x h
      _ = ∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h) :=
        setLIntegral_congr_fun measurableSet_Icc fun t ht =>
          (indicator_of_mem (hKT x hxK t ht) (fun y => ‖fderiv ℝ u y h‖ₑ)).symm
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, C := lintegral_mono_ae hx
      _ = C := by simp [Real.volume_Icc]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hsub.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfd.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (hu.setLIntegral_enorm_comp_add_sub_rpow_le hr h hT hKT)
      (by positivity)

/-- **The `Lᵖ` translation estimate**: a `C¹` function moves in `Lᵖ` at most linearly in the
translation, at the rate given by the `Lᵖ` seminorm of its derivative,

`‖u(· + h) - u‖_p ≤ ‖h‖ ‖Du‖_p`, `1 ≤ p ≤ ∞`.

No support, integrability or boundedness hypothesis is needed. For `h ≠ 0`, if `Du` is not in
`Lᵖ` the right-hand side is `∞` and the bound carries no information; at `h = 0` both sides are
`0`. -/
theorem ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv [SecondCountableTopology E]
    (hu : ContDiff ℝ 1 u) {p : ℝ≥0∞} (hp : 1 ≤ p) (h : E) :
    eLpNorm (fun x => u (x + h) - u x) p mu ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ u) p mu := by
  calc eLpNorm (fun x => u (x + h) - u x) p mu
      ≤ eLpNorm (fun x => fderiv ℝ u x h) p mu := by
        simpa only [Measure.restrict_univ] using
          hu.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply (mu := mu) (K := univ) hp h
            MeasurableSet.univ fun _ _ _ _ => mem_univ _
    _ ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ u) p mu :=
        TauCeti.eLpNorm_fderiv_apply_le (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable h p

/-- **Continuity of translation in `Lᵖ`** for a `C¹` function with `Lᵖ` derivative: the `Lᵖ`
distance between `u` and its translate tends to `0`. This is the qualitative corollary of
`ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`, which gives the linear modulus.

When `p < ∞` and `u` is itself in `Lᵖ`, this follows from
`MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub` without a derivative assumption. Here `u` need
not belong to `Lᵖ`, and `p = ∞` is allowed: an essentially bounded derivative gives a linear
modulus of translation continuity even though arbitrary `L∞` functions need not translate
continuously. -/
theorem ContDiff.tendsto_eLpNorm_comp_add_sub [SecondCountableTopology E] (hu : ContDiff ℝ 1 u)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : eLpNorm (fderiv ℝ u) p mu ≠ ∞) :
    Filter.Tendsto (fun h : E => eLpNorm (fun x => u (x + h) - u x) p mu) (nhds 0) (nhds 0) :=
  TauCeti.tendsto_nhds_zero_of_le_enorm_mul hfin <| .of_forall fun h =>
    hu.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv hp h

/-- **The second-order translation estimate**: the mixed second difference of a `C²` function is
controlled by its second derivative,

`‖u(· + h + k) - u(· + h) - (u(· + k) - u)‖_p ≤ ‖h‖ ‖k‖ ‖D²u‖_p`, `1 ≤ p ≤ ∞`.

As for `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`, no support, integrability or
boundedness hypothesis is needed. -/
theorem ContDiff.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv
    [SecondCountableTopology E] (hu : ContDiff ℝ 2 u) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h k : E) :
    eLpNorm (fun x => u (x + h + k) - u (x + h) - (u (x + k) - u x)) p mu ≤
      ‖h‖ₑ * ‖k‖ₑ * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu := by
  -- The mixed difference is the `h`-increment of the `k`-increment `x ↦ u (x + k) - u x`.
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hinc : ContDiff ℝ 1 fun x => u (x + k) - u x := by fun_prop
  have hd : fderiv ℝ (fun x => u (x + k) - u x) = fun x => fderiv ℝ u (x + k) - fderiv ℝ u x := by
    ext1 x
    rw [fderiv_fun_sub (by fun_prop) (hdiff x), fderiv_comp_add_right]
  calc eLpNorm (fun x => u (x + h + k) - u (x + h) - (u (x + k) - u x)) p mu
      ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ fun x => u (x + k) - u x) p mu :=
        hinc.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv hp h
    _ ≤ ‖h‖ₑ * (‖k‖ₑ * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu) := by
        rw [hd]
        gcongr
        exact (hu.fderiv_right (m := 1) (by norm_num)).eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv
          hp k
    _ = ‖h‖ₑ * ‖k‖ₑ * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu := (mul_assoc _ _ _).symm

omit [SFinite mu] [mu.IsAddRightInvariant] in
/-- **Difference quotients of a compactly supported `C¹` function converge in `Lᵖ`** to its
directional derivative: for a compactly supported `C¹` function `u`, every direction `v` and
every exponent `p`,

`‖t⁻¹ (u(· + t v) - u) - Du · v‖_p → 0` as `t → 0`.

The derivative of `u` is uniformly continuous, so the error tends to zero uniformly, and for
`|t| ≤ 1` it vanishes off a fixed compact set. -/
theorem HasCompactSupport.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv [ProperSpace E]
    [IsFiniteMeasureOnCompacts mu] (hu : HasCompactSupport u) (hu' : ContDiff ℝ 1 u) (v : E)
    {p : ℝ≥0∞} :
    Filter.Tendsto (fun t : ℝ => eLpNorm (fun x => t⁻¹ • (u (x + t • v) - u x) - fderiv ℝ u x v)
      p mu) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hd : Differentiable ℝ u := hu'.differentiable one_ne_zero
  have hunif := Metric.tendstoUniformly_iff.1 (hd.tendstoUniformly_inv_smul_comp_add_smul_sub
    ((hu.fderiv ℝ).uniformContinuous_of_continuous (hu'.continuous_fderiv one_ne_zero)) v)
  -- For `|t| ≤ 1` the error vanishes off the `‖v‖`-thickening of the support.
  set K := Metric.cthickening ‖v‖ (tsupport u)
  have hK : IsCompact K := hu.isCompact.cthickening
  have hvanish : ∀ x ∉ K, ∀ t : ℝ, |t| ≤ 1 → t⁻¹ • (u (x + t • v) - u x) - fderiv ℝ u x v = 0 := by
    intro x hx t ht
    have hfar : ∀ y, dist x y ≤ ‖v‖ → y ∉ tsupport u := fun y hy hy' =>
      hx (Metric.mem_cthickening_of_dist_le x y ‖v‖ _ hy' hy)
    have h1 : x + t • v ∉ tsupport u := hfar _ (by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg v) ht)
    have h0 : x ∉ tsupport u := hfar x (by simp)
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h0,
      fderiv_of_notMem_tsupport ℝ h0]
    simp
  -- Once the error is uniformly below `η`, its `Lᵖ` norm is at most `μ(K)^(1/p) η`.
  have hLp : ∀ η : ℝ, 0 < η → ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      eLpNorm (fun x => t⁻¹ • (u (x + t • v) - u x) - fderiv ℝ u x v) p mu ≤
        mu K ^ p.toReal⁻¹ * ENNReal.ofReal η := fun η hη => by
    filter_upwards [hunif η hη,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with t hη' ht1
    have ht1' : |t| ≤ 1 := by simpa [Real.dist_eq] using ht1
    have hind : (fun x => t⁻¹ • (u (x + t • v) - u x) - fderiv ℝ u x v) =
        K.indicator fun x => t⁻¹ • (u (x + t • v) - u x) - fderiv ℝ u x v := by
      ext x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hvanish x hx t ht1']
    rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    have hmeas : Continuous fun x => t⁻¹ • (u (x + t • v) - u x) - fderiv ℝ u x v :=
      (continuous_const.smul ((hd.continuous.comp (by fun_prop)).sub hd.continuous)).sub
        ((hu'.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have h := eLpNorm_le_of_ae_bound (μ := mu.restrict K) (p := p) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (by rw [← dist_eq_norm']; exact (hη' x).le))
    rwa [Measure.restrict_apply_univ] at h
  -- The bound `μ(K)^(1/p) η` tends to zero with `η`.
  have hlim : Filter.Tendsto (fun η : ℝ => mu K ^ p.toReal⁻¹ * ENNReal.ofReal η)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hηε, hη⟩ := ((hlim.eventually (eventually_le_nhds hε)).and self_mem_nhdsWithin).exists
  exact (hLp η hη).mono fun t ht => ht.trans hηε

end Translation
