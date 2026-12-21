/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.AbsolutelyContinuousCurve
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Lipschitz curves and the Radon–Nikodým property

A real Banach space `X` has the Radon–Nikodým property as soon as every Lipschitz curve
`f : ℝ → X` is differentiable almost everywhere
(`TauCeti.hasRNP_of_forall_lipschitzWith_ae_differentiableAt`), or belongs to a local Sobolev
class `W^{1,p}_loc(ℝ; X)` (`TauCeti.hasRNP_of_forall_lipschitzWith_memW1pLoc`). It suffices to
test curves with Lipschitz constant one, so these are the converses of the a.e. differentiability
of locally Lipschitz and of locally absolutely continuous curves in spaces with the Radon–Nikodým
property, and of their membership in `W^{1,∞}_loc(ℝ; X)` and `W^{1,1}_loc(ℝ; X)`. Together they
characterize the Radon–Nikodým property by either class of curves.

## Proof

The proof goes through bounded operators on `L¹(0, 1)`. A bounded operator `T : L¹(0, 1) → X`
defines the vector measure `m A = T 𝟙_A` and the curve `F t = m (-∞, t]`. Since
`‖m A‖ ≤ ‖T‖ |A ∩ [0, 1]|`, the curve `F` is Lipschitz with constant `‖T‖` and is locally constant
off `[0, 1]`. If `F` is differentiable almost everywhere, its derivative `g` is strongly measurable
and bounded by `‖T‖`. The fundamental theorem of calculus for absolutely continuous curves gives
`T 𝟙_(s, t] = F t - F s = ∫_(s, t] g`, where `g` vanishes off `[0, 1]`. Indicators of the intervals
`(s, t]` span a dense subspace of `L¹(0, 1)`, so `T φ = ∫ φ • g` for every `φ`. Every bounded
operator on `L¹(0, 1)` is therefore representable, which is the Radon–Nikodým property
(`TauCeti.representableOperatorMap_surjective_iff`).

## Main results

* `TauCeti.hasRNP_of_forall_lipschitzWith_ae_differentiableAt`: if every `1`-Lipschitz curve
  `ℝ → X` is differentiable almost everywhere, then `X` has the Radon–Nikodým property.
* `TauCeti.hasRNP_of_forall_lipschitzWith_memW1pLoc`: if every `1`-Lipschitz curve `ℝ → X`
  belongs to `W^{1,p}_loc(ℝ; X)` for some fixed `p`, then `X` has the Radon–Nikodým property.
* `TauCeti.hasRNP_iff_forall_locallyLipschitz_ae_differentiableAt` and
  `TauCeti.hasRNP_iff_forall_absolutelyContinuousOnInterval_ae_differentiableAt`: a real Banach
  space has the Radon–Nikodým property if and only if every locally Lipschitz curve, equivalently
  every locally absolutely continuous curve, is differentiable almost everywhere.
* `TauCeti.hasRNP_iff_forall_locallyLipschitz_memW1pLoc` and
  `TauCeti.hasRNP_iff_forall_absolutelyContinuousOnInterval_memW1pLoc_one`: equivalently, every
  locally Lipschitz curve belongs to `W^{1,p}_loc(ℝ; X)` (for any fixed `p`, such as `p = ∞`), or
  every locally absolutely continuous curve belongs to `W^{1,1}_loc(ℝ; X)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.5 (curves, weak derivatives and the Radon–Nikodým property).
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, AMS, 1977,
  Chapter III (representable operators on `L¹`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Primitive

variable (T : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] X)

/-- The primitive `t ↦ T 𝟙_(-∞, t]` of a bounded operator on `L¹(0, 1)`. -/
private noncomputable def primitive (t : ℝ) : X :=
  T.toVectorMeasure (Iic t)

/-- The increments of the primitive are the values of the vector measure on intervals. -/
private theorem primitive_sub_primitive {s t : ℝ} (hst : s ≤ t) :
    primitive T t - primitive T s = T.toVectorMeasure (Ioc s t) := by
  rw [primitive, primitive, ← VectorMeasure.of_sdiff measurableSet_Iic measurableSet_Iic
    (Iic_subset_Iic.2 hst), Iic_sdiff_Iic]

/-- The vector measure of `T` is bounded by `‖T‖` times Lebesgue measure on `[0, 1]`. -/
private theorem norm_toVectorMeasure_Ioc_le (s t : ℝ) :
    ‖T.toVectorMeasure (Ioc s t)‖ ≤ ‖T‖ * volume.real (Ioc s t ∩ Icc 0 1) := by
  rw [T.toVectorMeasure_apply measurableSet_Ioc]
  refine (T.le_opNorm _).trans_eq ?_
  simp [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
    measureReal_restrict_apply measurableSet_Ioc]

/-- The primitive is Lipschitz with constant `‖T‖`. -/
private theorem lipschitzWith_primitive : LipschitzWith ‖T‖₊ (primitive T) := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm t]
    exact this s t (le_of_not_ge hst)
  rw [dist_eq_norm, primitive_sub_primitive T hst, coe_nnNorm, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.2 hst), ← Real.volume_real_Ioc_of_le hst]
  exact (norm_toVectorMeasure_Ioc_le T s t).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne) (norm_nonneg T))

/-- The primitive does not change over an interval that misses `[0, 1]`. -/
private theorem primitive_eq_of_disjoint {s t : ℝ} (hst : s ≤ t)
    (h : Disjoint (Ioc s t) (Icc 0 1)) : primitive T t = primitive T s := by
  rw [← sub_eq_zero, primitive_sub_primitive T hst, ← norm_le_zero_iff]
  simpa [h.inter_eq] using norm_toVectorMeasure_Ioc_le T s t

/-- The primitive is locally constant off `[0, 1]`, so its derivative vanishes there. -/
private theorem deriv_primitive_eq_zero {x : ℝ} (hx : x ∉ Icc 0 1) :
    deriv (primitive T) x = 0 := by
  suffices ∀ᶠ y in 𝓝 x, primitive T y = primitive T x from
    ((hasDerivAt_const x (primitive T x)).congr_of_eventuallyEq this).deriv
  -- Two points on the same side of `[0, 1]` bound an interval that misses it.
  have key : ∀ y, (y < 0 ∧ x < 0) ∨ (1 < y ∧ 1 < x) → primitive T y = primitive T x := by
    intro y hy
    rcases le_total y x with hyx | hxy
    · refine (primitive_eq_of_disjoint T hyx (disjoint_left.2 fun z hz hz' ↦ ?_)).symm
      rcases hy with h | h <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
    · refine primitive_eq_of_disjoint T hxy (disjoint_left.2 fun z hz hz' ↦ ?_)
      rcases hy with h | h <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
  rcases not_and_or.1 hx with hx | hx
  · filter_upwards [Iio_mem_nhds (lt_of_not_ge hx)] with y hy
    exact key y (Or.inl ⟨hy, lt_of_not_ge hx⟩)
  · filter_upwards [Ioi_mem_nhds (lt_of_not_ge hx)] with y hy
    exact key y (Or.inr ⟨hy, lt_of_not_ge hx⟩)

/-- If the primitive of `T` is differentiable almost everywhere, then `T` is represented by its
derivative. -/
private theorem exists_representableOperatorMap_eq [CompleteSpace X]
    (hF : ∀ᵐ t, DifferentiableAt ℝ (primitive T) t) :
    ∃ g, representableOperatorMap ℝ g = T := by
  have hLip := lipschitzWith_primitive T
  have hg (μ : Measure ℝ) : MemLp (deriv (primitive T)) ∞ μ :=
    memLp_top_of_bound (stronglyMeasurable_deriv _).aestronglyMeasurable ‖T‖
      (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hLip)
  -- The fundamental theorem of calculus, with the derivative vanishing off `[0, 1]`.
  have hinc (s t : ℝ) : T.toVectorMeasure (Ioc s t) =
      ∫ x in Ioc s t, deriv (primitive T) x ∂volume.restrict (Icc (0 : ℝ) 1) := by
    rcases lt_or_ge t s with hts | hst
    · simp [Ioc_eq_empty_of_le hts.le]
    have hint : IntervalIntegrable (deriv (primitive T)) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ((hg _).integrable le_top)
    have hac := (hLip.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval
    rw [← primitive_sub_primitive T hst,
      ← hac.integral_eq_sub_of_ae_hasDerivAt_of_intervalIntegrable
        (hF.mono fun x hx _ ↦ hx.hasDerivAt) hint,
      intervalIntegral.integral_of_le hst, Measure.restrict_restrict measurableSet_Ioc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc inter_subset_left
      fun x hx ↦ deriv_primitive_eq_zero T fun h ↦ hx.2 ⟨hx.1, h⟩
  refine ⟨(hg _).toLp _, ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
    (Lp.topologicalClosure_span_indicatorConstLp_Ioc_eq_top ENNReal.one_ne_top)) ?_⟩
  rintro _ ⟨s, t, c, rfl⟩
  rw [representableOperatorMap_indicatorConstLp,
    T.apply_indicatorConstLp_eq_smul_toVectorMeasure measurableSet_Ioc, hinc s t]
  exact congrArg (c • ·) (integral_congr_ae (ae_restrict_of_ae (hg _).coeFn_toLp))

end Primitive

/-- **Lipschitz curves and the Radon–Nikodým property.** If every `1`-Lipschitz curve `ℝ → X`
is differentiable almost everywhere, then `X` has the Radon–Nikodým property. In particular this
holds if every locally Lipschitz curve, or every locally absolutely continuous curve, is
differentiable almost everywhere. -/
theorem hasRNP_of_forall_lipschitzWith_ae_differentiableAt [CompleteSpace X]
    (h : ∀ f : ℝ → X, LipschitzWith 1 f → ∀ᵐ t, DifferentiableAt ℝ f t) : HasRNP X := by
  rw [hasRNP_def, ← representableOperatorMap_surjective_iff ℝ]
  intro T
  refine exists_representableOperatorMap_eq T ?_
  -- Rescale the primitive to a `1`-Lipschitz curve.
  set c : ℝ := (‖T‖ + 1)⁻¹ with hc_def
  have hc : 0 < c := by positivity
  have hcT : c * ‖T‖ ≤ 1 := by
    rw [hc_def, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h1 : LipschitzWith 1 (c • primitive T) :=
    ((lipschitzWith_smul c).comp (lipschitzWith_primitive T)).weaken <| by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg hc.le,
        NNReal.coe_one]
      exact hcT
  filter_upwards [h _ h1] with t ht
  simpa [smul_smul, hc.ne'] using ht.const_smul c⁻¹

/-- **Weakly differentiable Lipschitz curves and the Radon–Nikodým property.** If, for some
exponent `p`, every `1`-Lipschitz curve `ℝ → X` belongs to `W^{1,p}_loc(ℝ; X)`, then `X` has the
Radon–Nikodým property. In particular this holds if every locally Lipschitz curve belongs to
`W^{1,∞}_loc(ℝ; X)`, or if every locally absolutely continuous curve belongs to
`W^{1,1}_loc(ℝ; X)`. -/
theorem hasRNP_of_forall_lipschitzWith_memW1pLoc [CompleteSpace X] {p : ℝ≥0∞}
    (h : ∀ f : ℝ → X, LipschitzWith 1 f → MemW1pLoc p ⊤ f volume) : HasRNP X :=
  hasRNP_of_forall_lipschitzWith_ae_differentiableAt fun f hf ↦ by
    obtain ⟨Du, hDu, -⟩ := (h f hf).exists_hasWeakFDerivOn
    filter_upwards [(hDu.hasWeakLineDerivOn 1).ae_hasDerivAt_top hf.continuous
      EventuallyEq.rfl] with t ht
    exact ht.differentiableAt

/-! ### Characterizations of the Radon–Nikodým property by curves -/

/-- **The Radon–Nikodým property and Lipschitz curves.** A real Banach space has the
Radon–Nikodým property if and only if every locally Lipschitz curve `ℝ → X` is differentiable
almost everywhere. -/
theorem hasRNP_iff_forall_locallyLipschitz_ae_differentiableAt [CompleteSpace X] :
    HasRNP X ↔ ∀ f : ℝ → X, LocallyLipschitz f → ∀ᵐ t, DifferentiableAt ℝ f t :=
  ⟨fun hX _ hf ↦ hf.ae_differentiableAt_of_hasRNP hX, fun h ↦
    hasRNP_of_forall_lipschitzWith_ae_differentiableAt fun f hf ↦ h f hf.locallyLipschitz⟩

/-- **The Radon–Nikodým property and absolutely continuous curves.** A real Banach space has the
Radon–Nikodým property if and only if every curve `ℝ → X` which is absolutely continuous on every
compact interval is differentiable almost everywhere. -/
theorem hasRNP_iff_forall_absolutelyContinuousOnInterval_ae_differentiableAt [CompleteSpace X] :
    HasRNP X ↔ ∀ f : ℝ → X, (∀ a b, AbsolutelyContinuousOnInterval f a b) →
      ∀ᵐ t, DifferentiableAt ℝ f t :=
  ⟨fun hX _ hf ↦ hX.ae_differentiableAt_of_forall_absolutelyContinuousOnInterval hf, fun h ↦
    hasRNP_of_forall_lipschitzWith_ae_differentiableAt fun f hf ↦
      h f fun _ _ ↦ hf.lipschitzOnWith.absolutelyContinuousOnInterval⟩

/-- **The Radon–Nikodým property and weakly differentiable Lipschitz curves.** A real normed space
has the Radon–Nikodým property if and only if every locally Lipschitz curve `ℝ → X` belongs to
`W^{1,p}_loc(ℝ; X)`, for any fixed exponent `p`; for instance `p = ∞`. Completeness is part of the
conclusion, since membership in a local Sobolev class carries it. -/
theorem hasRNP_iff_forall_locallyLipschitz_memW1pLoc {p : ℝ≥0∞} :
    HasRNP X ↔ ∀ f : ℝ → X, LocallyLipschitz f → MemW1pLoc p ⊤ f volume := by
  refine ⟨fun hX _ hf ↦ hf.memW1pLoc_of_hasRNP hX, fun h ↦ ?_⟩
  have := (h 0 (LipschitzWith.const 0).locallyLipschitz).completeSpace
  exact hasRNP_of_forall_lipschitzWith_memW1pLoc fun f hf ↦ h f hf.locallyLipschitz

/-- **The Radon–Nikodým property and weakly differentiable absolutely continuous curves.** A real
normed space has the Radon–Nikodým property if and only if every curve `ℝ → X` which is absolutely
continuous on every compact interval belongs to `W^{1,1}_loc(ℝ; X)`. Completeness is part of the
conclusion, since membership in a local Sobolev class carries it. -/
theorem hasRNP_iff_forall_absolutelyContinuousOnInterval_memW1pLoc_one :
    HasRNP X ↔ ∀ f : ℝ → X, (∀ a b, AbsolutelyContinuousOnInterval f a b) →
      MemW1pLoc 1 ⊤ f volume := by
  refine ⟨fun hX _ hf ↦ hX.memW1pLoc_one_of_forall_absolutelyContinuousOnInterval hf, fun h ↦ ?_⟩
  have := (h 0 fun _ _ ↦
    (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval).completeSpace
  exact hasRNP_of_forall_lipschitzWith_memW1pLoc fun f hf ↦
    h f fun _ _ ↦ hf.lipschitzOnWith.absolutelyContinuousOnInterval

end TauCeti
