/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Analysis.Normed.Operator.RBounded.Moment
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Operator.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# R-bounds of operator fields with integrable derivatives

Let `f : ℝ → X →L[𝕜] Y` be a field of bounded operators whose orbits are primitives on a set
`I ⊆ ℝ`:

`f t x = L x + ∫ s in I ∩ (-∞, t), D x s` for `t ∈ I`.

This file bounds the range `f '' I` for every coefficient law invariant under negation, such as
uniform signs or phases (R-bounds) or standard Gaussians (γ-bounds), at equal moments `1 ≤ p`. The
law need not be invariant under all unit scalars, so real signs are allowed for complex spaces.

* `TauCeti.RBounded.familyBound_image_le_eNorm_add_mul_eNorm`: if `D : X → L¹(I; Y)` is a bounded
  operator and `a` compares the moments `p` and `1` of random sums in `Y`, the bound is
  `‖L‖ + a * ‖D‖`.
* `TauCeti.RBounded.familyBound_image_le_eNorm_add_lintegral_eNorm`: if `D x s = G s x` for a field
  `G` of bounded operators, the bound is `‖L‖ + ∫ ‖G s‖ ds`, without a moment comparison.

Between Banach spaces the operators `L` and `D` need not be given in advance. Suppose that the
moments `p` and `1` of random sums in `Y` are comparable, that is, `MomentBound ν Y p 1 a` for some
finite `a`.

* `TauCeti.RBounded.familyBound_image_lt_top_of_forall_eq_add_setIntegral`: if `I` is
  order-connected and every orbit is on `I` a constant plus the primitive of an integrable function,
  the range has finite bound under this moment comparison.
* `TauCeti.RBounded.familyBound_image_Ioo_lt_top_of_hasWeakLineDerivOn`: in particular, under
  the same moment comparison, this holds on an open interval if every orbit is continuous with an
  integrable weak derivative.

In the last two statements the bound of the first one applies to the operators `L` and `D` given by
`Set.OrdConnected.exists_continuousLinearMap_eq_add_setIntegral`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.5.7, p. 221.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
  {ν : Measure 𝕜} {p : ℝ≥0∞} {μ : Measure ℝ} {I : Set ℝ} {f : ℝ → X →L[𝕜] Y} {L : X →L[𝕜] Y}

/-- If every orbit of `f` is on `I` the primitive of `g x` plus `L x`, then the operators `f t - L`
with `t ∈ I` are the integrals of the `g x` over measurable sets, namely the half-lines
`(-∞, t)`. -/
private theorem exists_set_of_forall_eq_add_setIntegral {g : X → ℝ → Y}
    (h : ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, g x s ∂μ) :
    ∀ F ∈ (· - L) '' (f '' I), ∃ S : Set ℝ, NullMeasurableSet S (μ.restrict I) ∧
      ∀ x, F x = ∫ s in S, g x s ∂μ.restrict I := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨Iio t, measurableSet_Iio.nullMeasurableSet, fun x ↦ ?_⟩
  rw [_root_.sub_apply, h x t ht, add_sub_cancel_left, Measure.restrict_restrict measurableSet_Iio,
    inter_comm]

variable [IsProbabilityMeasure ν] [ν.IsNegInvariant]

/-- **The range of a field of operators with an `L¹` derivative map.** Let `L : X → Y` and
`D : X → L¹(I, μ; Y)` be bounded operators with `f t x = L x + ∫ s in I ∩ (-∞, t), D x s ∂μ` for
`t ∈ I`. Then for every coefficient law invariant under negation and `1 ≤ p`, a moment comparison
`MomentBound ν Y p 1 a` bounds the family bound of `f '' I` at equal moments `p` by
`‖L‖ + a * ‖D‖`. The set `I` and the measure `μ` are arbitrary. -/
theorem familyBound_image_le_eNorm_add_mul_eNorm (hp : 1 ≤ p) {a : ℝ≥0}
    (ha : MomentBound ν Y p 1 a) {D : X →L[𝕜] Lp Y 1 (μ.restrict I)}
    (h : ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, D x s ∂μ) :
    familyBound ν p p (f '' I) ≤ ‖L‖ₑ + a * ‖D‖ₑ :=
  (familyBound_le_eNorm_add_familyBound_image_sub hp L).trans <| by
    gcongr
    exact (familyBound_le_mul_familyBound_of_momentBound ha).trans <| mul_le_mul_right
      (familyBound_one_le_eNorm_of_forall_eq_setIntegral hp D
        (exists_set_of_forall_eq_add_setIntegral h)) _

/-- **The range of a field of operators with an operator-valued derivative.** Let `G` be a field of
bounded operators with almost everywhere strongly measurable orbits and
`f t x = L x + ∫ s in I ∩ (-∞, t), G s x ∂μ` for `t ∈ I`. Then for every coefficient law invariant
under negation and `1 ≤ p`, the family bound of `f '' I` at equal moments `p` is at most
`‖L‖ + ∫⁻ s in I, ‖G s‖ₑ ∂μ`. The operator norm of `G` need not be measurable. -/
theorem familyBound_image_le_eNorm_add_lintegral_eNorm (hp : 1 ≤ p) {G : ℝ → X →L[𝕜] Y}
    (hG : ∀ x, AEStronglyMeasurable (fun s ↦ G s x) (μ.restrict I))
    (h : ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, G s x ∂μ) :
    familyBound ν p p (f '' I) ≤ ‖L‖ₑ + ∫⁻ s in I, ‖G s‖ₑ ∂μ :=
  (familyBound_le_eNorm_add_familyBound_image_sub hp L).trans <| by
    gcongr
    exact familyBound_le_lintegral_eNorm_of_forall_eq_setIntegral hp hG
      (exists_set_of_forall_eq_add_setIntegral h)

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Fields of operators whose orbits are primitives have R-bounded range.** Let `X` and `Y` be
Banach spaces and `I ⊆ ℝ` order-connected. If every orbit `t ↦ f t x` is on `I` a constant plus the
primitive, from the left end of `I`, of an integrable function, then `f '' I` has finite family
bound at equal moments `1 ≤ p`, for every coefficient law invariant under negation for which the
moments `p` and `1` of random sums in `Y` are comparable. -/
theorem familyBound_image_lt_top_of_forall_eq_add_setIntegral (hp : 1 ≤ p) {a : ℝ≥0}
    (ha : MomentBound ν Y p 1 a) (hI : I.OrdConnected)
    (h : ∀ x, ∃ (y : Y) (g : ℝ → Y), IntegrableOn g I ∧
      ∀ t ∈ I, f t x = y + ∫ s in I ∩ Iio t, g s) :
    familyBound ν p p (f '' I) < ∞ := by
  obtain ⟨L, D, hLD⟩ := hI.exists_continuousLinearMap_eq_add_setIntegral h
  exact (familyBound_image_le_eNorm_add_mul_eNorm hp ha hLD).trans_lt
    (ENNReal.add_lt_top.2 ⟨eNorm_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top⟩)

omit [CompleteSpace Y] in
/-- **Fields of operators with `W^{1,1}` orbits have R-bounded range.** Let `X` be a Banach
space. If every orbit `t ↦ f t x` is continuous on `(b, c)` with an integrable weak derivative
there, then the operators `f t` with `t ∈ (b, c)` have finite family bound at equal moments `1 ≤ p`,
for every coefficient law invariant under negation for which the moments `p` and `1` of random sums
in `Y` are comparable. Completeness of `Y` is part of the definition of a weak derivative. -/
theorem familyBound_image_Ioo_lt_top_of_hasWeakLineDerivOn (hp : 1 ≤ p) {a : ℝ≥0}
    (ha : MomentBound ν Y p 1 a) {b c : ℝ}
    (hf : ∀ x, ContinuousOn (fun t ↦ f t x) (Ioo b c))
    (h : ∀ x, ∃ g : ℝ → Y, IntegrableOn g (Ioo b c) ∧
      HasWeakLineDerivOn volume ⟨Ioo b c, isOpen_Ioo⟩ (fun t ↦ f t x) g 1) :
    familyBound ν p p (f '' Ioo b c) < ∞ := by
  obtain ⟨_, _, h₀⟩ := h 0
  have := h₀.completeSpace
  refine familyBound_image_lt_top_of_forall_eq_add_setIntegral hp ha ordConnected_Ioo fun x ↦ ?_
  obtain ⟨g, hg, hgf⟩ := h x
  obtain ⟨y, hy⟩ := hgf.exists_eqOn_add_intervalIntegral_left hg (hf x)
  refine ⟨y, g, hg, fun t ht ↦ ?_⟩
  rw [Ioo_inter_Iio, min_eq_right ht.2.le,
    ← TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le ht.1.le]
  exact hy ht

end TauCeti.RBounded
