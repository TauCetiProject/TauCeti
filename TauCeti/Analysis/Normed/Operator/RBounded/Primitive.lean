/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Operator.Primitive

/-!
# R-bounds of operator fields with integrable derivatives

Let `f : ℝ → X →L[𝕜] Y` be a field of bounded operators whose orbits are primitives on a set
`I ⊆ ℝ`:

`f t x = L x + ∫ s in I ∩ (-∞, t), D x s` for `t ∈ I`.

This file bounds the range `f '' I` for every field-symmetric coefficient law, such as uniform
signs or phases (R-bounds) or standard Gaussians (γ-bounds), at equal moments `1 ≤ p`.

* `TauCeti.RBounded.familyBound_image_le_eNorm_add_mul_eNorm`: if `D : X → L¹(I; Y)` is a bounded
  operator and `a` compares the moments `p` and `1` of random sums in `Y`, the bound is
  `‖L‖ + a * ‖D‖`.
* `TauCeti.RBounded.familyBound_image_le_eNorm_add_lintegral_eNorm`: if `D x s = G s x` for a field
  `G` of bounded operators, the bound is `‖L‖ + ∫ ‖G s‖ ds`, without a moment comparison.

Between Banach spaces the operators `L` and `D` need not be given in advance.

* `TauCeti.RBounded.familyBound_image_lt_top_of_forall_eq_add_setIntegral`: if `I` is
  order-connected and every orbit is on `I` a constant plus the primitive of an integrable function,
  the range has finite bound.
* `TauCeti.RBounded.familyBound_image_Ioo_lt_top_of_hasWeakLineDerivOn`: in particular this holds
  on an open interval if every orbit is continuous with an integrable weak derivative.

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
with `t ∈ I` are integral means of the `g x` against weights of modulus at most one, namely the
indicators of the half-lines `(-∞, t)`. -/
private theorem exists_weight_of_forall_eq_add_setIntegral {g : X → ℝ → Y}
    (h : ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, g x s ∂μ) :
    ∀ F ∈ (· - L) '' (f '' I), ∃ φ : ℝ → 𝕜, AEStronglyMeasurable φ (μ.restrict I) ∧
      (∀ᵐ s ∂μ.restrict I, ‖φ s‖ ≤ 1) ∧ ∀ x, F x = ∫ s, φ s • g x s ∂μ.restrict I := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨(Iio t).indicator 1, (measurable_one.indicator measurableSet_Iio).aestronglyMeasurable,
    .of_forall fun s ↦ (norm_indicator_le_norm_self _ _).trans (by simp), fun x ↦ ?_⟩
  simp only [_root_.sub_apply, h x t ht, add_sub_cancel_left, ← indicator_smul_left,
    Pi.one_apply, one_smul]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, inter_comm]

variable [IsProbabilityMeasure ν] [IsScalarTower ℝ 𝕜 Y]

/-- **The range of a field of operators with an `L¹` derivative map.** Let `L : X → Y` and
`D : X → L¹(I, μ; Y)` be bounded operators with `f t x = L x + ∫ s in I ∩ (-∞, t), D x s ∂μ` for
`t ∈ I`. Then for every field-symmetric coefficient law and `1 ≤ p`, a moment comparison
`MomentBound ν Y p 1 a` bounds the family bound of `f '' I` at equal moments `p` by
`‖L‖ + a * ‖D‖`. The set `I` and the measure `μ` are arbitrary. -/
theorem familyBound_image_le_eNorm_add_mul_eNorm (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    {a : ℝ≥0} (ha : MomentBound ν Y p 1 a) {D : X →L[𝕜] Lp Y 1 (μ.restrict I)}
    (h : ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, D x s ∂μ) :
    familyBound ν p p (f '' I) ≤ ‖L‖ₑ + a * ‖D‖ₑ :=
  (familyBound_le_eNorm_add_familyBound_image_sub hp L).trans <| by
    gcongr
    exact familyBound_le_mul_eNorm_of_forall_eq_integral_smul hν hp ha D
      (exists_weight_of_forall_eq_add_setIntegral h)

/-- **The range of a field of operators with an operator-valued derivative.** Let `G` be a field of
bounded operators with almost everywhere strongly measurable orbits and
`f t x = L x + ∫ s in I ∩ (-∞, t), G s x ∂μ` for `t ∈ I`. Then for every field-symmetric coefficient
law and `1 ≤ p`, the family bound of `f '' I` at equal moments `p` is at most
`‖L‖ + ∫⁻ s in I, ‖G s‖ₑ ∂μ`. The operator norm of `G` need not be measurable. -/
theorem familyBound_image_le_eNorm_add_lintegral_eNorm (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    {G : ℝ → X →L[𝕜] Y} (hG : ∀ x, AEStronglyMeasurable (fun s ↦ G s x) (μ.restrict I))
    (h : ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, G s x ∂μ) :
    familyBound ν p p (f '' I) ≤ ‖L‖ₑ + ∫⁻ s in I, ‖G s‖ₑ ∂μ :=
  (familyBound_le_eNorm_add_familyBound_image_sub hp L).trans <| by
    gcongr
    exact familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul hν hp hG
      (exists_weight_of_forall_eq_add_setIntegral h)

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Fields of operators whose orbits are primitives have R-bounded range.** Let `X` and `Y` be
Banach spaces and `I ⊆ ℝ` order-connected. If every orbit `t ↦ f t x` is on `I` a constant plus the
primitive, from the left end of `I`, of an integrable function, then `f '' I` has finite family
bound at equal moments `1 ≤ p`, for every field-symmetric coefficient law for which the moments `p`
and `1` of random sums in `Y` are comparable. -/
theorem familyBound_image_lt_top_of_forall_eq_add_setIntegral (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) {a : ℝ≥0} (ha : MomentBound ν Y p 1 a) (hI : I.OrdConnected)
    (h : ∀ x, ∃ (y : Y) (g : ℝ → Y), IntegrableOn g I ∧
      ∀ t ∈ I, f t x = y + ∫ s in I ∩ Iio t, g s) :
    familyBound ν p p (f '' I) < ∞ := by
  obtain ⟨L, D, hLD⟩ := hI.exists_continuousLinearMap_eq_add_setIntegral h
  exact (familyBound_image_le_eNorm_add_mul_eNorm hν hp ha hLD).trans_lt
    (ENNReal.add_lt_top.2 ⟨eNorm_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top⟩)

/-- **Fields of operators with `W^{1,1}` orbits have R-bounded range.** Let `X` and `Y` be Banach
spaces. If every orbit `t ↦ f t x` is continuous on `(b, c)` with an integrable weak derivative
there, then the operators `f t` with `t ∈ (b, c)` have finite family bound at equal moments `1 ≤ p`,
for every field-symmetric coefficient law for which the moments `p` and `1` of random sums in `Y`
are comparable. -/
theorem familyBound_image_Ioo_lt_top_of_hasWeakLineDerivOn (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) {a : ℝ≥0} (ha : MomentBound ν Y p 1 a) {b c : ℝ}
    (hf : ∀ x, ContinuousOn (fun t ↦ f t x) (Ioo b c))
    (h : ∀ x, ∃ g : ℝ → Y, IntegrableOn g (Ioo b c) ∧
      HasWeakLineDerivOn volume ⟨Ioo b c, isOpen_Ioo⟩ (fun t ↦ f t x) g 1) :
    familyBound ν p p (f '' Ioo b c) < ∞ := by
  refine familyBound_image_lt_top_of_forall_eq_add_setIntegral hν hp ha ordConnected_Ioo
    fun x ↦ ?_
  obtain ⟨g, hg, hgf⟩ := h x
  obtain ⟨y, hy⟩ := hgf.exists_eqOn_add_intervalIntegral_left hg (hf x)
  refine ⟨y, g, hg, fun t ht ↦ ?_⟩
  rw [Ioo_inter_Iio, min_eq_right ht.2.le, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1.le]
  exact hy ht

end TauCeti.RBounded
