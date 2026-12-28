/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Change of variables along the distributive Haar character

Let a group `G` act distributively and continuously on a locally compact additive group `A`.
Mathlib's distributive Haar character `MeasureTheory.distribHaarChar A g` is the factor by which
`g` scales additive Haar measure: `μ (g • s) = distribHaarChar A g * μ s`. This file states the
same fact for pushforwards and integrals,

`μ.map (g • ·) = (distribHaarChar A g)⁻¹ • μ`,

`∫ x, f (g • x) ∂μ = (distribHaarChar A g)⁻¹ • ∫ x, f x ∂μ`,

which is the form in which the character enters Fourier analysis: for a field `F` acting on
itself, `distribHaarChar F a` is the module `|a|_F` of `a ∈ Fˣ`, and the substitution `x ↦ a x`
in an integral over `F` produces the factor `|a|_F⁻¹`.

The module of the archimedean fields is computed here: a nonzero real scalar `a` scales Haar
measure on a finite-dimensional real space `E` by `|a| ^ dim_ℝ E`, and a nonzero complex scalar
scales Haar measure on a finite-dimensional complex space by `|a| ^ dim_ℝ E` as well. In
particular the module of `ℝ` is the usual absolute value and the module of `ℂ` is
`|a| ^ 2 = a * conj a`. The module of a nonarchimedean local field is
`MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue`.

Intertwining additive homeomorphisms preserve the character, and pulling an action back
through a group homomorphism evaluates the original character at the image element. In
particular a continuous involution of a commutative ring does not change the character of a unit
(`MeasureTheory.distribHaarChar_star`). Neither does negation (`MeasureTheory.distribHaarChar_neg`):
the character of `-1` is a positive square root of `1`.

## Main results

* `MeasureTheory.Measure.map_smul_eq_inv_distribHaarChar_smul`: pushing a Haar measure forward
  along `g • ·` divides it by `distribHaarChar A g`.
* `MeasureTheory.measure_setOf_units_mul_mem`: for a unit `u` of a locally compact ring, the set
  of the `x` with `u * x ∈ s` has measure `(distribHaarChar A u)⁻¹ * μ s`.
* `MeasureTheory.Measure.map_smul_withDensity`: a measure with density `f` with respect to a Haar
  measure is invariant under `g • ·` when `distribHaarChar A g * f (g • x) = f x`.
* `MeasureTheory.integral_comp_smul_eq_inv_distribHaarChar_smul`: the corresponding change of
  variables for Bochner integrals.
* `MeasureTheory.lintegral_comp_smul_eq_inv_distribHaarChar_mul`: the same for the lower Lebesgue
  integral.
* `MeasureTheory.distribHaarChar_eq_nnnorm_det`: a group acting `ℝ`-linearly on a
  finite-dimensional real space scales Haar measure by the absolute value of the determinant.
* `MeasureTheory.distribHaarChar_real_eq`, `MeasureTheory.distribHaarChar_complex_eq`: the
  module of a nonzero real, resp. complex, scalar acting on a finite-dimensional space `E` is
  `|a| ^ dim_ℝ E`.

* `MeasureTheory.Measure.map_smul_eq_self_iff_distribHaarChar_eq_one`: the character-one criterion
  for preserving a regular additive Haar measure, and
  `MeasureTheory.Measure.measurePreserving_smul_of_distribHaarChar_eq_one`, its sufficient half
  for every additive Haar measure on a σ-compact group.
* `MeasureTheory.distribHaarChar_eq_one_of_mem_unitary`: a unitary unit has character one.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §2.2.
* A. Weil, *Basic Number Theory*, Chapter I, §2.
-/

public section

open Module Set MeasureTheory Measure
open scoped NNReal ENNReal Pointwise

namespace ContinuousAddEquiv

/-- Intertwining additive homeomorphisms preserve the Haar scaling factor. The acting
groups may differ; only the two specified automorphisms must intertwine. -/
theorem distribHaarChar_eq {A B G H : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [LocallyCompactSpace B]
    [Group G] [DistribMulAction G A] [ContinuousConstSMul G A]
    [Group H] [DistribMulAction H B] [ContinuousConstSMul H B]
    (e : A ≃ₜ+ B) (g : G) (h : H) (he : ∀ x, e (g • x) = h • e x) :
    distribHaarChar A g = distribHaarChar B h := by
  borelize A B
  let ν : Measure B := Measure.addHaar
  let μ : Measure A := ν.map e.symm
  have : μ.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have : μ.Regular := Measure.Regular.map e.symm.toHomeomorph
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts B) := inferInstance
  have hpre : e.symm ⁻¹' (g • (e ⁻¹' (K : Set B))) = h • (K : Set B) := by
    ext y
    rw [mem_preimage, mem_smul_set_iff_inv_smul_mem, mem_preimage,
      mem_smul_set_iff_inv_smul_mem]
    have hinv : e (g⁻¹ • e.symm y) = h⁻¹ • y := by
      apply (MulAction.toPerm h).injective
      simp only [MulAction.toPerm_apply]
      rw [← he, smul_inv_smul, e.apply_symm_apply, smul_inv_smul]
    rw [hinv]
  have hmap (s : Set A) : μ s = ν (e.symm ⁻¹' s) :=
    e.symm.toHomeomorph.measurableEmbedding.map_apply ν s
  have hμ : μ (e ⁻¹' (K : Set B)) = ν K :=
    (hmap _).trans (congrArg ν (Set.ext fun x ↦ by
      simp only [Set.mem_preimage]
      rw [e.apply_symm_apply]))
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ)
    (s := e ⁻¹' (K : Set B)) ?_ ?_ ?_
  · rw [hμ]
    exact (Measure.measure_pos_of_nonempty_interior ν K.interior_nonempty).ne'
  · rw [hμ]
    exact K.isCompact.measure_ne_top
  · rw [hμ]
    rw [hmap, hpre]
    exact (distribHaarChar_mul ν h K).symm

end ContinuousAddEquiv

namespace MeasureTheory

/-- Pulling a distributive action back through a group homomorphism evaluates its Haar
character at the image element. -/
@[simp]
theorem distribHaarChar_compHom {A G H : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [Group G] [Group H] [DistribMulAction H A] [ContinuousConstSMul H A]
    (f : G →* H) (g : G) :
    let : DistribMulAction G A := DistribMulAction.compHom A f
    let : ContinuousConstSMul G A := ⟨fun h ↦ continuous_const_smul (f h)⟩
    distribHaarChar A g = distribHaarChar A (f g) := by
  let : DistribMulAction G A := DistribMulAction.compHom A f
  let : ContinuousConstSMul G A := ⟨fun h ↦ continuous_const_smul (f h)⟩
  exact (ContinuousAddEquiv.refl A).distribHaarChar_eq g (f g)
    (fun x ↦ MulAction.compHom_smul_def f g x)

/-- In a locally compact commutative ring with a continuous involution, a unit and its conjugate
scale additive Haar measure by the same factor: the involution is an additive homeomorphism that
carries multiplication by `g` to multiplication by `star g`. -/
@[simp]
theorem distribHaarChar_star {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [ContinuousStar A] [LocallyCompactSpace A] (g : Aˣ) :
    distribHaarChar A (star g) = distribHaarChar A g :=
  -- the equivalence applies `star`, so the intertwining identity is `star_mul'`:
  -- `star (g * x) = star g * star x`
  (ContinuousAddEquiv.mk starAddEquiv (by exact continuous_star) (by exact continuous_star)
    ).distribHaarChar_eq g (star g) (fun x ↦ star_mul' (g : A) x) |>.symm

/-- In a locally compact ring, a unit and its negative scale additive Haar measure by the same
factor: the character of `-1` is a positive real number whose square is `1`. -/
@[simp]
theorem distribHaarChar_neg {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] (u : Aˣ) : distribHaarChar A (-u) = distribHaarChar A u := by
  have h : distribHaarChar A (-1 : Aˣ) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  rw [neg_eq_neg_one_mul, map_mul, (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h, one_mul]

/-- For a unit `u` of a locally compact ring and a regular additive Haar measure `μ`, the set of
the `x` with `u * x ∈ s` has measure `(distribHaarChar A u)⁻¹ * μ s`. -/
theorem measure_setOf_units_mul_mem {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] (u : Aˣ) (s : Set A) :
    μ {x | (u : A) * x ∈ s} = (distribHaarChar A u : ℝ≥0∞)⁻¹ * μ s := by
  have h : {x : A | (u : A) * x ∈ s} = u⁻¹ • s := by
    ext x
    rw [Set.mem_inv_smul_set_iff, Units.smul_def, smul_eq_mul, Set.mem_ofPred_eq]
  rw [h, ← distribHaarChar_mul, map_inv, ENNReal.coe_inv distribHaarChar_pos.ne']

/-- In a locally compact commutative ring with a continuous involution, a unitary unit
(`star u * u = 1`) has Haar character one: it has the same character as its inverse `star u`. -/
theorem distribHaarChar_eq_one_of_mem_unitary {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [LocallyCompactSpace A] {u : Aˣ}
    (hu : (u : A) ∈ unitary A) : distribHaarChar A u = 1 := by
  have h := congrArg (distribHaarChar A) (Units.ext (Unitary.star_mul_self_of_mem hu) :
    star u * u = 1)
  rw [map_mul, distribHaarChar_star, map_one, ← sq] at h
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp h

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [LocallyCompactSpace A] [ContinuousConstSMul G A]
  [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular]

namespace Measure

/-- Pushing an additive Haar measure forward along `g • ·` divides it by the distributive Haar
character of `g`. -/
theorem map_smul_eq_inv_distribHaarChar_smul (g : G) :
    μ.map (g • ·) = (distribHaarChar A g)⁻¹ • μ := by
  ext s hs
  rw [map_apply (continuous_const_smul g).measurable hs, preimage_smul, smul_apply,
    ← distribHaarChar_mul, map_inv, nnreal_smul_coe_apply]

/-- A measure with density `f` with respect to an additive Haar measure `μ` is invariant under
`g • ·` when `f` scales by the inverse of the distributive Haar character of `g`:
`distribHaarChar A g * f (g • x) = f x`. -/
theorem map_smul_withDensity {f : A → ℝ≥0∞} (g : G)
    (hfg : ∀ x, (distribHaarChar A g : ℝ≥0∞) * f (g • x) = f x) :
    (μ.withDensity f).map (g • ·) = μ.withDensity f := by
  have he : MeasurableEmbedding (g • · : A → A) := (Homeomorph.smul g).measurableEmbedding
  -- Write `f` as the weight `distribHaarChar A g • f` pulled back along `g • ·`.
  have hf : f = ((distribHaarChar A g : ℝ≥0∞) • f) ∘ (g • ·) := funext fun x ↦ (hfg x).symm
  conv_lhs => rw [hf]
  rw [he.map_withDensity_comp, map_smul_eq_inv_distribHaarChar_smul, ENNReal.smul_def,
    withDensity_smul_measure, withDensity_smul' _ _ ENNReal.coe_ne_top, smul_smul]
  -- The two scalars `(distribHaarChar A g)⁻¹` and `distribHaarChar A g` cancel.
  simp [ENNReal.inv_mul_cancel, (distribHaarChar_pos (A := A)).ne']

end Measure

/-- **Change of variables along the distributive Haar character**: for an additive Haar measure
`μ`, `∫ x, f (g • x) ∂μ = (distribHaarChar A g)⁻¹ • ∫ x, f x ∂μ`. No integrability hypothesis is
needed. -/
theorem integral_comp_smul_eq_inv_distribHaarChar_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : A → E) (g : G) :
    ∫ x, f (g • x) ∂μ = ((distribHaarChar A g : ℝ))⁻¹ • ∫ x, f x ∂μ := by
  have he : MeasurableEmbedding (g • · : A → A) := (Homeomorph.smul g).measurableEmbedding
  rw [← he.integral_map, Measure.map_smul_eq_inv_distribHaarChar_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv]

/-- **Change of variables along the distributive Haar character, for the lower Lebesgue integral**:
for an additive Haar measure `μ`, `∫⁻ x, f (g • x) ∂μ = (distribHaarChar A g)⁻¹ * ∫⁻ x, f x ∂μ`. No
measurability hypothesis is needed. -/
theorem lintegral_comp_smul_eq_inv_distribHaarChar_mul (f : A → ℝ≥0∞) (g : G) :
    ∫⁻ x, f (g • x) ∂μ = (distribHaarChar A g : ℝ≥0∞)⁻¹ * ∫⁻ x, f x ∂μ := by
  have he : MeasurableEmbedding (g • · : A → A) := (Homeomorph.smul g).measurableEmbedding
  rw [← he.lintegral_map, Measure.map_smul_eq_inv_distribHaarChar_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv distribHaarChar_pos.ne']

section Archimedean

variable (E : Type*) [NormedAddCommGroup E]

/-- A group `G` acting `ℝ`-linearly on a finite-dimensional real normed space `E` scales additive
Haar measure by the absolute value of the determinant: `distribHaarChar E g = ‖det (g • ·)‖₊`. -/
theorem distribHaarChar_eq_nnnorm_det [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [ContinuousConstSMul G E] (g : G) :
    distribHaarChar E g = ‖LinearMap.det (DistribSMul.toLinearMap ℝ E g)‖₊ := by
  borelize E
  let μ : Measure E := Measure.addHaar
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ)
    (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne ?_
  rw [← Set.image_smul, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
  exact Measure.addHaar_image_linearMap μ (DistribSMul.toLinearMap ℝ E g) _

/-- A nonzero real scalar `a` scales additive Haar measure on a finite-dimensional real normed
space `E` by `|a| ^ dim_ℝ E`. For `E = ℝ` the module of `a` is its absolute value. -/
theorem distribHaarChar_real_eq [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : ℝˣ) :
    distribHaarChar E a = ‖(a : ℝ)‖₊ ^ finrank ℝ E := by
  have h : DistribSMul.toLinearMap ℝ E a = (a : ℝ) • LinearMap.id := by ext; rfl
  simp [distribHaarChar_eq_nnnorm_det, h]

/-- A nonzero complex scalar `a` scales additive Haar measure on a finite-dimensional complex
normed space `E` by `|a| ^ dim_ℝ E`. For `E = ℂ` the module of `a` is `|a| ^ 2 = a * conj a`. -/
theorem distribHaarChar_complex_eq [NormedSpace ℂ E] [FiniteDimensional ℂ E] (a : ℂˣ) :
    distribHaarChar E a = ‖(a : ℂ)‖₊ ^ finrank ℝ E := by
  have h : DistribSMul.toLinearMap ℝ E a =
      ((a : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)).restrictScalars ℝ := by
    ext; rfl
  rw [distribHaarChar_eq_nnnorm_det, h, LinearMap.det_restrictScalars]
  ext
  simp [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, finrank_real_of_complex, pow_mul,
    pow_right_comm]

end Archimedean

open Measure in
/-- The action of `g` preserves a regular additive Haar measure exactly when the distributive Haar
character of `g` is `1`. -/
theorem Measure.map_smul_eq_self_iff_distribHaarChar_eq_one (g : G) :
    μ.map (g • ·) = μ ↔ distribHaarChar A g = 1 := by
  rw [map_smul_eq_inv_distribHaarChar_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_one, one_smul]⟩
  have h1 : addHaarScalarFactor ((distribHaarChar A g)⁻¹ • μ) μ = addHaarScalarFactor μ μ := by
    simp only [h]
  rw [addHaarScalarFactor_smul, addHaarScalarFactor_self, smul_eq_mul, mul_one] at h1
  exact inv_eq_one.mp h1

omit [μ.Regular] in
open Measure in
/-- An element of Haar character `1` preserves every additive Haar measure on a σ-compact group.
No regularity of `μ` is assumed. -/
theorem Measure.measurePreserving_smul_of_distribHaarChar_eq_one [SigmaCompactSpace A]
    {g : G} (hg : distribHaarChar A g = 1) : MeasurePreserving (g • · : A → A) μ μ := by
  have he : MeasurableEmbedding (g • · : A → A) := (Homeomorph.smul g).measurableEmbedding
  -- By uniqueness of Haar measure, `g⁻¹ • ·` does not change the measure of a set with compact
  -- closure.
  have key (s : Set A) (hs : IsCompact (closure s)) : μ ((g • ·) ⁻¹' s) = μ s := by
    have h := measure_isAddInvariant_eq_smul_of_isCompact_closure (DomMulAct.mk (g⁻¹) • μ) μ hs
    rw [addHaarScalarFactor_smul_eq_distribHaarChar, map_inv (distribHaarChar A), hg, inv_one,
      one_smul, domSMul_apply] at h
    rw [Set.preimage_smul]
    simpa only [DomMulAct.mk_inv, DomMulAct.symm_mk_inv, Equiv.symm_apply_apply] using h
  -- Both measures agree on each piece of the compact covering of `A`.
  refine ⟨he.measurable, (ext_iff_of_iUnion_eq_univ (iUnion_compactCovering A)).mpr fun n ↦ ?_⟩
  ext t ht
  rw [restrict_apply ht, restrict_apply ht, he.map_apply, ← key _
    ((isCompact_compactCovering A n).closure_of_subset Set.inter_subset_right)]

end MeasureTheory
