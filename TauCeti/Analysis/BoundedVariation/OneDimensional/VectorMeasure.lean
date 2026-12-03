/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
public import TauCeti.Analysis.BoundedVariation.VectorMeasure
import Mathlib.Analysis.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.Operations

/-!
# The derivative measure on the line is the classical derivative measure

For `f : ℝ → ℝ` of bounded variation on the whole line, Mathlib's
`BoundedVariationOn.vectorMeasure` is the signed measure with
`hf.vectorMeasure (Ioc a b) = f.rightLim b - f.rightLim a`. On the other hand, on every open
set `Ω ⊆ ℝ` the function `f` has a distributional derivative measure
`TauCeti.derivativeMeasure volume Ω f`, a vector measure on the subtype `Ω`. This file proves
that the two agree: the push-forward of the distributional derivative along the inclusion of `Ω`
is the restriction of the classical derivative measure to `Ω`
(`BoundedVariationOn.map_derivativeMeasure`), so on the whole line it is the classical
derivative measure itself (`BoundedVariationOn.map_derivativeMeasure_top`). In particular the
atom of `Df` at a point is the jump `f(x⁺) - f(x⁻)`
(`BoundedVariationOn.derivativeMeasure_singleton`), whatever value `f` takes at `x`.

Together with `BoundedVariationOn.map_variationMeasure`, which identifies the variation
measures in the same way, this describes the whole derivative `Df = σ_f |Df|` of a
function of bounded variation on the line by the classical Stieltjes data of `f`.

The proof is uniqueness of the derivative measure (`TauCeti.eq_derivativeMeasure`): the classical
measure, restricted to `Ω` and read on the subtype, represents the distributional derivative of
`f` on `Ω` by the integration by parts formula
`BoundedVariationOn.integral_deriv_smul_eq_neg_integral_vectorMeasure`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (functions of one variable), Theorem 3.28.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti ContinuousLinearMap
open scoped Distributions

namespace BoundedVariationOn

variable {f : ℝ → ℝ}

/-- **The distributional derivative on the line is the classical derivative measure.** For `f` of
bounded variation on the whole line and an open set `Ω ⊆ ℝ`, the push-forward of the derivative
measure `Df` on `Ω` along the inclusion of `Ω` is the restriction to `Ω` of Mathlib's derivative
measure `hf.vectorMeasure`. -/
theorem map_derivativeMeasure (hf : BoundedVariationOn f univ) (Ω : Opens ℝ) :
    (derivativeMeasure volume Ω f).map ((↑) : Ω → ℝ) = hf.vectorMeasure.restrict Ω := by
  have hΩ : MeasurableSet (Ω : Set ℝ) := Ω.isOpen.measurableSet
  have hemb : MeasurableEmbedding ((↑) : Ω → ℝ) := MeasurableEmbedding.subtypeVal hΩ
  rcases isEmpty_or_nonempty Ω with hempty | ⟨⟨x₀⟩⟩
  · rw [VectorMeasure.eq_zero_of_isEmpty (derivativeMeasure volume Ω f), VectorMeasure.map_zero,
      show (Ω : Set ℝ) = ∅ from Set.eq_empty_of_isEmpty _, VectorMeasure.restrict_empty]
  -- Read the restriction of the classical measure on the subtype, through a measurable map
  -- `g : ℝ → Ω` that is the identity on `Ω`.
  classical
  let g : ℝ → Ω := fun x => if h : x ∈ Ω then ⟨x, h⟩ else x₀
  have hg : Measurable g := Measurable.dite (f := id) measurable_id measurable_const hΩ
  set ν := (hf.vectorMeasure.restrict Ω).map g
  have hν : ν.map ((↑) : Ω → ℝ) = hf.vectorMeasure.restrict Ω := by
    ext t ht
    rw [VectorMeasure.map_apply _ hemb.measurable ht,
      VectorMeasure.map_apply _ hg (hemb.measurable ht),
      VectorMeasure.restrict_apply _ hΩ (hg (hemb.measurable ht)),
      VectorMeasure.restrict_apply _ hΩ ht]
    congr 1
    ext x
    by_cases hx : x ∈ Ω <;> simp [g, hx]
  have hloc : LocallyIntegrableOn f Ω volume :=
    (hf.memLp_top.locallyIntegrable le_top).locallyIntegrableOn _
  rw [← hν, ← eq_derivativeMeasure hloc fun ψ w => ?_]
  -- The component `⟪w, ν⟫` of the real measure `ν` is `w • ν`.
  have hcomp : VectorMeasure.mapRangeL (innerSL ℝ w) ν = w • ν := by
    ext s
    simp [VectorMeasure.mapRangeL_apply, mul_comm]
  have hlineDeriv (x : ℝ) : lineDeriv ℝ (ψ : ℝ → ℝ) x w = w * deriv ψ x := by
    rw [((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv,
      smul_eq_mul]
  -- Integrals against `ν` on `Ω` are integrals against the classical measure on `ℝ`.
  have hint : ∫ᵛ x, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; ν] =
      ∫ᵛ x, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; hf.vectorMeasure] := by
    rw [← hemb.integral_map_vectorMeasure (f := (ψ : ℝ → ℝ)), hν]
    exact VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hΩ
      fun x hx => ψ.zero_on_compl hx
  have hparts := hf.integral_deriv_smul_eq_neg_integral_vectorMeasure
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
  -- On real scalars the pairing `lsmul` of `hparts` is multiplication.
  have hB : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp
  simp_rw [smul_eq_mul, hB] at hparts
  simp_rw [hcomp, VectorMeasure.integral_smul_vectorMeasure, hint, hlineDeriv, mul_assoc,
    integral_const_mul, hparts, smul_eq_mul, mul_neg]

/-- **The derivative measure on the line**: on the whole line, the push-forward of the derivative
measure `Df` along the inclusion of `⊤` is Mathlib's derivative measure `hf.vectorMeasure`. -/
theorem map_derivativeMeasure_top (hf : BoundedVariationOn f univ) :
    (derivativeMeasure volume ⊤ f).map ((↑) : (⊤ : Opens ℝ) → ℝ) = hf.vectorMeasure := by
  rw [hf.map_derivativeMeasure, Opens.coe_top, VectorMeasure.restrict_univ]

/-- On any subset of an open domain, the derivative measure of a function of bounded variation
on the line is the classical derivative measure of its image in the line. -/
@[simp]
theorem derivativeMeasure_apply (hf : BoundedVariationOn f univ) (Ω : Opens ℝ) (s : Set Ω) :
    derivativeMeasure volume Ω f s = hf.vectorMeasure (Subtype.val '' s) := by
  have hΩ : MeasurableSet (Ω : Set ℝ) := Ω.isOpen.measurableSet
  have hemb : MeasurableEmbedding ((↑) : Ω → ℝ) := MeasurableEmbedding.subtypeVal hΩ
  by_cases hs : MeasurableSet s
  · have hs' : MeasurableSet (Subtype.val '' s) := hemb.measurableSet_image.2 hs
    have h := congr($(hf.map_derivativeMeasure Ω) (Subtype.val '' s))
    rwa [VectorMeasure.map_apply _ hemb.measurable hs',
      preimage_image_eq s Subtype.val_injective, VectorMeasure.restrict_apply _ hΩ hs',
      inter_eq_left.2 (image_subset_iff.2 fun x _ => x.property)] at h
  · rw [VectorMeasure.not_measurable _ hs,
      VectorMeasure.not_measurable _ (mt hemb.measurableSet_image.1 hs)]

/-- The atom of the derivative measure at a point is the jump of the function there: changing
only the value at the point does not change it. -/
theorem derivativeMeasure_singleton (hf : BoundedVariationOn f univ) (Ω : Opens ℝ) (x : Ω) :
    derivativeMeasure volume Ω f {x} = f.rightLim x - f.leftLim x := by
  rw [hf.derivativeMeasure_apply, image_singleton, hf.vectorMeasure_singleton]

end BoundedVariationOn
