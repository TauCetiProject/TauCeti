/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.Algebra.Group.Basic

/-!
# The Haar scaling factor of an automorphism

For a continuous automorphism `φ` of a locally compact group, `MeasureTheory.mulEquivHaarChar φ` is
the factor by which `φ` scales regular Haar measures. This file records how it scales measures of
preimages and images.

* For a regular Haar measure, preimages of any set under the `n`th inverse iterate of `D` scale its
  measure by `(mulEquivHaarChar D)^n` (`MeasureTheory.Measure.measure_preimage_iterate_symm`).
* For a regular Haar measure, the image of any set under `φ` has measure `mulEquivHaarChar φ` times
  its measure (`MeasureTheory.Measure.measure_image_eq_mulEquivHaarChar_mul`).
* The factor for the right Haar measure `m.inv` is the same as for the left Haar measure `m`
  (`MeasureTheory.mulEquivHaarChar_smul_map_inv`).
* Automorphisms that correspond to each other under an isomorphism of topological groups have the
  same factor (`MeasureTheory.mulEquivHaarChar_eq_of_semiconj`).
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] [m.Regular]

/-- The inverse iterate scales preimage measures by a power of the Haar factor. -/
theorem MeasureTheory.Measure.measure_preimage_iterate_symm (D : V ≃ₜ* V) (A : Set V) (n : ℕ) :
    m (D.symm^[n] ⁻¹' A) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m A := by
  rw [Set.preimage_iterate_eq]
  refine TauCeti.apply_iterate_eq_pow_mul (h := fun s ↦ m s) ?_ n A
  intro s
  have h := mulEquivHaarChar_smul_preimage m (X := D.symm ⁻¹' s) D
  rw [← preimage_comp, D.symm_comp_self, preimage_id, ENNReal.smul_def, smul_eq_mul] at h
  exact h.symm

/-- **A continuous automorphism scales measures of images by its Haar factor**:
`m (φ '' X) = mulEquivHaarChar φ * m X` for a regular Haar measure `m`. This is the case `n = 1` of
`MeasureTheory.measure_image_iterate_mulEquiv`, stated without iterates and with an additive
version. -/
@[to_additive measure_image_eq_addEquivAddHaarChar_mul
/-- **A continuous additive automorphism scales measures of images by its Haar factor**:
`m (φ '' X) = addEquivAddHaarChar φ * m X` for a regular additive Haar measure `m`. -/]
theorem MeasureTheory.Measure.measure_image_eq_mulEquivHaarChar_mul (φ : V ≃ₜ* V) (X : Set V) :
    m (φ '' X) = mulEquivHaarChar φ * m X := by
  rw [← mulEquivHaarChar_smul_preimage m (X := φ '' X) φ, preimage_image_eq _ φ.injective,
    ENNReal.smul_def, smul_eq_mul]

/-- **A continuous automorphism scales right Haar measures by its Haar factor**: the factor of `φ`
for the right Haar measure `m.inv` is the same as for the regular left Haar measure `m`. -/
@[to_additive addEquivAddHaarChar_smul_map_neg
/-- **A continuous additive automorphism scales right Haar measures by its Haar factor**: the factor
of `φ` for the right Haar measure `m.neg` is the same as for the regular left Haar measure `m`. -/]
theorem MeasureTheory.mulEquivHaarChar_smul_map_inv (φ : V ≃ₜ* V) :
    mulEquivHaarChar φ • m.inv.map φ = m.inv := by
  have hcomm : m.inv.map φ = (m.map φ).inv := by
    simp only [Measure.inv_def]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  conv_rhs => rw [← mulEquivHaarChar_smul_map m φ]
  rw [hcomm, Measure.inv_def, Measure.inv_def, Measure.map_smul _ measurable_inv.aemeasurable]

/-- **The Haar factor is invariant under isomorphisms**: if an isomorphism `e : V ≃ₜ* W` carries the
automorphism `φ` of `V` to the automorphism `ψ` of `W`, then `φ` and `ψ` scale Haar measures by the
same factor. -/
@[to_additive addEquivAddHaarChar_eq_of_semiconj
/-- **The Haar factor is invariant under isomorphisms**: if an isomorphism `e : V ≃ₜ+ W` carries the
automorphism `φ` of `V` to the automorphism `ψ` of `W`, then `φ` and `ψ` scale Haar measures by the
same factor. -/]
theorem MeasureTheory.mulEquivHaarChar_eq_of_semiconj {W : Type*} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [LocallyCompactSpace W] [MeasurableSpace W] [BorelSpace W] (e : V ≃ₜ* W)
    {φ : V ≃ₜ* V} {ψ : W ≃ₜ* W} (h : Function.Semiconj e φ ψ) :
    mulEquivHaarChar φ = mulEquivHaarChar ψ := by
  have : ((haar : Measure V).map e).Regular := Regular.map e.toHomeomorph
  have he : Measurable e := by fun_prop
  -- Push `mulEquivHaarChar φ • haar.map φ = haar` forward along `e`.
  have hφ := congrArg (Measure.map e) (mulEquivHaarChar_smul_map (haar : Measure V) φ)
  rw [Measure.map_smul _ he.aemeasurable, Measure.map_map he (by fun_prop), h.comp_eq,
    ← Measure.map_map (by fun_prop) he] at hφ
  rw [mulEquivHaarChar_eq ((haar : Measure V).map e) ψ]
  conv_rhs => enter [1]; rw [← hφ]
  rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]
