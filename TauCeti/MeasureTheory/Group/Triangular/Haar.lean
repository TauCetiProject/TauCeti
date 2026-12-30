/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Topology.Algebra.Group.Triangular.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Haar measure on the triangular group

The group of matrices `[[1, a, b], [0, exp τ, d], [0, 0, 1]]` is unimodular.
Its Haar measure in these coordinates is `exp (-τ) da db dd dτ`, with the conventions of
Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1, §5.1.1.

Under left translation by `g`, the `d)-coordinate scales by `exp g.τ`. The two entries
`a` and `b` are translated on each fibre over `(τ, d)`. The density compensates for the
scaling as `τ` increases by `g.τ`. Reflection across the anti-diagonal exchanges `a` and `d`,
preserves the density, and converts left translations to right translations.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.TriangularGroup

/-- The measurable structure is the Borel structure of the matrix coordinates. -/
noncomputable instance : MeasurableSpace TriangularGroup := borel _

instance : BorelSpace TriangularGroup := ⟨rfl⟩

/-- The measure with density `exp (-τ)` relative to Lebesgue measure in the matrix coordinates. -/
noncomputable def haar : Measure TriangularGroup :=
  (volume.withDensity fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
    ENNReal.ofReal (Real.exp (-p.1.1))).map coordsHomeomorph.symm

/-- Haar measure expressed as a weighted product Lebesgue measure in the matrix coordinates. -/
@[simp]
theorem map_coordsHomeomorph_haar :
    haar.map coordsHomeomorph =
      volume.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-p.1.1))) := by
  rw [haar, Measure.map_map coordsHomeomorph.continuous.measurable
    coordsHomeomorph.symm.continuous.measurable, coordsHomeomorph.self_comp_symm, Measure.map_id]

private theorem measurePreserving_leftCoordinates (g : TriangularGroup) :
    MeasurePreserving
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((g.τ + p.1.1, Real.exp g.τ * p.1.2 + g.d),
          p.2 + (g.a * Real.exp p.1.1, g.b + g.a * p.1.2)))
      (volume.withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1.1)))
      (volume.withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1.1))) := by
  -- The affine change on the base has reciprocal Jacobian exp (-g.τ).
  have hbase : MeasurePreserving
      (Prod.map (g.τ + ·) (fun d : ℝ ↦ Real.exp g.τ * d + g.d)) volume
      (ENNReal.ofReal (Real.exp (-g.τ)) • volume) := by
    refine ⟨by fun_prop, ?_⟩
    simp only [Measure.volume_eq_prod]
    rw [← Measure.map_prod_map volume volume (measurable_const_add g.τ)
      (by fun_prop : Measurable fun d : ℝ ↦ Real.exp g.τ * d + g.d),
      map_add_left_eq_self, map_volume_mul_add (Real.exp_pos _).ne', ← Real.exp_neg,
      abs_of_pos (Real.exp_pos _), Measure.prod_smul_right]
  -- The other two entries are translated by a vector depending on the base.
  have hskew := hbase.skew_product (μc := (volume : Measure (ℝ × ℝ))) (μd := volume)
    (g := fun q z ↦ z + (g.a * Real.exp q.1, g.b + g.a * q.2))
    (by fun_prop) (Filter.Eventually.of_forall fun q ↦ by
      rw [Measure.volume_eq_prod]
      exact ((measurePreserving_add_right volume (g.a * Real.exp q.1)).prod
        (measurePreserving_add_right volume (g.b + g.a * q.2))).map_eq)
  dsimp only [Prod.map] at hskew
  simp only [Measure.prod_smul_left, ← Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ)] at hskew
  have hw : Measurable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (-p.1.1))) := by
    fun_prop
  refine ⟨hskew.measurable, Measure.map_withDensity_eq_withDensity
    (μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ)))) (ν := volume)
    (jac := fun _ ↦ ENNReal.ofReal (Real.exp g.τ)) hskew.measurable.aemeasurable
    aemeasurable_const hw.aemeasurable ?_ ?_⟩
  · rw [withDensity_const, Measure.map_smul _ hskew.measurable.aemeasurable,
      hskew.map_eq, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]
  · exact Filter.Eventually.of_forall fun p ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

/-- Left translations preserve the measure with density `exp (-τ)`. -/
instance : haar.IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  have hcoords := coordsHomeomorph.symm.continuous.measurable.measurePreserving
    (volume.withDensity fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (-p.1.1)))
  exact (hcoords.of_semiconj (measurePreserving_leftCoordinates g) (fun p ↦ by
    ext <;> simp [add_comm, add_left_comm, add_assoc]) (measurable_const_mul g)).map_eq

private def reflect (g : TriangularGroup) : TriangularGroup := ⟨g.d, g.b, g.a, g.τ⟩

private theorem reflect_mul (g h : TriangularGroup) :
    reflect (g * h) = reflect h * reflect g := by
  ext <;> simp [reflect, add_comm, mul_comm]

private theorem measurePreserving_reflect : MeasurePreserving reflect haar haar := by
  let e := Equiv.prodProdProdComm ℝ ℝ ℝ ℝ
  have he : MeasurePreserving e volume volume := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_prodProdProdComm (volume : Measure ℝ) volume volume volume
  have hw : Measurable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (-p.1.1))) := by
    fun_prop
  have hweighted : MeasurePreserving e
      (volume.withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1.1)))
      (volume.withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1.1))) := by
    refine ⟨he.measurable, ?_⟩
    simpa only [he.map_eq, Function.comp_def, e, Equiv.prodProdProdComm_apply] using
      Measure.map_withDensity_comp (μ := volume) he.measurable.aemeasurable hw.aemeasurable
  have hcoords := coordsHomeomorph.symm.continuous.measurable.measurePreserving
    (volume.withDensity fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (-p.1.1)))
  have hr : Measurable reflect := by
    unfold reflect
    simpa only [Function.comp_def, e, Equiv.prodProdProdComm_apply, coordsHomeomorph_apply,
      coordsHomeomorph_symm_apply] using
      coordsHomeomorph.symm.continuous.measurable.comp
        (he.measurable.comp coordsHomeomorph.continuous.measurable)
  exact hcoords.of_semiconj hweighted
    (fun p ↦ by simp [e, Equiv.prodProdProdComm_apply, reflect]) hr

/-- Right translations preserve the same Haar density, so the triangular group is unimodular. -/
instance : haar.IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  exact (measurePreserving_reflect.of_semiconj (measurePreserving_mul_left haar (reflect g))
    (fun h ↦ by rw [reflect_mul]; rfl) (measurable_mul_const g)).map_eq

/-- The measure with density `exp (-τ)` is a Haar measure of the triangular group. -/
instance : haar.IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := by
    rw [haar]
    let := IsLocallyFiniteMeasure.withDensity_ofReal
      (μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))))
      (f := fun p ↦ Real.exp (-p.1.1)) (by fun_prop)
    exact Measure.IsFiniteMeasureOnCompacts.map _ coordsHomeomorph.symm
  toIsOpenPosMeasure := by
    rw [haar]
    have hpos : (volume.withDensity fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ENNReal.ofReal (Real.exp (-p.1.1))).IsOpenPosMeasure :=
      (withDensity_absolutelyContinuous' (μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))))
        (by fun_prop)
        (Filter.Eventually.of_forall fun p ↦
          (ENNReal.ofReal_pos.mpr (Real.exp_pos (-p.1.1))).ne')).isOpenPosMeasure
    exact coordsHomeomorph.symm.continuous.isOpenPosMeasure_map coordsHomeomorph.symm.surjective

end TauCeti.TriangularGroup
