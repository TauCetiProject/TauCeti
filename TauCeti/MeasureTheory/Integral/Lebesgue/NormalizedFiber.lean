/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Recovering a finite measure from normalized restrictions to fibers

Suppose that the sampling measure `ρ` and a finite measure `ν` give
a label the same law. If the fiber has positive `ν`-mass at almost
every point sampled under `ρ`, the integral of the normalized restrictions
of `ν` to the fibers recovers `ν`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {ρ ν : Measure X} [IsFiniteMeasure ν] {a : X → Y}

/-- If the label laws agree and the fibers have positive `ν`-mass almost
everywhere under `ρ`, averaging the normalized restrictions of the finite
measure `ν` to those fibers recovers `ν` on any set. -/
theorem lintegral_measure_inter_fiber_div_eq_of_map_eq (ha : Measurable a)
    (he : ρ.map a = ν.map a) (hne : ∀ᵐ x ∂ρ, ν (a ⁻¹' {a x}) ≠ 0) (s : Set X) :
    ∫⁻ x, ν (s ∩ a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) ∂ρ = ν s := by
  have hle : (ν.restrict s).map a ≤ ν.map a := Measure.map_mono Measure.restrict_le_self ha
  calc
    _ = ∫⁻ x, ((ν.restrict s).map a).rnDeriv (ν.map a) (a x) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hne] with x hx
      have hmx : ν.map a {a x} ≠ 0 := by
        rwa [Measure.map_apply ha (measurableSet_singleton _)]
      rw [Measure.rnDeriv_eq_measure_singleton_div hmx (measure_ne_top _ _),
        Measure.map_apply ha (measurableSet_singleton _),
        Measure.map_apply ha (measurableSet_singleton _),
        Measure.restrict_apply (ha (measurableSet_singleton _)), inter_comm]
    _ = ν s := by
      rw [← lintegral_map (Measure.measurable_rnDeriv _ _) ha, he,
        Measure.lintegral_rnDeriv hle.absolutelyContinuous, Measure.map_apply ha MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]

end MeasureTheory
