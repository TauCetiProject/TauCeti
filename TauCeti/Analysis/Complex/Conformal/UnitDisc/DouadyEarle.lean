/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.UnitDisc.ConformalBarycenter
public import TauCeti.Analysis.Complex.Poisson.HarmonicMeasure
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.HarmonicMeasure
import all TauCeti.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The interior Douady–Earle extension

At a point `z` in the open unit disc, the extension of a circle homeomorphism `φ` is
the conformal barycenter of the pushforward by `φ` of harmonic measure at `z`.
Transport of harmonic measure gives naturality under precomposition. For postcomposition,
compose the disc automorphism with one that sends the image of the barycenter to zero.
The composite's boundary mean vanishes by the original barycenter equation.
Complex conjugation transports harmonic measure and conjugates the barycenter field.

## Main declarations

* `Complex.UnitDisc.douadyEarle` is the pointwise extension into the open disc.
* `Complex.UnitDisc.douadyEarle_eq_iff` characterizes its value by the barycenter equation.
* `Complex.UnitDisc.douadyEarle_naturality` gives two-sided holomorphic naturality.
* `Complex.UnitDisc.douadyEarle_naturality_star` gives naturality under complex conjugation.

## References

Adrien Douady and Clifford J. Earle introduced the construction in
*Conformally natural extension of homeomorphisms of the circle*, Acta Mathematica 157 (1986),
23–48. [DOI 10.1007/BF02392590](https://doi.org/10.1007/BF02392590)

The public Lean reference constructs the interior value by the barycenter equation and uses
uniqueness to deduce naturality from the transformed equation.
[Interior construction][extension] [Reduction by uniqueness][uniqueness]
[Orientation comparisons and naturality][naturality]

The corresponding harmonic-measure transport appears in the same public reference.
[Basic.lean][harmonic-measure]

The vendored library carries the notice `Copyright 2026 Wu Xiaobin` and is distributed under
the Apache License, Version 2.0. [Complete license][license] [Vendoring record][provenance]

[extension]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Extension.lean#L225-L232
[uniqueness]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Extension.lean#L276-L290
[naturality]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Extension.lean#L338-L446
[harmonic-measure]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Basic.lean#L980
[license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/LICENSE
[provenance]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/UPSTREAM_PROVENANCE.md#L3-L10
-/

public section

open Complex MeasureTheory Set TauCeti
open scoped ComplexConjugate

namespace Complex.UnitDisc

private theorem nullSingletonClass_harmonicMeasure (z : UnitDisc) :
    NullSingletonClass z.harmonicMeasure := by
  rw [harmonicMeasure_def, circleDensityMeasure]
  refine Measure.nullSingletonClass_map_of_countable_preimage
    Circle.exp.continuous.measurable.aemeasurable fun ζ ↦ ?_
  convert (countable_singleton (ζ : ℂ)).preimage_circleMap 0 (R := 1) one_ne_zero using 1
  ext θ
  simp only [mem_preimage, mem_singleton_iff, circleMap_zero, Complex.ofReal_one, one_mul,
    ← Circle.coe_exp]
  exact Circle.coe_injective.eq_iff.symm

private theorem existsUnique_douadyEarle (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    ∃! w : UnitDisc, (z.harmonicMeasure.map φ).circleBarycenterField (w : ℂ) = 0 := by
  have hφ := φ.continuous.measurable.aemeasurable (μ := z.harmonicMeasure)
  let : NullSingletonClass z.harmonicMeasure := nullSingletonClass_harmonicMeasure z
  let : NullSingletonClass (z.harmonicMeasure.map φ) :=
    Measure.nullSingletonClass_map_of_injective hφ φ.injective
  obtain ⟨w, ⟨hw, hzero⟩, huniq⟩ :=
    (z.harmonicMeasure.map φ).existsUnique_circleBarycenterField_eq_zero
  exact ⟨UnitDisc.mk w hw, hzero, fun v hv ↦ coe_injective (huniq v ⟨v.norm_lt_one, hv⟩)⟩

/-- The interior Douady–Earle extension of a circle homeomorphism at a point of the open disc. -/
noncomputable def douadyEarle (φ : Circle ≃ₜ Circle) (z : UnitDisc) : UnitDisc :=
  (existsUnique_douadyEarle φ z).exists.choose

/-- The pushforward of harmonic measure by `φ` has vanishing conformal barycenter field at
the Douady–Earle value. -/
theorem circleBarycenterField_douadyEarle (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    (z.harmonicMeasure.map φ).circleBarycenterField (douadyEarle φ z : ℂ) = 0 :=
  (existsUnique_douadyEarle φ z).exists.choose_spec

/-- An interior point is the Douady–Earle value exactly when it solves the barycenter equation
for the pushforward of harmonic measure. -/
theorem douadyEarle_eq_iff (φ : Circle ≃ₜ Circle) (z w : UnitDisc) :
    douadyEarle φ z = w ↔ (z.harmonicMeasure.map φ).circleBarycenterField (w : ℂ) = 0 :=
  ⟨fun h ↦ h ▸ circleBarycenterField_douadyEarle φ z,
    (existsUnique_douadyEarle φ z).unique (circleBarycenterField_douadyEarle φ z)⟩

/-- Precomposing and postcomposing the circle homeomorphism by boundary actions of disc
automorphisms acts on its interior Douady–Earle extension by the same compositions. -/
theorem douadyEarle_naturality (φ : Circle ≃ₜ Circle) (g h : unitDiscAut) (z : UnitDisc) :
    douadyEarle (((Homeomorph.smul h).trans φ).trans (Homeomorph.smul g)) z =
      g • douadyEarle φ (h • z) := by
  rw [douadyEarle_eq_iff]
  change (z.harmonicMeasure.map ((fun ζ : Circle ↦ g • ζ) ∘
    (φ ∘ (fun ζ : Circle ↦ h • ζ)))).circleBarycenterField _ = 0
  have hφ := φ.continuous.measurable
  have hg : Measurable (fun ζ : Circle ↦ g • ζ) := measurable_const_smul g
  have hh : Measurable (fun ζ : Circle ↦ h • ζ) := measurable_const_smul h
  rw [← Measure.map_map hg (hφ.comp hh), ← Measure.map_map hφ hh, map_smul_harmonicMeasure]
  let μ := (h • z).harmonicMeasure.map φ
  let w := douadyEarle φ (h • z)
  let e := unitDiscAutEquivProd.symm (1, g • w)
  have hcenter : (unitDiscAutEquivProd (e * g)).2 = w :=
    (unitDiscAutEquivProd_snd_eq_iff_smul_eq_zero (e * g) w).2 (by
      rw [mul_smul]
      exact unitDiscAutEquivProd_symm_smul_snd (1, g • w))
  change (μ.map (fun ζ : Circle ↦ g • ζ)).circleBarycenterField (↑(g • w)) = 0
  calc
    _ = ∫ ζ : Circle, ((e • ζ : Circle) : ℂ) ∂μ.map (fun ζ : Circle ↦ g • ζ) := by
      rw [integral_unitDiscAut_smul_circle]
      simp only [e, Equiv.apply_symm_apply, Circle.coe_one, one_mul]
    _ = ∫ ζ : Circle, (((e * g) • ζ : Circle) : ℂ) ∂μ := by
      rw [(measurableEmbedding_const_smul g).integral_map]
      simp only [mul_smul]
    _ = 0 := by
      rw [integral_unitDiscAut_smul_circle, hcenter]
      rw [show μ.circleBarycenterField w = 0 from
        circleBarycenterField_douadyEarle φ (h • z), mul_zero]

/-- Conjugating the circle homeomorphism by complex conjugation also conjugates its interior
Douady–Earle extension. On `Circle`, complex conjugation is inversion. -/
theorem douadyEarle_naturality_star (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    douadyEarle (((Homeomorph.inv Circle).trans φ).trans (Homeomorph.inv Circle)) z =
      star (douadyEarle φ (star z)) := by
  rw [douadyEarle_eq_iff]
  change (z.harmonicMeasure.map ((Inv.inv : Circle → Circle) ∘
    (φ ∘ Inv.inv))).circleBarycenterField _ = 0
  have hφ := φ.continuous.measurable
  have hc : Measurable (Inv.inv : Circle → Circle) := measurable_inv
  rw [← Measure.map_map hc (hφ.comp hc), ← Measure.map_map hφ hc, map_inv_harmonicMeasure]
  let μ := (star z).harmonicMeasure.map φ
  let w := douadyEarle φ (star z)
  change (μ.map Inv.inv).circleBarycenterField (↑(star w)) = 0
  calc
    _ = ∫ ζ : Circle, conj (((ζ : ℂ) - w) / (1 - conj (w : ℂ) * (ζ : ℂ))) ∂μ := by
      rw [Measure.circleBarycenterField_def, measurableEmbedding_inv.integral_map]
      simp only [coe_star, Circle.coe_inv_eq_conj, map_div₀, map_sub, map_one, map_mul]
    _ = conj (μ.circleBarycenterField (w : ℂ)) := by
      rw [integral_conj, Measure.circleBarycenterField_def]
    _ = 0 := by
      rw [show μ.circleBarycenterField w = 0 from
        circleBarycenterField_douadyEarle φ (star z), map_zero]

end Complex.UnitDisc
