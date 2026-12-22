/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.UnitDisc.ConformalBarycenter
public import TauCeti.Analysis.Complex.Poisson.HarmonicMeasure
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.HarmonicMeasure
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

* `Homeomorph.douadyEarle` is the pointwise extension into the open disc.
* `Homeomorph.douadyEarle_eq_iff` characterizes its value by the barycenter equation.
* `Homeomorph.douadyEarle_refl` and `Homeomorph.douadyEarle_smul` recover the identity and
  disc automorphisms from their boundary actions.
* `Homeomorph.douadyEarle_naturality` gives two-sided holomorphic naturality.
* `Homeomorph.douadyEarle_naturality_star` gives naturality under complex conjugation.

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

open Complex MeasureTheory TauCeti
open scoped ComplexConjugate

namespace Homeomorph

private theorem existsUnique_douadyEarle (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    ∃! w : UnitDisc, (z.harmonicMeasure.map φ).circleBarycenterField (w : ℂ) = 0 := by
  let : NullSingletonClass (z.harmonicMeasure.map φ) :=
    Measure.nullSingletonClass_map_of_injective φ.continuous.measurable.aemeasurable φ.injective
  obtain ⟨w, ⟨hw, hzero⟩, huniq⟩ :=
    (z.harmonicMeasure.map φ).existsUnique_circleBarycenterField_eq_zero
  exact ⟨UnitDisc.mk w hw, hzero, fun v hv ↦ UnitDisc.coe_injective (huniq v ⟨v.norm_lt_one, hv⟩)⟩

/-- The interior Douady–Earle extension of a circle homeomorphism at a point of the open disc. -/
noncomputable def douadyEarle (φ : Circle ≃ₜ Circle) (z : UnitDisc) : UnitDisc :=
  (existsUnique_douadyEarle φ z).choose

/-- The pushforward of harmonic measure by `φ` has vanishing conformal barycenter field at
the Douady–Earle value. -/
@[simp] theorem circleBarycenterField_douadyEarle (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    (z.harmonicMeasure.map φ).circleBarycenterField (φ.douadyEarle z : ℂ) = 0 :=
  (existsUnique_douadyEarle φ z).choose_spec.1

/-- An interior point is the Douady–Earle value exactly when it solves the barycenter equation
for the pushforward of harmonic measure. -/
theorem douadyEarle_eq_iff (φ : Circle ≃ₜ Circle) (z w : UnitDisc) :
    φ.douadyEarle z = w ↔ (z.harmonicMeasure.map φ).circleBarycenterField (w : ℂ) = 0 :=
  (existsUnique_douadyEarle φ z).choose_eq_iff

private theorem circleBarycenterField_harmonicMeasure_self (z : UnitDisc) :
    z.harmonicMeasure.circleBarycenterField (z : ℂ) = 0 := by
  let e := unitDiscAutEquivProd.symm (1, z)
  have he : e • z = 0 := unitDiscAutEquivProd_symm_smul_snd (1, z)
  apply (integral_unitDiscAut_smul_circle_eq_zero_iff e z.harmonicMeasure he).1
  rw [← z.integral_harmonicMeasure_smul e (fun ζ : Circle ↦ (ζ : ℂ)), he]
  simpa only [pow_one, UnitDisc.coe_zero] using (0 : UnitDisc).integral_harmonicMeasure_pow 1

/-- The Douady–Earle extension of the identity is the identity on the open disc. -/
@[simp] theorem douadyEarle_refl (z : UnitDisc) : (Homeomorph.refl Circle).douadyEarle z = z := by
  rw [douadyEarle_eq_iff, Homeomorph.refl_apply, Measure.map_id]
  exact circleBarycenterField_harmonicMeasure_self z

/-- The Douady–Earle extension of a disc automorphism's boundary action recovers its interior
action. -/
@[simp] theorem douadyEarle_smul (g : unitDiscAut) (z : UnitDisc) :
    (Homeomorph.smul g).douadyEarle z = g • z := by
  have hsmul : ((Homeomorph.smul g : Circle ≃ₜ Circle) : Circle → Circle) = fun ζ ↦ g • ζ :=
    funext (Homeomorph.smul_apply g)
  rw [douadyEarle_eq_iff, hsmul, UnitDisc.map_smul_harmonicMeasure]
  exact circleBarycenterField_harmonicMeasure_self (g • z)

/-- Precomposing and postcomposing the circle homeomorphism by boundary actions of disc
automorphisms acts on its interior Douady–Earle extension by the same compositions. -/
theorem douadyEarle_naturality (φ : Circle ≃ₜ Circle) (g h : unitDiscAut) (z : UnitDisc) :
    (((Homeomorph.smul h).trans φ).trans (Homeomorph.smul g)).douadyEarle z =
      g • φ.douadyEarle (h • z) := by
  have hcomp : ⇑(((Homeomorph.smul h).trans φ).trans (Homeomorph.smul g)) =
      (fun ζ : Circle ↦ g • ζ) ∘ (φ ∘ (fun ζ : Circle ↦ h • ζ)) := by
    funext ζ
    simp only [Homeomorph.trans_apply, Homeomorph.smul_apply, Function.comp_apply]
  have hφ := φ.continuous.measurable
  have hg : Measurable (fun ζ : Circle ↦ g • ζ) := measurable_const_smul g
  have hh : Measurable (fun ζ : Circle ↦ h • ζ) := measurable_const_smul h
  rw [douadyEarle_eq_iff, hcomp, ← Measure.map_map hg (hφ.comp hh), ← Measure.map_map hφ hh,
    UnitDisc.map_smul_harmonicMeasure]
  let μ := (h • z).harmonicMeasure.map φ
  let w := φ.douadyEarle (h • z)
  let f := unitDiscAutEquivProd.symm (1, g • w)
  have hf : f • (g • w) = 0 := unitDiscAutEquivProd_symm_smul_snd (1, g • w)
  have hfg : (f * g) • w = 0 := by simpa only [mul_smul] using hf
  apply (integral_unitDiscAut_smul_circle_eq_zero_iff f (μ.map (fun ζ ↦ g • ζ)) hf).1
  rw [(measurableEmbedding_const_smul g).integral_map]
  simpa only [mul_smul] using
    (integral_unitDiscAut_smul_circle_eq_zero_iff (f * g) μ hfg).2
      (circleBarycenterField_douadyEarle φ (h • z))

/-- Conjugating the circle homeomorphism by complex conjugation also conjugates its interior
Douady–Earle extension. On `Circle`, complex conjugation is inversion. -/
theorem douadyEarle_naturality_star (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    (((Homeomorph.inv Circle).trans φ).trans (Homeomorph.inv Circle)).douadyEarle z =
      star (φ.douadyEarle (star z)) := by
  have hcomp : ⇑(((Homeomorph.inv Circle).trans φ).trans (Homeomorph.inv Circle)) =
      (Inv.inv : Circle → Circle) ∘ (φ ∘ Inv.inv) := by
    funext ζ
    simp only [Homeomorph.trans_apply, Homeomorph.coe_inv, Function.comp_apply]
  have hφ := φ.continuous.measurable
  have hc : Measurable (Inv.inv : Circle → Circle) := measurable_inv
  rw [douadyEarle_eq_iff, hcomp, ← Measure.map_map hc (hφ.comp hc), ← Measure.map_map hφ hc,
    UnitDisc.map_inv_harmonicMeasure]
  let μ := (star z).harmonicMeasure.map φ
  let w := φ.douadyEarle (star z)
  calc
    _ = ∫ ζ : Circle, conj (((ζ : ℂ) - w) / (1 - conj (w : ℂ) * (ζ : ℂ))) ∂μ := by
      rw [Measure.circleBarycenterField_def, measurableEmbedding_inv.integral_map]
      simp only [μ, w, UnitDisc.coe_star, Circle.coe_inv_eq_conj, map_div₀,
        map_sub, map_one, map_mul]
    _ = conj (μ.circleBarycenterField (w : ℂ)) := by
      rw [integral_conj, Measure.circleBarycenterField_def]
    _ = 0 := by
      rw [show μ.circleBarycenterField w = 0 from
        circleBarycenterField_douadyEarle φ (star z), map_zero]

end Homeomorph
