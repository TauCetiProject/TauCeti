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
For complex conjugation, transport of harmonic measure gives the precomposition law and
conjugation of the barycenter field gives the postcomposition law.

## Main declarations

* `Homeomorph.douadyEarle` is the pointwise extension into the open disc.
* `Homeomorph.douadyEarle_eq_iff` characterizes its value by the barycenter equation.
* `Homeomorph.douadyEarle_naturality` gives two-sided holomorphic naturality.
* `Homeomorph.douadyEarle_precomp_inv` and `Homeomorph.douadyEarle_postcomp_inv` give
  precomposition and postcomposition by boundary inversion, respectively.
* `Homeomorph.douadyEarle_naturality_star` gives the combined law for complex conjugation.
* `Complex.UnitDisc.circleBarycenterField_harmonicMeasure_self` gives the barycenter equation
  for harmonic measure at its base point.
* `Complex.UnitDisc.douadyEarle_refl` and `Complex.UnitDisc.douadyEarle_smul` recover the identity
  and disc automorphisms from their boundary actions.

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

/-- Precomposing a circle homeomorphism by inversion conjugates the input of its interior
Douady–Earle extension. -/
theorem douadyEarle_precomp_inv (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    ((Homeomorph.inv Circle).trans φ).douadyEarle z = φ.douadyEarle (star z) := by
  have hcomp : ⇑((Homeomorph.inv Circle).trans φ) = φ ∘ Inv.inv := by
    funext ζ
    simp only [Homeomorph.trans_apply, Homeomorph.coe_inv, Function.comp_apply]
  rw [douadyEarle_eq_iff, hcomp, ← Measure.map_map φ.continuous.measurable measurable_inv,
    UnitDisc.map_inv_harmonicMeasure]
  exact circleBarycenterField_douadyEarle φ (star z)

/-- Postcomposing a circle homeomorphism by inversion conjugates the output of its interior
Douady–Earle extension. -/
theorem douadyEarle_postcomp_inv (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    (φ.trans (Homeomorph.inv Circle)).douadyEarle z = star (φ.douadyEarle z) := by
  have hcomp : ⇑(φ.trans (Homeomorph.inv Circle)) = Inv.inv ∘ φ := by
    funext ζ
    simp only [Homeomorph.trans_apply, Homeomorph.coe_inv, Function.comp_apply]
  rw [douadyEarle_eq_iff, hcomp, ← Measure.map_map measurable_inv φ.continuous.measurable,
    UnitDisc.coe_star, Measure.circleBarycenterField_map_inv, circleBarycenterField_douadyEarle,
    map_zero]

/-- Conjugating the circle homeomorphism by complex conjugation also conjugates its interior
Douady–Earle extension. On `Circle`, complex conjugation is inversion. -/
theorem douadyEarle_naturality_star (φ : Circle ≃ₜ Circle) (z : UnitDisc) :
    (((Homeomorph.inv Circle).trans φ).trans (Homeomorph.inv Circle)).douadyEarle z =
      star (φ.douadyEarle (star z)) := by
  rw [douadyEarle_postcomp_inv, douadyEarle_precomp_inv]

end Homeomorph

namespace Complex.UnitDisc

/-- The conformal-barycenter field of harmonic measure vanishes at its base point. -/
@[simp] theorem circleBarycenterField_harmonicMeasure_self (z : UnitDisc) :
    z.harmonicMeasure.circleBarycenterField (z : ℂ) = 0 := by
  let e := unitDiscAutEquivProd.symm (1, z)
  have he : e • z = 0 := unitDiscAutEquivProd_symm_smul_snd (1, z)
  apply (integral_unitDiscAut_smul_circle_eq_zero_iff e z.harmonicMeasure he).1
  rw [← z.integral_harmonicMeasure_smul e (fun ζ : Circle ↦ (ζ : ℂ)), he]
  simpa only [pow_one, UnitDisc.coe_zero] using (0 : UnitDisc).integral_harmonicMeasure_pow 1

/-- The Douady–Earle extension of the identity is the identity on the open disc. -/
@[simp] theorem douadyEarle_refl (z : UnitDisc) : (Homeomorph.refl Circle).douadyEarle z = z := by
  rw [Homeomorph.douadyEarle_eq_iff, Homeomorph.refl_apply, Measure.map_id]
  exact z.circleBarycenterField_harmonicMeasure_self

/-- The Douady–Earle extension of a disc automorphism's boundary action recovers its interior
action. -/
@[simp] theorem douadyEarle_smul (z : UnitDisc) (g : unitDiscAut) :
    (Homeomorph.smul g).douadyEarle z = g • z := by
  have hsmul : ((Homeomorph.smul g : Circle ≃ₜ Circle) : Circle → Circle) = fun ζ ↦ g • ζ :=
    funext (Homeomorph.smul_apply g)
  rw [Homeomorph.douadyEarle_eq_iff, hsmul, map_smul_harmonicMeasure]
  exact (g • z).circleBarycenterField_harmonicMeasure_self

end Complex.UnitDisc
