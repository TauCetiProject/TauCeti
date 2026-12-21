/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Conjugate
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear

/-!
# The conjugate of a Riemann surface

The conjugate of a Riemann surface uses `TauCeti.Conjugate` as its carrier, with the same points
and open sets. Its charts are the original charts followed by complex conjugation. A change of
coordinates in the conjugate atlas is
`conj ∘ f ∘ conj`, where `f` is the original change of coordinates on the corresponding overlap.
The identity on points reads as conjugation in the preferred charts. Its real differential
therefore anticommutes with multiplication by `i` and has determinant `-1`.

## Main declarations

* `TauCeti.Conjugate.conjugateChart` gives the charts of the conjugate complex atlas.
* `TauCeti.Conjugate.identityDiffeomorph` is the real smooth identity on points.
* `TauCeti.Conjugate.pullback_ofComplexManifold` gives the pullback of the conjugate
  surface's canonical almost complex structure as the negative of the original.
* `TauCeti.Conjugate.isOrientationReversingAt_identityDiffeomorph` shows that this
  identity reverses the canonical complex orientations at every point.

## References

* The conjugate surface is used in the action on marked structures.
  [TeichmullerGeometry §3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/1871f3adfe7873afd255935440ebcf62846c11e1/TauCetiRoadmap/TeichmullerGeometry/README.md#L483-L491)
* The chart and atlas construction follows `ConjugateRiemannAtlas.lean`.
  Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
  Released under Apache 2.0 license as described in the file LICENSE.
  [Public source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/ConjugateRiemannAtlas.lean)
  [License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

noncomputable section

open Set Filter
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti.Conjugate

variable {X : Type*} [TopologicalSpace X]

/-- A chart on the conjugate surface uses the original chart followed by complex conjugation. -/
def conjugateChart (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph (Conjugate X) ℂ :=
  toConjHomeomorph.symm.transOpenPartialHomeomorph
    (e.transHomeomorph Complex.conjCLE.toHomeomorph)

@[simp] theorem conjugateChart_source (e : OpenPartialHomeomorph X ℂ) :
    (conjugateChart e).source = ofConj ⁻¹' e.source := by
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_source,
    OpenPartialHomeomorph.transHomeomorph_source, coe_toConjHomeomorph_symm]

@[simp] theorem conjugateChart_target (e : OpenPartialHomeomorph X ℂ) :
    (conjugateChart e).target = conj ⁻¹' e.target := by
  rw [conjugateChart, Homeomorph.transOpenPartialHomeomorph_target,
    OpenPartialHomeomorph.transHomeomorph_target]
  rfl

@[simp] theorem conjugateChart_apply (e : OpenPartialHomeomorph X ℂ) (x : Conjugate X) :
    conjugateChart e x = conj (e (ofConj x)) := by
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_apply,
    OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, coe_toConjHomeomorph_symm,
    ContinuousLinearEquiv.coe_toHomeomorph, Complex.conjCLE_apply]

@[simp] theorem conjugateChart_symm_apply (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    (conjugateChart e).symm z = toConj (e.symm (conj z)) := by
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_symm_apply,
    OpenPartialHomeomorph.transHomeomorph_symm_apply, Homeomorph.symm_symm, Function.comp_apply,
    coe_toConjHomeomorph]
  rfl

variable [ChartedSpace ℂ X]

/-- The atlas on the conjugate surface consists of the conjugates of the original charts. -/
instance : ChartedSpace ℂ (Conjugate X) where
  atlas := conjugateChart '' atlas ℂ X
  chartAt x := conjugateChart (chartAt ℂ (ofConj x))
  mem_chart_source x := by
    rw [conjugateChart_source]
    exact mem_chart_source ℂ (ofConj x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas ℂ (ofConj x))

/-- The atlas of the conjugate surface is the image of the original atlas under conjugation. -/
theorem atlas_def : atlas ℂ (Conjugate X) = conjugateChart '' atlas ℂ X := (rfl)

/-- Conjugating a chart of the original atlas gives a chart of the conjugate atlas. -/
theorem conjugateChart_mem_atlas {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) :
    conjugateChart e ∈ atlas ℂ (Conjugate X) := by
  rw [atlas_def]
  exact mem_image_of_mem _ he

/-- The preferred chart at the corresponding point is the conjugate of the original chart. -/
@[simp] theorem chartAt_toConj (x : X) :
    chartAt ℂ (toConj x) = conjugateChart (chartAt ℂ x) := (rfl)

/-- The conjugate atlas of a Riemann surface is complex analytic. -/
instance [IsManifold 𝓘(ℂ) 1 X] : IsManifold 𝓘(ℂ) ω (Conjugate X) := by
  apply isManifold_of_contDiffOn
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ, atlas_def]
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  apply DifferentiableOn.contDiffOn _ (OpenPartialHomeomorph.open_source _)
  intro z hz
  have hz' : conj z ∈ (e.symm.trans e').source := by
    simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, conjugateChart_target, conjugateChart_source,
      conjugateChart_symm_apply, ofConj_toConj] using hz
  have h := contDiffAt_of_mem_contDiffGroupoid
    ((contDiffGroupoid 1 𝓘(ℂ)).compatible he he') hz'
  have htransition : ⇑((conjugateChart e).symm.trans (conjugateChart e')) =
      conj ∘ (e.symm.trans e') ∘ conj := by
    funext w
    simp only [OpenPartialHomeomorph.trans_apply, Function.comp_apply,
      conjugateChart_apply, conjugateChart_symm_apply, ofConj_toConj]
  rw [htransition]
  exact (differentiableAt_conj_conj_iff.mpr
    (h.differentiableAt one_ne_zero)).differentiableWithinAt

variable (X) in
/-- The identity on the underlying points is a real smooth diffeomorphism to the conjugate
surface. -/
def identityDiffeomorph : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Conjugate X :=
  toConjHomeomorph.toDiffeomorphOfChartAt Complex.conjCLE
    (fun x ↦ Eventually.of_forall fun y ↦ by
      simp only [coe_toConjHomeomorph, chartAt_toConj, conjugateChart_apply, ofConj_toConj,
        Complex.conjCLE_apply]) ∞

@[simp] theorem identityDiffeomorph_toHomeomorph :
    (identityDiffeomorph X).toHomeomorph = toConjHomeomorph := by
  rw [identityDiffeomorph, Homeomorph.toHomeomorph_toDiffeomorphOfChartAt]

@[simp] theorem coe_identityDiffeomorph :
    ⇑(identityDiffeomorph X) = toConj := by
  rw [← Diffeomorph.coe_toHomeomorph, identityDiffeomorph_toHomeomorph, coe_toConjHomeomorph]

@[simp] theorem coe_identityDiffeomorph_symm :
    ⇑(identityDiffeomorph X).symm = ofConj := by
  rw [← Diffeomorph.coe_toHomeomorph_symm, identityDiffeomorph_toHomeomorph,
    coe_toConjHomeomorph_symm]

private theorem writtenInExtChartAt_identityDiffeomorph_eventuallyEq_conj (x : X) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x (identityDiffeomorph X)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)] (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  simp only [coe_identityDiffeomorph, writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    chartAt_toConj]
  filter_upwards [(chartAt ℂ x).eventually_right_inverse (mem_chart_target ℂ x)] with z hz
  simp only [Function.comp_apply, conjugateChart_apply, ofConj_toConj, hz,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]

/-- In the preferred charts, the real differential of the identity to the conjugate surface is
complex conjugation. -/
theorem hasMFDerivAt_identityDiffeomorph (x : X) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (identityDiffeomorph X) x
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    (identityDiffeomorph X).continuous.continuousAt _ ?_
  rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ]
  exact writtenInExtChartAt_identityDiffeomorph_eventuallyEq_conj x

section AlmostComplex

variable [hX : IsManifold 𝓘(ℂ) 1 X]

local instance : IsManifold 𝓘(ℂ) ∞ X := hX.of_ne_zero ∞ one_ne_zero

/-- The identity to the conjugate surface pulls its canonical almost complex structure back to
the negative of the original surface's canonical almost complex structure. -/
theorem pullback_ofComplexManifold :
    SmoothAlmostComplexStructure.pullback (identityDiffeomorph X)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Conjugate X)) =
    -SmoothAlmostComplexStructure.ofComplexManifold ℂ X := by
  apply SmoothAlmostComplexStructure.ext
  intro x v
  rw [SmoothAlmostComplexStructure.pullback_apply, SmoothAlmostComplexStructure.neg_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  -- At the centres of the preferred charts the tangent spaces are the model space `ℂ`.
  let d : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (identityDiffeomorph X) x
  have hd : d = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (hasMFDerivAt_identityDiffeomorph x).mfderiv
  let w : ℂ := v
  change d.inverse (Complex.I * d w) = -(Complex.I * w)
  rw [hd, ContinuousLinearMap.inverse_equiv]
  change conj (Complex.I * conj w) = -(Complex.I * w)
  rw [map_mul, Complex.conj_I, Complex.conj_conj, neg_mul]

end AlmostComplex

/-- The identity to the conjugate surface reverses the canonical complex orientations. -/
theorem isOrientationReversingAt_identityDiffeomorph [IsManifold 𝓘(ℂ) 1 X] (x : X) :
    (complexManifoldOrientation ℂ X).IsOrientationReversingAt
      (complexManifoldOrientation ℂ (Conjugate X)) (identityDiffeomorph X) x := by
  rw [isOrientationReversingAt_complexManifoldOrientation_iff_det_neg,
    (hasMFDerivAt_identityDiffeomorph x).mfderiv]
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0
  rw [Complex.det_conjCLE]
  exact neg_one_lt_zero

end TauCeti.Conjugate
