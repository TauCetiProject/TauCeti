/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.Normed.Module.Conjugate
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The conjugate of a Riemann surface

The conjugate of a Riemann surface uses `TauCeti.Conjugate` as its carrier, with the same points
and open sets. Its charts are the original charts followed by complex conjugation. A change of
coordinates in the conjugate atlas is
`conj ∘ f ∘ conj`, where `f` is the original change of coordinates on the corresponding overlap.
The identity on points reads as conjugation in the preferred charts. Its real differential
therefore anticommutes with multiplication by `i` and has determinant `-1`.
For marked surfaces, conjugation supplies the sign that restores the fixed orientation after
an orientation-reversing change of marking.

## Main declarations

* `OpenPartialHomeomorph.conjugateChart` gives the charts of the conjugate complex atlas.
* `OpenPartialHomeomorph.conjugateChart_symm_trans` gives the transition between conjugate charts.
* `OpenPartialHomeomorph.conjugateChart_injective` shows that conjugating charts is injective.
* `OpenPartialHomeomorph.conjugateChart_mem_atlas_iff` and `TauCeti.Conjugate.mem_atlas_iff`
  characterize membership in the conjugate atlas.
* `TauCeti.Conjugate.chartAt_eq` gives its preferred charts.
* `TauCeti.Conjugate.toConjDiffeomorph` is the real smooth identity on points.
* `TauCeti.Conjugate.hasMFDerivAt_toConj` and `TauCeti.Conjugate.mfderiv_toConj` identify the real
  differential of `TauCeti.Conjugate.toConj`.
* `TauCeti.Conjugate.pullback_toConjDiffeomorph_ofComplexManifold` identifies the pulled-back
  canonical almost complex structure as the negative of the original.
* `TauCeti.Conjugate.isOrientationReversingAt_toConjDiffeomorph` shows that this
  identity reverses the canonical complex orientations at every point.

## References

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

namespace OpenPartialHomeomorph

open TauCeti TauCeti.Conjugate

variable {X : Type*} [TopologicalSpace X]

/-- A chart on the conjugate surface uses the original chart followed by complex conjugation. -/
def conjugateChart (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph (Conjugate X) ℂ :=
  toConjHomeomorph.symm.transOpenPartialHomeomorph
    (e.transHomeomorph Complex.conjCLE.toHomeomorph)

@[simp] theorem conjugateChart_source (e : OpenPartialHomeomorph X ℂ) :
    e.conjugateChart.source = ofConj ⁻¹' e.source := by
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_source,
    transHomeomorph_source, coe_toConjHomeomorph_symm]

@[simp] theorem conjugateChart_target (e : OpenPartialHomeomorph X ℂ) :
    e.conjugateChart.target = conj ⁻¹' e.target := by
  ext z
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_target,
    transHomeomorph_target, mem_preimage, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    Complex.conjCLE_symm, Complex.conjCLE_apply]

@[simp] theorem conjugateChart_apply (e : OpenPartialHomeomorph X ℂ) (x : Conjugate X) :
    e.conjugateChart x = conj (e (ofConj x)) := by
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_apply,
    transHomeomorph_apply, Function.comp_apply, coe_toConjHomeomorph_symm,
    ContinuousLinearEquiv.coe_toHomeomorph, Complex.conjCLE_apply]

@[simp] theorem conjugateChart_symm_apply (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    e.conjugateChart.symm z = toConj (e.symm (conj z)) := by
  simp only [conjugateChart, Homeomorph.transOpenPartialHomeomorph_symm_apply,
    transHomeomorph_symm_apply, Homeomorph.symm_symm, Function.comp_apply, coe_toConjHomeomorph,
    ContinuousLinearEquiv.coe_symm_toHomeomorph, Complex.conjCLE_symm, Complex.conjCLE_apply]

/-- A conjugated chart determines its original chart. -/
theorem conjugateChart_injective : Function.Injective (conjugateChart (X := X)) := by
  apply Function.LeftInverse.injective (g := fun c ↦
    (toConjHomeomorph.transOpenPartialHomeomorph c).transHomeomorph
      Complex.conjCLE.toHomeomorph.symm)
  intro e
  dsimp only [conjugateChart]
  rw [Homeomorph.transOpenPartialHomeomorph_symm_transOpenPartialHomeomorph,
    transHomeomorph_transHomeomorph, Homeomorph.self_trans_symm, transHomeomorph_eq_trans,
    Homeomorph.refl_toOpenPartialHomeomorph, trans_refl]

/-- Two conjugated charts agree exactly when the original charts agree. -/
@[simp] theorem conjugateChart_inj (e e' : OpenPartialHomeomorph X ℂ) :
    e.conjugateChart = e'.conjugateChart ↔ e = e' :=
  conjugateChart_injective.eq_iff

/-- The transition between conjugated charts is complex conjugation on both sides of the
original transition. -/
theorem conjugateChart_symm_trans (e e' : OpenPartialHomeomorph X ℂ) :
    e.conjugateChart.symm.trans e'.conjugateChart =
      Complex.conjCLE.toHomeomorph.symm.transOpenPartialHomeomorph
        ((e.symm.trans e').transHomeomorph Complex.conjCLE.toHomeomorph) := by
  rw [conjugateChart, conjugateChart, Homeomorph.transOpenPartialHomeomorph_symm_trans,
    transHomeomorph_eq_trans, trans_symm_eq_symm_trans_symm, trans_assoc,
    ← trans_transHomeomorph, ← Homeomorph.symm_toOpenPartialHomeomorph,
    ← Homeomorph.transOpenPartialHomeomorph_eq_trans]

end OpenPartialHomeomorph

namespace TauCeti.Conjugate

open OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The atlas on the conjugate surface consists of the conjugates of the original charts. -/
instance : ChartedSpace ℂ (Conjugate X) where
  atlas := conjugateChart '' atlas ℂ X
  chartAt x := (chartAt ℂ (ofConj x)).conjugateChart
  mem_chart_source x := by
    rw [conjugateChart_source]
    exact mem_chart_source ℂ (ofConj x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas ℂ (ofConj x))

/-- The atlas of the conjugate surface is the image of the original atlas under conjugation. -/
theorem atlas_def : atlas ℂ (Conjugate X) = conjugateChart '' atlas ℂ X := (rfl)

/-- A chart belongs to the conjugate atlas exactly when it is the conjugate of an original chart. -/
theorem mem_atlas_iff {c : OpenPartialHomeomorph (Conjugate X) ℂ} :
    c ∈ atlas ℂ (Conjugate X) ↔ ∃ e ∈ atlas ℂ X, e.conjugateChart = c := by
  rw [atlas_def, Set.mem_image]

/-- A conjugated chart belongs to the conjugate atlas exactly when its original is in the atlas. -/
@[simp] theorem _root_.OpenPartialHomeomorph.conjugateChart_mem_atlas_iff
    (e : OpenPartialHomeomorph X ℂ) : e.conjugateChart ∈ atlas ℂ (Conjugate X) ↔ e ∈ atlas ℂ X := by
  rw [atlas_def]
  exact conjugateChart_injective.mem_set_image

/-- The preferred chart at a point of the conjugate space is the conjugate of the original chart. -/
@[simp] theorem chartAt_eq (x : Conjugate X) :
    chartAt ℂ x = (chartAt ℂ (ofConj x)).conjugateChart := (rfl)

/-- The conjugate atlas of a Riemann surface is complex analytic. -/
instance [IsManifold 𝓘(ℂ) 1 X] : IsManifold 𝓘(ℂ) ω (Conjugate X) := by
  apply isManifold_of_contDiffOn
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ, mem_atlas_iff]
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  apply DifferentiableOn.contDiffOn _ (open_source _)
  rw [e.conjugateChart_symm_trans e']
  intro z hz
  simp only [Homeomorph.transOpenPartialHomeomorph_source, transHomeomorph_source, mem_preimage,
    ContinuousLinearEquiv.coe_symm_toHomeomorph, Complex.conjCLE_symm, Complex.conjCLE_apply] at hz
  apply DifferentiableAt.differentiableWithinAt
  have hconj : (⇑Complex.conjCLE : ℂ → ℂ) = conj := funext Complex.conjCLE_apply
  rw [Homeomorph.transOpenPartialHomeomorph_apply, transHomeomorph_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    Complex.conjCLE_symm, hconj, Function.comp_assoc, differentiableAt_conj_conj_iff]
  exact (contDiffAt_of_mem_contDiffGroupoid
    ((contDiffGroupoid 1 𝓘(ℂ)).compatible he he') hz).differentiableAt one_ne_zero

variable (X) in
/-- The identity on the underlying points is a real smooth diffeomorphism to the conjugate
surface. -/
def toConjDiffeomorph : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Conjugate X :=
  toConjHomeomorph.toDiffeomorphOfChartAt Complex.conjCLE
    (fun x ↦ Eventually.of_forall fun y ↦ by
      simp only [coe_toConjHomeomorph, chartAt_eq, conjugateChart_apply, ofConj_toConj,
        Complex.conjCLE_apply]) ∞

@[simp] theorem toConjDiffeomorph_toHomeomorph :
    (toConjDiffeomorph X).toHomeomorph = toConjHomeomorph := by
  rw [toConjDiffeomorph, Homeomorph.toHomeomorph_toDiffeomorphOfChartAt]

@[simp] theorem coe_toConjDiffeomorph :
    ⇑(toConjDiffeomorph X) = toConj := by
  rw [← Diffeomorph.coe_toHomeomorph, toConjDiffeomorph_toHomeomorph, coe_toConjHomeomorph]

@[simp] theorem coe_toConjDiffeomorph_symm :
    ⇑(toConjDiffeomorph X).symm = ofConj := by
  rw [← Diffeomorph.coe_toHomeomorph_symm, toConjDiffeomorph_toHomeomorph,
    coe_toConjHomeomorph_symm]

private theorem writtenInExtChartAt_toConj_eventuallyEq_conj (x : X) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x (toConj : X → Conjugate X)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)] (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    chartAt_eq, ofConj_toConj]
  filter_upwards [(chartAt ℂ x).eventually_right_inverse (mem_chart_target ℂ x)] with z hz
  simp only [Function.comp_apply, conjugateChart_apply, ofConj_toConj, hz,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]

/-- In the preferred charts, the real differential of the identity to the conjugate surface is
complex conjugation. -/
theorem hasMFDerivAt_toConj (x : X) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toConj : X → Conjugate X) x
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    continuous_toConj.continuousAt _ ?_
  rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ]
  exact writtenInExtChartAt_toConj_eventuallyEq_conj x

/-- The real manifold derivative of the identity to the conjugate surface is complex conjugation
in the preferred charts. -/
@[simp] theorem mfderiv_toConj (x : X) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toConj : X → Conjugate X) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
  (hasMFDerivAt_toConj x).mfderiv

section AlmostComplex

variable [hX : IsManifold 𝓘(ℂ) 1 X]

local instance : IsManifold 𝓘(ℂ) ∞ X := hX.of_ne_zero ∞ one_ne_zero

/-- The identity to the conjugate surface pulls its canonical almost complex structure back to
the negative of the original surface's canonical almost complex structure. -/
theorem pullback_toConjDiffeomorph_ofComplexManifold :
    SmoothAlmostComplexStructure.pullback (toConjDiffeomorph X)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Conjugate X)) =
    -SmoothAlmostComplexStructure.ofComplexManifold ℂ X := by
  apply SmoothAlmostComplexStructure.ext
  intro x v
  rw [SmoothAlmostComplexStructure.pullback_apply, SmoothAlmostComplexStructure.neg_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace, coe_toConjDiffeomorph,
    mfderiv_toConj]
  -- Both tangent spaces are definitionally `ℂ`. Use model-space instances for the inverse.
  let w : ℂ := v
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ).inverse
    (Complex.I • (Complex.conjCLE : ℂ →L[ℝ] ℂ) w) = -(Complex.I • w)
  simp only [ContinuousLinearMap.inverse_equiv, Complex.conjCLE_symm,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul, Complex.conj_I,
    Complex.conj_conj, neg_mul]

end AlmostComplex

/-- The identity to the conjugate surface reverses the canonical complex orientations. -/
theorem isOrientationReversingAt_toConjDiffeomorph [IsManifold 𝓘(ℂ) 1 X] (x : X) :
    (complexManifoldOrientation ℂ X).IsOrientationReversingAt
      (complexManifoldOrientation ℂ (Conjugate X)) (toConjDiffeomorph X) x := by
  rw [isOrientationReversingAt_complexManifoldOrientation_iff_det_neg,
    coe_toConjDiffeomorph, mfderiv_toConj]
  -- Read the determinant on `ℂ`, the definitional type of the tangent space.
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0
  rw [Complex.det_conjCLE]
  exact neg_one_lt_zero

end TauCeti.Conjugate
