/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.UnitCube
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integration over the unit cube manifold with corners

The closed unit cube `[0, 1]ⁿ`, modelled on itself by `TauCeti.modelWithCornersUnitCube`, carries
the constant standard orientation `TauCeti.Manifold.Orientation.unitCube`. Its single preferred
chart is the identity on the whole closed cube, so the oriented integral of a top form is the
Lebesgue integral over `[0, 1]ⁿ` of its coefficient on the standard basis.

The main result, `TauCeti.integralTopForm_mpullback_unitCube`, computes the oriented integral of
the pullback of an `n`-form `ω` on a real normed space `F` along a map `A : (Fin n → ℝ) → F`:

`∫_{[0,1]ⁿ} A^* ω = ∫ u in [0,1]ⁿ, ω (A u) (∂₁A u, …, ∂ₙA u)`,

with the partial derivatives taken within the cube. No regularity, continuity or integrability
hypothesis is needed: a map of the cube is differentiable as a map of the manifold exactly when it
is differentiable within the cube, and when the coefficient is not integrable both sides are `0`.
For an affine map `u ↦ p + T u` the partial derivatives are the images `T eᵣ` of the standard basis
(`TauCeti.integralTopForm_mpullback_unitCube_affine`). This identifies the integral of a form over
a parametrized `n`-cube with the manifold integral of top forms.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 16 (integration of top forms).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

/-- The standard orientation of the unit cube `[0, 1]ⁿ`: the constant orientation of its model,
given by the standard basis of `Fin n → ℝ`. -/
def Manifold.Orientation.unitCube (n : ℕ) :
    Manifold.Orientation (modelWithCornersUnitCube n) (Icc (0 : Fin n → ℝ) 1) (Fin n) :=
  Manifold.Orientation.model (Pi.basisFun ℝ (Fin n)).orientation
    ((Fintype.card_fin n).trans (Module.finrank_fin_fun ℝ).symm)

/-- At every point, the tangent orientation of the standard orientation of the unit cube is the
orientation of the standard basis. -/
@[simp]
theorem Manifold.Orientation.orientationAt_unitCube (n : ℕ) (x : Icc (0 : Fin n → ℝ) 1) :
    (Manifold.Orientation.unitCube n).orientationAt x = (Pi.basisFun ℝ (Fin n)).orientation :=
  Manifold.Orientation.orientationAt_model _ _ x

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficient on the standard basis, in the preferred chart, of the pullback of `ω` along
a map of the cube is `ω` on the within-cube partial derivatives. -/
private theorem inChartAt_mpullback_unitCube (ω : RoughForm 𝓘(ℝ, F) F ℝ n)
    (A : (Fin n → ℝ) → F) (α : Icc (0 : Fin n → ℝ) 1)
    {z : Fin n → ℝ} (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    (mpullback (modelWithCornersUnitCube n) 𝓘(ℝ, F) (fun u : Icc (0 : Fin n → ℝ) 1 ↦ A u)
        ω).inChartAt α z (Pi.basisFun ℝ (Fin n)) =
      ω (A z) (fun r ↦ (NormedSpace.fromTangentSpace (A z)).symm
        (fderivWithin ℝ A (Icc 0 1) z (Pi.single r 1))) := by
  have hzs := coe_extChartAt_modelWithCornersUnitCube_symm α hz
  by_cases hd : DifferentiableWithinAt ℝ A (Icc 0 1) z
  · have hz' : z ∈ (extChartAt (modelWithCornersUnitCube n) α).target := by
      rwa [extChartAt_modelWithCornersUnitCube_target]
    have hfd : fderivWithin ℝ ((fun u : Icc (0 : Fin n → ℝ) 1 ↦ A u) ∘
        (extChartAt (modelWithCornersUnitCube n) α).symm) (range (modelWithCornersUnitCube n)) z =
        fderivWithin ℝ A (Icc 0 1) z := by
      rw [range_modelWithCornersUnitCube]
      exact fderivWithin_congr (fun y hy ↦ by
        rw [Function.comp_apply, coe_extChartAt_modelWithCornersUnitCube_symm α hy])
        (by rw [Function.comp_apply, hzs])
    rw [RoughForm.inChartAt_mpullback_modelSpace ω _ α hz'
        ((mdifferentiableAt_unitCube_iff_differentiableWithinAt _).mpr (by rwa [hzs])), hfd,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hzs]
    congr 1
    funext r
    simp only [Function.comp_apply, Pi.basisFun_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  · -- Both derivatives vanish: the manifold derivative because `A` is not differentiable as a
    -- map of the unit cube manifold either.
    rw [RoughForm.inChartAt_apply, mpullback_apply, mfderiv_zero_of_not_mdifferentiableAt
      (by rwa [mdifferentiableAt_unitCube_iff_differentiableWithinAt, hzs]),
      fderivWithin_zero_of_not_differentiableWithinAt hd, hzs]
    -- Both sides evaluate `ω (A z)` on zero vectors; the tangent-space and model-space zeros
    -- agree definitionally, and `simp` cannot see this through the tangent-space wrappers.
    congr 1

/-- **The integral of a form over a parametrized cube is a manifold integral.** For an `n`-form
`ω` on a real normed space `F` and any map `A : (Fin n → ℝ) → F`, the oriented integral over the
unit cube manifold of the pullback of `ω` along `A` is the Lebesgue integral over `[0, 1]ⁿ` of `ω`
on the within-cube partial derivatives of `A`. No regularity of `A` or `ω` is assumed: where `A`
is not differentiable within the cube both derivatives are `0`, and when the coefficient is not
integrable both sides are `0`. -/
theorem integralTopForm_mpullback_unitCube (ω : RoughForm 𝓘(ℝ, F) F ℝ n)
    (A : (Fin n → ℝ) → F) :
    integralTopForm (Manifold.Orientation.unitCube n)
        (mpullback (modelWithCornersUnitCube n) 𝓘(ℝ, F) (fun u : Icc (0 : Fin n → ℝ) 1 ↦ A u)
          ω) =
      ∫ u in Icc (0 : Fin n → ℝ) 1,
        ω (A u) (fun r ↦ (NormedSpace.fromTangentSpace (A u)).symm
          (fderivWithin ℝ A (Icc 0 1) u (Pi.single r 1))) := by
  set φ := mpullback (modelWithCornersUnitCube n) 𝓘(ℝ, F)
    (fun u : Icc (0 : Fin n → ℝ) 1 ↦ A u) ω
  set g : (Fin n → ℝ) → ℝ := fun u ↦ ω (A u) (fun r ↦ (NormedSpace.fromTangentSpace (A u)).symm
          (fderivWithin ℝ A (Icc 0 1) u (Pi.single r 1)))
  set b := Pi.basisFun ℝ (Fin n)
  have hk : Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ) :=
    (Fintype.card_fin n).trans (Module.finrank_fin_fun ℝ).symm
  set l := Manifold.OrientationLift.ofHasGroupoid (I := modelWithCornersUnitCube n)
    (M := Icc (0 : Fin n → ℝ) 1) b.orientation hk
  let α : Icc (0 : Fin n → ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hsrc := extChartAt_modelWithCornersUnitCube_source α
  -- With any chart sign identically `1`, the chart coefficient is `g` on the cube and `0` off it.
  have hcoef (σ : {x // x ∈ (extChartAt (modelWithCornersUnitCube n) α).source} → ℤˣ)
      (hσ : ∀ x, σ x = 1) : φ.signedInChartAt b α σ = (Icc 0 1).indicator g := by
    funext y
    rw [RoughForm.signedInChartAt_apply]
    by_cases hy : y ∈ Icc (0 : Fin n → ℝ) 1
    · rw [dite_eq_left (by rwa [extChartAt_modelWithCornersUnitCube_target]), hσ,
        indicator_of_mem hy, inChartAt_mpullback_unitCube ω A α hy]
      simp [g]
    · rw [dite_eq_right (by rwa [extChartAt_modelWithCornersUnitCube_target]),
        indicator_of_notMem hy]
  have hc : IsCompact (_root_.tsupport (α := (Fin n → ℝ) [⋀^Fin _]→L[ℝ] ℝ) φ) :=
    (isClosed_tsupport _).isCompact
  have hs : _root_.tsupport (α := (Fin n → ℝ) [⋀^Fin _]→L[ℝ] ℝ) φ ⊆
      (chartAt (Icc (0 : Fin n → ℝ) 1) α).source := by
    rw [← extChartAt_source (I := modelWithCornersUnitCube n), hsrc]
    exact subset_univ _
  have hint : IntegrableTopForm φ ↔ IntegrableOn g (Icc 0 1) := by
    rw [φ.integrableTopForm_iff_of_tsupport_subset_chart b α hc hs, hcoef _ fun _ ↦ rfl,
      Module.Basis.addHaar_basisFun, integrable_indicator_iff measurableSet_Icc]
  rw [Manifold.Orientation.unitCube, Manifold.Orientation.model_eq_mk]
  by_cases hi : IntegrableTopForm φ
  · have hsign (x : {x // x ∈ (extChartAt (modelWithCornersUnitCube n) α).source}) :
        l.signAt α x = 1 := by
      rw [Manifold.OrientationLift.signAt_of_mem l (by simpa only [extChartAt_source] using
        x.property), Manifold.OrientationLift.ofHasGroupoid_sign]
    rw [integralTopForm_eq_chartIntegral l φ hi α (by rw [hsrc]; exact subset_univ _),
      l.chartIntegral_eq_integral φ b α, Manifold.OrientationLift.ofHasGroupoid_modelOrientation,
      Orientation.signBasis_orientation, Units.val_one, Int.cast_one, one_mul,
      hcoef (fun x ↦ l.signAt α x) hsign, Module.Basis.addHaar_basisFun,
      integral_indicator measurableSet_Icc]
  · rw [integralTopForm_eq_zero_of_not_integrable _ φ hi,
      integral_undef fun h ↦ hi (hint.mpr h)]

/-- **The integral of a form over an affinely parametrized cube.** For the affine map
`u ↦ p + T u`, the oriented integral over the unit cube manifold of the pullback of an `n`-form `ω`
is the Lebesgue integral over `[0, 1]ⁿ` of `ω` on the images `T eᵣ` of the standard basis
vectors. -/
theorem integralTopForm_mpullback_unitCube_affine (ω : RoughForm 𝓘(ℝ, F) F ℝ n) (p : F)
    (T : (Fin n → ℝ) →L[ℝ] F) :
    integralTopForm (Manifold.Orientation.unitCube n)
        (mpullback (modelWithCornersUnitCube n) 𝓘(ℝ, F)
          (fun u : Icc (0 : Fin n → ℝ) 1 ↦ p + T u) ω) =
      ∫ u in Icc (0 : Fin n → ℝ) 1,
        ω (p + T u)
          (fun r ↦ (NormedSpace.fromTangentSpace (p + T u)).symm (T (Pi.single r 1))) := by
  rw [integralTopForm_mpullback_unitCube ω (fun u ↦ p + T u)]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  have hU : UniqueDiffOn ℝ (Icc (0 : Fin n → ℝ) 1) :=
    range_modelWithCornersUnitCube n ▸ (modelWithCornersUnitCube n).uniqueDiffOn
  rw [((T.hasFDerivAt (x := u)).const_add p).hasFDerivWithinAt.fderivWithin (hU u hu)]

end TauCeti
