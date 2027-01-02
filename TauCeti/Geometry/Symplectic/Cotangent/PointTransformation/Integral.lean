/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Form
public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Transition
public import TauCeti.MeasureTheory.Function.Jacobian.Density

/-!
# Invariance of the integrated vertical forms

Here `σ` sends the new spatial coordinate to the old one. The field coordinate
change at the new spatial point `x` is `f x`, with local inverse `g x`. Pull back
the original section along `σ` and use the absolute Jacobian in the cotangent
lift. The comparison covers both integrability and values of the integrals.
The spatial measure is any fixed additive Haar measure on the coordinate space.
-/

public section

noncomputable section

open TauCeti MeasureTheory Filter Topology Set

namespace MeasureTheory.Measure

variable {S E F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (μ : Measure S) [μ.IsAddHaarMeasure] (σ : OpenPartialHomeomorph S S)
  {f : S → E → F} {g : S → F → E} {z : S → E × StrongDual ℝ E}

variable (hσ : DifferentiableOn ℝ σ σ.source)
  (hf : ∀ x ∈ σ.source, DifferentiableAt ℝ (f x) (z (σ x)).1)
  (hg : ∀ x ∈ σ.source, DifferentiableAt ℝ (g x) (f x (z (σ x)).1))
  (hA : ∀ x ∈ σ.source, DifferentiableAt ℝ (fderiv ℝ (g x)) (f x (z (σ x)).1))
  (hi : ∀ x ∈ σ.source, g x ∘ f x =ᶠ[𝓝 (z (σ x)).1] id)

include hσ hf hg hA hi

/-- The integral of the tautological form along a phase section is independent of
both coordinate choices. -/
theorem integral_cotangentLiouvilleForm_cotangentChartChange
    (v : S → E × StrongDual ℝ E) :
    let T := cotangentChartChange σ f g
    let l := fun x ↦ cotangentLiouvilleForm (T x (z (σ x)))
      (fun _ ↦ fderiv ℝ (T x) (z (σ x)) (v (σ x)))
    let k := fun y ↦ cotangentLiouvilleForm (z y) (fun _ ↦ v y)
    (IntegrableOn l σ.source μ ↔ IntegrableOn k σ.target μ) ∧
    (∫ x in σ.source, l x ∂μ) = ∫ y in σ.target, k y ∂μ := by
  refine σ.integrableOn_iff_and_integral_eq_of_eq_abs_det_smul μ hσ fun x hx ↦ ?_
  simpa only [cotangentChartChange_apply, smul_eq_mul] using
    cotangentLiouvilleForm_cotangentPointTransform (z := z (σ x)) |(fderiv ℝ σ x).det|
      (hf x hx) (hg x hx) (hA x hx) (hi x hx) (fun _ ↦ v (σ x))

/-- The two-form evaluated on two phase variations is integrable in either chart
if it is integrable in the other, and the integrals agree. We require fibrewise
differentiability of the field charts and the inverse derivative, with no spatial
regularity assumption on `f`, `g`, `z`, `v` or `w`. -/
theorem integral_strongDualCotangentSymplecticForm_cotangentChartChange
    (v w : S → E × StrongDual ℝ E) :
    let D := fun x ↦ fderiv ℝ (cotangentChartChange σ f g x) (z (σ x))
    let l := fun x ↦ strongDualCotangentSymplecticForm (D x (v (σ x))) (D x (w (σ x)))
    let k := fun y ↦ strongDualCotangentSymplecticForm (v y) (w y)
    (IntegrableOn l σ.source μ ↔ IntegrableOn k σ.target μ) ∧
    (∫ x in σ.source, l x ∂μ) = ∫ y in σ.target, k y ∂μ := by
  refine σ.integrableOn_iff_and_integral_eq_of_eq_abs_det_smul μ hσ fun x hx ↦ ?_
  simpa only [cotangentChartChange_apply, smul_eq_mul] using
    strongDualCotangentSymplecticForm_fderiv_cotangentPointTransform (z := z (σ x))
      |(fderiv ℝ σ x).det|
      (hf x hx) (hg x hx) (hA x hx) (hi x hx) (v (σ x)) (w (σ x))

end MeasureTheory.Measure
