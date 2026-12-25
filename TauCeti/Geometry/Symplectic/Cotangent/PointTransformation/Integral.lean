/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Form
public import Mathlib.MeasureTheory.Function.Jacobian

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

open MeasureTheory Filter Topology Set

namespace TauCeti

variable {S E F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The field chart change over the spatial substitution `σ`, acting on phase coordinates
at a fixed spatial point. -/
def cotangentChartChange (σ : S → S) (f : S → E → F) (g : S → F → E) (x : S) :
    E × StrongDual ℝ E → F × StrongDual ℝ F :=
  cotangentPointTransform (f x) (g x) |(fderiv ℝ σ x).det|

theorem cotangentChartChange_apply (σ : S → S) (f : S → E → F) (g : S → F → E) (x : S) :
    cotangentChartChange σ f g x =
      cotangentPointTransform (f x) (g x) |(fderiv ℝ σ x).det| :=
  (rfl)

variable [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (μ : Measure S) [μ.IsAddHaarMeasure] (σ : OpenPartialHomeomorph S S)
  {f : S → E → F} {g : S → F → E} {z : S → E × StrongDual ℝ E}

private theorem compare_integrals (hσ : DifferentiableOn ℝ σ σ.source)
    {l k : S → ℝ} (h : ∀ x ∈ σ.source, l x = |(fderiv ℝ σ x).det| * k (σ x)) :
    (IntegrableOn l σ.source μ ↔ IntegrableOn k σ.target μ) ∧
    (∫ x in σ.source, l x ∂μ) = ∫ y in σ.target, k y ∂μ := by
  have hd (x) (hx : x ∈ σ.source) : HasFDerivAt σ (fderiv ℝ σ x) x :=
    (hσ.differentiableAt (σ.open_source.mem_nhds hx)).hasFDerivAt
  have he : EqOn l (fun x ↦ |(fderiv ℝ σ x).det| • k (σ x)) σ.source :=
    fun x hx ↦ h x hx
  have hm := σ.open_source.measurableSet
  constructor
  · have hi : σ '' σ.source = σ.target := σ.toPartialEquiv.image_source_eq_target
    rw [integrableOn_congr_fun he hm, ← hi]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm
      (fun x hx ↦ (hd x hx).hasFDerivWithinAt) σ.injOn k).symm
  · exact (setIntegral_congr_fun hm he).trans
      (integral_target_eq_integral_abs_det_fderiv_smul μ hd k).symm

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
  refine compare_integrals μ σ hσ fun x hx ↦ ?_
  exact cotangentLiouvilleForm_cotangentPointTransform _ (hf x hx)
    (hg x hx) (hA x hx) (hi x hx) (fun _ ↦ v (σ x))

/-- The weak two-form on variations, with no regularity requirement on the family
beyond integrability of the pairing for a finite integral. -/
theorem integral_strongDualCotangentSymplecticForm_cotangentChartChange
    (v w : S → E × StrongDual ℝ E) :
    let D := fun x ↦ fderiv ℝ (cotangentChartChange σ f g x) (z (σ x))
    let l := fun x ↦ strongDualCotangentSymplecticForm (D x (v (σ x))) (D x (w (σ x)))
    let k := fun y ↦ strongDualCotangentSymplecticForm (v y) (w y)
    (IntegrableOn l σ.source μ ↔ IntegrableOn k σ.target μ) ∧
    (∫ x in σ.source, l x ∂μ) = ∫ y in σ.target, k y ∂μ := by
  refine compare_integrals μ σ hσ fun x hx ↦ ?_
  exact strongDualCotangentSymplecticForm_fderiv_cotangentPointTransform _
    (hf x hx) (hg x hx) (hA x hx) (hi x hx) (v (σ x)) (w (σ x))

end TauCeti
