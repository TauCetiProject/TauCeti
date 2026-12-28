/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.Conformal.Linear
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Metric conformality on Riemann surfaces

An inner product on a complex line invariant under multiplication by `i` is a positive
multiple of the usual real inner product. Thus a similarity for compatible Riemannian metrics
is a similarity in the complex tangent coordinates. The canonical complex orientations
rule out the conjugate-linear case.

## Main results

* `TauCeti.mdifferentiableAt_iff_exists_pos_inner_mfderiv_eq_mul` characterizes complex
  differentiability at a point by positive scaling of the compatible metrics there, under
  orientation preservation at that point.
* `TauCeti.mdifferentiableAt_of_inner_mfderiv_eq` gives complex differentiability where
  the differential preserves the orientations and the metrics.
* `Homeomorph.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul`: a homeomorphism whose
  differential preserves the complex orientations is biholomorphic exactly when that
  differential scales the compatible metrics by a positive factor at each point.
* `Homeomorph.toBiholomorphOfConformal` bundles such an orientation-preserving conformal
  homeomorphism as a biholomorphism, with the given underlying homeomorphism.
* `TauCeti.RiemannianIsometry.biholomorphic`: an orientation-preserving isometry of
  compatible metrics is biholomorphic.
* `TauCeti.RiemannianIsometry.toBiholomorph` bundles this isometry as a biholomorphism.

## References

The linear argument is developed in `TauCeti.Analysis.Complex.Conformal.Linear`.
See also the manifold comparison in the public
[LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RiemannianConformality.lean#L503).
-/

public section

open Bundle Complex TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- At a point where its differential preserves the complex orientations, a map between
Riemann surfaces is complex differentiable exactly when the differential is a positive
similarity for the compatible metrics there. -/
theorem TauCeti.mdifferentiableAt_iff_exists_pos_inner_mfderiv_eq_mul
    {f : X → Y} {x : X}
    (g : RiemannianMetric (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (h : RiemannianMetric (fun y : Y ↦ TangentSpace 𝓘(ℝ, ℂ) y))
    (hg : ∀ v w : ℂ, g.inner x (I • v) (I • w) = g.inner x v w)
    (hh : ∀ v w : ℂ, h.inner (f x) (I • v) (I • w) = h.inner (f x) v w)
    (ho : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
        h.inner (f x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) =
          c * g.inner x v w := by
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have hconf := A.isConformalMap_iff_exists_pos_inner_scaling (g.inner x) (h.inner (f x))
    (g.symm x) (h.symm (f x)) hg hh (g.pos x (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0))
    (h.pos (f x) (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0))
  constructor
  · intro hf
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
    have hL : L.restrictScalars ℝ = A := by
      ext1 v
      exact (hf.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm
    apply hconf.1
    rw [← hL]
    apply isConformalMap_complex_linear
    have hinj : Function.Injective A := ho.isInvertible_mfderiv.injective
    intro hzero
    exact hinj.ne one_ne_zero (by simp [← hL, hzero])
  · intro hf
    have hd : 0 < A.det :=
      isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.1 ho
    obtain ⟨L, hL⟩ := (hconf.2 hf).exists_restrictScalars_eq_of_det_pos hd
    have hreal : MDifferentiableAt (𝓘(ℂ).restrictScalars ℝ) (𝓘(ℂ).restrictScalars ℝ) f x := by
      rw [modelWithCornersSelf_restrictScalars]
      exact mdifferentiableAt_of_isInvertible_mfderiv ho.isInvertible_mfderiv
    let L' : TangentSpace 𝓘(ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ) (f x) := L
    refine (TauCeti.mdifferentiableAt_iff_restrictScalars ℝ hreal).2 ⟨L', ?_⟩
    ext1 v
    rw [ContinuousLinearMap.restrictScalarsTangent_apply, modelWithCornersSelf_restrictScalars]
    exact DFunLike.congr_fun hL v

/-- A map whose differential preserves the compatible metrics and the complex orientations
at a point is complex differentiable there. -/
theorem TauCeti.mdifferentiableAt_of_inner_mfderiv_eq
    {f : X → Y} {x : X}
    (g : RiemannianMetric (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (h : RiemannianMetric (fun y : Y ↦ TangentSpace 𝓘(ℝ, ℂ) y))
    (hg : ∀ v w : ℂ, g.inner x (I • v) (I • w) = g.inner x v w)
    (hh : ∀ v w : ℂ, h.inner (f x) (I • v) (I • w) = h.inner (f x) v w)
    (ho : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x)
    (hinner : ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      h.inner (f x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) =
        g.inner x v w) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x :=
  (mdifferentiableAt_iff_exists_pos_inner_mfderiv_eq_mul g h hg hh ho).2
    ⟨1, one_pos, fun v w ↦ by simpa only [one_mul] using hinner v w⟩

/-- A homeomorphism between Riemann surfaces with compatible Riemannian metrics whose
differential preserves the complex orientations is biholomorphic exactly when the
differential is a positive similarity at every point. -/
theorem Homeomorph.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul
    (f : X ≃ₜ Y)
    (g : RiemannianMetric (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (h : RiemannianMetric (fun y : Y ↦ TangentSpace 𝓘(ℝ, ℂ) y))
    (hg : ∀ x (v w : ℂ), g.inner x (I • v) (I • w) = g.inner x v w)
    (hh : ∀ y (v w : ℂ), h.inner y (I • v) (I • w) = h.inner y v w)
    (ho : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm) ↔
      ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
        h.inner (f x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) =
          c * g.inner x v w := by
  have hpoint x := mdifferentiableAt_iff_exists_pos_inner_mfderiv_eq_mul
    g h (hg x) (hh (f x)) (ho x)
  refine ⟨fun hf x ↦ (hpoint x).1 (hf.1 x), fun hf ↦ ?_⟩
  have hHol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x ↦ (hpoint x).2 (hf x)
  exact ⟨hHol, f.mdifferentiable_symm hHol⟩

namespace Homeomorph

variable (f : X ≃ₜ Y)
  (g : RiemannianMetric (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
  (h : RiemannianMetric (fun y : Y ↦ TangentSpace 𝓘(ℝ, ℂ) y))
  (hg : ∀ x (v w : ℂ), g.inner x (I • v) (I • w) = g.inner x v w)
  (hh : ∀ y (v w : ℂ), h.inner y (I • v) (I • w) = h.inner y v w)
  (ho : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
    (complexManifoldOrientation ℂ Y) f x)
  (hscale : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
    h.inner (f x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) =
      c * g.inner x v w)

/-- Bundle an orientation-preserving homeomorphism whose differential scales compatible
Riemannian metrics by a positive factor at each point as a biholomorphism. -/
def toBiholomorphOfConformal : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y :=
  let hf := (f.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul g h hg hh ho).2 hscale
  { toEquiv := f.toEquiv
    contMDiff_toFun := hf.1.contMDiff
    contMDiff_invFun := hf.2.contMDiff }

@[simp]
theorem toHomeomorph_toBiholomorphOfConformal :
    (f.toBiholomorphOfConformal g h hg hh ho hscale).toHomeomorph = f :=
  Homeomorph.ext fun _ ↦ rfl

/-- The associated biholomorphism has the original homeomorphism's forward map. -/
@[simp]
theorem coe_toBiholomorphOfConformal :
    ⇑(f.toBiholomorphOfConformal g h hg hh ho hscale) = f := by
  rw [← Diffeomorph.coe_toHomeomorph, toHomeomorph_toBiholomorphOfConformal]

/-- The associated biholomorphism has the original homeomorphism's inverse map. -/
@[simp]
theorem coe_toBiholomorphOfConformal_symm :
    ⇑(f.toBiholomorphOfConformal g h hg hh ho hscale).symm = f.symm := by
  rw [← Diffeomorph.coe_toHomeomorph_symm, toHomeomorph_toBiholomorphOfConformal]

end Homeomorph

namespace TauCeti.RiemannianIsometry

variable [gX : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [gY : RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, ℂ) y)]

/-- An isometry of compatible Riemannian metrics on Riemann surfaces is biholomorphic if it
preserves the canonical complex orientations. -/
theorem biholomorphic (f : RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X Y)
    (hX : ∀ (x : X) (v w : ℂ),
      gX.g.inner x (I • v) (I • w) = gX.g.inner x v w)
    (hY : ∀ (y : Y) (v w : ℂ),
      gY.g.inner y (I • v) (I • w) = gY.g.inner y v w)
    (ho : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm := by
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x ↦
    mdifferentiableAt_of_inner_mfderiv_eq gX.g gY.g (hX x) (hY (f x)) (ho x) (f.inner_mfderiv x)
  refine ⟨hf, ?_⟩
  rw [coe_symm, ← Diffeomorph.coe_toHomeomorph_symm]
  exact f.toDiffeomorph.toHomeomorph.mdifferentiable_symm hf

variable (f : RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X Y)
  (hX : ∀ (x : X) (v w : ℂ), gX.g.inner x (I • v) (I • w) = gX.g.inner x v w)
  (hY : ∀ (y : Y) (v w : ℂ), gY.g.inner y (I • v) (I • w) = gY.g.inner y v w)
  (ho : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
    (complexManifoldOrientation ℂ Y) f x)

/-- An orientation-preserving isometry of compatible Riemannian metrics on Riemann surfaces,
bundled as a biholomorphism. -/
def toBiholomorph : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y :=
  let hf := f.biholomorphic hX hY ho
  { toEquiv := f.toDiffeomorph.toEquiv
    contMDiff_toFun := hf.1.contMDiff
    contMDiff_invFun := by
      rw [Diffeomorph.toEquiv_coe_symm, ← coe_symm]
      exact hf.2.contMDiff }

@[simp]
theorem coe_toBiholomorph : ⇑(f.toBiholomorph hX hY ho) = f :=
  (rfl)

@[simp]
theorem coe_toBiholomorph_symm : ⇑(f.toBiholomorph hX hY ho).symm = f.symm := by
  rw [coe_symm]
  rfl

end TauCeti.RiemannianIsometry
