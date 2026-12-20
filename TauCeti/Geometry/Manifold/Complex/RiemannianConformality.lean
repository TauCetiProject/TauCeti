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
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Metric conformality on Riemann surfaces

An inner product on a complex line invariant under multiplication by `i` is a positive
multiple of the usual real inner product. Thus a similarity for compatible Riemannian metrics
is a similarity in the complex tangent coordinates. The canonical complex orientations
rule out the conjugate-linear case.

## Main results

* `Homeomorph.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul`: a homeomorphism whose
  differential preserves the complex orientations is biholomorphic exactly when that
  differential scales the compatible metrics by a positive factor at each point.
* `TauCeti.RiemannianIsometry.biholomorphic`: an orientation-preserving isometry of
  compatible metrics is biholomorphic.

## References

The linear argument is developed in `TauCeti.Analysis.Complex.Conformal.Linear`.
See also the manifold comparison in the public
[LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RiemannianConformality.lean#L503).
-/

public section

open Bundle Complex TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

private theorem mfderiv_det_pos_of_preservesComplexOrientation {f : X → Y} {x : X}
    (ho : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨e, he, heo⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 ho
  -- Read the tangent-plane automorphism and the two tangent orientations in the model plane.
  let e₀ : ℂ ≃L[ℝ] ℂ := e
  have he₀ : (e₀ : ℂ →L[ℝ] ℂ) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := he
  rw [← he₀]
  apply (Orientation.map_eq_iff_det_pos (complexOrientation ℂ) e₀.toLinearEquiv
    card_fin_two_mul_finrank_complex).1
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation,
    orientationAt_complexManifoldOrientation_eq_complexOrientation] at heo
  exact heo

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
  let A (x : X) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have hconf x := exists_pos_inner_scaling_iff_isConformalMap (g.inner x) (h.inner (f x))
    (g.symm x) (h.symm (f x)) (hg x) (hh (f x)) (g.pos x (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0))
    (h.pos (f x) (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0)) (A x)
  constructor
  · rintro ⟨hf, -⟩ x
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
    have hL : L.restrictScalars ℝ = A x := by
      ext1 v
      exact (MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ
        (hf.mdifferentiableAt (x := x)) v).symm
    apply (hconf x).2
    rw [← hL]
    apply isConformalMap_complex_linear
    intro hzero
    have hinj : Function.Injective (A x) := (ho x).isInvertible_mfderiv.injective
    have hA : A x 1 = A x 0 := by
      rw [← hL, hzero]
      simp
    exact one_ne_zero (hinj hA)
  · intro hf
    -- The canonical almost complex structure uses the smooth complex atlas.
    let : IsManifold 𝓘(ℂ) ∞ X := IsManifold.of_ne_zero ∞ one_ne_zero inferInstance
    let : IsManifold 𝓘(ℂ) ∞ Y := IsManifold.of_ne_zero ∞ one_ne_zero inferInstance
    have hp : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ Y) f := by
      apply isPseudoholomorphic_iff.2
      intro x
      have hd : 0 < (A x).det := mfderiv_det_pos_of_preservesComplexOrientation (ho x)
      obtain ⟨L, hL⟩ := ((hconf x).1 (hf x)).exists_restrictScalars_eq_of_det_pos hd
      apply isPseudoholomorphicAt_iff_mfderiv.2
      refine ⟨mdifferentiableAt_of_isInvertible_mfderiv (ho x).isInvertible_mfderiv,
        fun v ↦ ?_⟩
      simp only [ofComplexManifold_apply_tangentSpace]
      -- The complex scalar acts on the model plane underlying this real tangent space.
      change A x (I • (show ℂ from v)) = I • A x v
      rw [← hL]
      exact L.map_smul I v
    have hHol := isPseudoholomorphic_ofComplexManifold_iff.1 hp
    exact ⟨hHol, f.mdifferentiable_symm hHol⟩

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
  rw [coe_symm, ← coe_toDiffeomorph, ← Diffeomorph.coe_toHomeomorph,
    ← Diffeomorph.coe_toHomeomorph_symm]
  refine (f.toDiffeomorph.toHomeomorph.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul
    gX.g gY.g hX hY ho).2 fun x ↦ ⟨1, one_pos, fun v w ↦ ?_⟩
  rw [one_mul]
  exact f.inner_mfderiv x v w

end TauCeti.RiemannianIsometry
