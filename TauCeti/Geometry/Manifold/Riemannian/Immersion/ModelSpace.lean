/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# Comparison of the second fundamental forms on model spaces

For a parametrization into a Euclidean space, the covariant second fundamental form for the
flat ambient connection agrees with the orthogonal projection of the ordinary second derivative.
-/

public section

open Bundle Manifold CovariantDerivative
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On normed model spaces, the second fundamental form for the flat ambient connection agrees
with the second fundamental form defined using the Fréchet derivative. -/
theorem immersionSecondFundamentalFormAt_eq_secondFundamentalForm {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F) f x v w =
      secondFundamentalForm ℝ f x v w := by
  have hw := hf.hasFDerivAt_fderiv_apply le_rfl w
  have h := immersionSecondFundamentalFormAt_apply (cov := leviCivitaConnection 𝓘(ℝ, F) F)
    (X := constVectorField v) (Y := constVectorField w) hf.contMDiffAt
    ((contMDiff_constVectorField (n := ∞) v).mdifferentiable (by simp) x)
    ((contMDiff_constVectorField (n := ∞) w).mdifferentiable (by simp) x)
  simp only [constVectorField_eq] at h
  have hm (g : E → F) (z a : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g z a : F) = fderiv ℝ g z a := by
    rw [mfderiv_eq_fderiv]
    rfl
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y w : F)) x := by
    simpa only [hm] using hw.differentiableAt.mdifferentiableAt
  have h' := immersionSecondFundamentalForm_model_space (X := fun _ ↦ v) (Y := fun _ ↦ w)
    (hf.contMDiffAt.mdifferentiableAt (by simp)) hd
  have hp (a : F) : ((orthogonalNormalSpace 𝓘(ℝ, E) 𝓘(ℝ, F) f x).starProjection a : F) =
      (fderiv ℝ f x).rangeᗮ.starProjection a := by
    simp only [orthogonalNormalSpace_def, mfderiv_eq_fderiv]
    rfl
  refine h.trans (h'.trans ((hp _).trans ?_))
  have heq : (fun y ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y w : F)) =
      fun y ↦ fderiv ℝ f y w := funext (fun z ↦ hm f z w)
  rw [secondFundamentalForm_apply]
  refine congrArg (fderiv ℝ f x).rangeᗮ.starProjection ?_
  rw [heq]
  exact (hm (fun y ↦ fderiv ℝ f y w) x v).trans (congrArg (fun L : E →L[ℝ] F ↦ L v) hw.fderiv)

end TauCeti
