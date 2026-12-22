/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# Values of exact one-forms at a point

On a finite-dimensional Hausdorff manifold of positive dimension, every vector `a` of the
coefficient space is the value of an exact smooth `1`-form `df` on some tangent vector at a given
point (`TauCeti.exists_mextDerivₗ_ofFunction_val_eq`). The function `f` is taken with derivative
`ℓ (·) • a` at the point, for a linear form `ℓ` taking the value `1` on a nonzero vector, using
the smooth functions with a prescribed derivative of `TauCeti.exists_contMDiffMap_mvfderiv_eq`.

## Main results

* `TauCeti.exists_mextDerivₗ_ofFunction_val_eq`: every vector is the value of an exact smooth
  `1`-form on some tangent vector at a given point.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite-dimensional Hausdorff manifold of positive dimension, every vector `a` of the
coefficient space is the value of an exact smooth `1`-form `df` on some tangent vector `v` at a
given point `x`: `df(v) = a`. -/
theorem exists_mextDerivₗ_ofFunction_val_eq [Nontrivial E] (x : M) (a : F) :
    ∃ (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) (v : TangentSpace I x),
      (mextDerivₗ I 0 (SmoothForm.ofFunction f)).val x ![v] = a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x 0 (ℓ.smulRight a)
  have hL : ℓ.smulRight a v = a := by
    rw [ContinuousLinearMap.smulRight_apply, hℓ, one_smul]
  refine ⟨f, v, ?_⟩
  rw [mextDerivₗ_zero_apply (I := I) _ x v, SmoothForm.ofFunction_apply_zero, hf]
  -- The tangent space at `x` is the model space `E`, on which `hL` is stated.
  exact hL

end TauCeti
