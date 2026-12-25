/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import Mathlib.Tactic.TypeStar

/-!
# Pullback of orientation-compatible almost complex structures

A smooth almost complex structure is compatible with a surface orientation when every tangent
basis of the form `(v, J v)` is positive. The differential of an orientation-preserving
diffeomorphism identifies the adapted bases and their orientations under pullback.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.IsOrientationCompatible.pullback` transports
  compatibility along an orientation-preserving smooth diffeomorphism.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Pullback along an orientation-preserving smooth diffeomorphism preserves compatibility with
the surface orientations. -/
theorem IsOrientationCompatible.pullback {o : Manifold.Orientation I M (Fin 2)}
    {o' : Manifold.Orientation I' N (Fin 2)} {J : SmoothAlmostComplexStructure I' N}
    (hJ : J.IsOrientationCompatible o') (f : M ≃ₘ⟮I, I'⟯ N)
    (hf : ∀ x, o.IsOrientationPreservingAt o' f x) :
    (J.pullback f).IsOrientationCompatible o := by
  refine isOrientationCompatible_iff.mpr fun x b hb ↦ ?_
  obtain ⟨e, he, _⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff o o' f x).mp (hf x)
  have hdb (i : Fin 2) : mfderiv I I' f x (b i) = b.map e.toLinearEquiv i := by
    simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, ← he,
      ContinuousLinearEquiv.coe_coe]
  -- The derivative takes an adapted basis to an adapted basis and preserves its orientation.
  refine ((Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b _ hdb).mp (hf x)).mpr
    (isOrientationCompatible_iff.mp hJ (f x) (b.map e.toLinearEquiv) ?_)
  rw [← hdb 1, ← hdb 0, hb, mfderiv_pullback_apply]

end TauCeti.SmoothAlmostComplexStructure
