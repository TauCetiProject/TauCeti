/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
public import TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# The harmonic intersection indices of a complex surface

The intersection form in degree two of a compact complex surface uses the complex orientation
on the underlying real manifold. Its inertia indices are the dimensions of the two harmonic
Hodge star eigenspaces for any smooth Riemannian metric.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.deRhamCohomology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (M) in
/-- The complex orientation, indexed by the four real dimensions of a complex surface. -/
def complexSurfaceOrientation (hE : finrank ℂ E = 2) :
    Manifold.Orientation 𝓘(ℝ, E) M (Fin 4) :=
  (complexManifoldOrientation E M).reindex (finCongr (by rw [hE]))

variable [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The two inertia indices in the complex orientation are the dimensions of the self-dual and
anti-self-dual harmonic two-forms on the underlying real manifold. -/
theorem signature_intersectionForm_complexSurface (hE : finrank ℂ E = 2) :
    let o := complexSurfaceOrientation M hE
    sigPos (intersectionForm (k := 2) o).toQuadraticMap =
      finrank ℝ ((harmonicForms o (k := 2) (l := 2) rfl).comap (SmoothForm.selfDualForms o).subtype) ∧
    sigNeg (intersectionForm (k := 2) o).toQuadraticMap =
      finrank ℝ ((harmonicForms o (k := 2) (l := 2) rfl).comap (SmoothForm.antiSelfDualForms o).subtype) := by
  let o := complexSurfaceOrientation M hE
  exact ⟨sigPos_intersectionForm (k := 1) o even_two, sigNeg_intersectionForm (k := 1) o even_two⟩

end TauCeti.deRhamCohomology
