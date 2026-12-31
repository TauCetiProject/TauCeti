/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.AmbientStability
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Dilation

/-!
# Dilation invariance of strict stability with the radial weight

The weight `|X|` is homogeneous of degree one, so the dilates of a map into a Euclidean space that
is strictly stable with weight `|X|` are strictly stable with weight `|X|` and the same constant.
-/

open Bundle CovariantDerivative Manifold MeasureTheory TauCeti TauCeti.Manifold
open TauCeti.Manifold.Cone (ambientRadialWeight ambientRadialWeight_apply)
open scoped ContDiff Manifold NNReal

public section

namespace TauCeti.Examples.StabilityDilation

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [LindelofSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}

/-- Dilates of a hypersurface strictly stable with weight `|X|` are strictly stable with weight
`|X|` and the same constant. -/
example {f : M → F} {t : ℝ} (ht : t ≠ 0) {κ : ℝ≥0}
    (h : IsAmbientStrictlyStableWith (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun p : WithMetric g ↦ f p.ofWithMetric) (riemannianVolume I _) ambientRadialWeight κ) :
    IsAmbientStrictlyStableWith (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun p : WithMetric (g.rescale (fun _ ↦ t ^ 2) contMDiff_const
        fun _ ↦ sq_pos_of_ne_zero ht) ↦ t • f p.ofWithMetric)
      (riemannianVolume I _) ambientRadialWeight κ :=
  (isAmbientStrictlyStableWith_const_smul_rescale_iff ht fun x ↦ by
    simp only [ambientRadialWeight_apply, nnNorm_smul]).2 h

end TauCeti.Examples.StabilityDilation
