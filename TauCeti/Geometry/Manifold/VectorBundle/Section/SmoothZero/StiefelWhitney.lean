/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Continuous
import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Exact.Pullback

/-!
# The second Stiefel–Whitney class of the zero set of a section of a complex bundle

Let `s` be a section of a complex vector bundle `L` over a compact manifold `X` which is transverse
to the zero section, and let `f : Z → X` be an immersion of a compact manifold into the zeros of `s`
whose tangent spaces are the kernels of the linearizations of `s`. The linearization gives an exact
sequence `0 → TZ → f^* TX → f^* L → 0`, so
`f^* w₂(TX) = w₂(TZ) + f^* c₁(L) mod 2`
(`TauCeti.singularCohomologyMap_tangentStiefelWhitneyClass_two_eq_add_of_zeros`), the case of
tangent bundles of
`TauCeti.singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact`.
This is the reduction modulo two of the adjunction formula. No orientation of `X` or of `Z` is
used, and the manifolds may have any models with corners.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Section 4 and Problem 14-B.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Section 1.4.
-/

public section

noncomputable section

open Bundle Module Function
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

variable {X E H Z Y H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [CompactSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ Y H'}
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ChartedSpace H' Z] [IsManifold J 1 Z]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
  {L : X → Type} [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle ℂ F L] [VectorBundle ℝ F L]
  [ContMDiffVectorBundle 1 F L I]

/-- **The mod two adjunction formula.** Let `f : Z → X` map a compact manifold to the zeros of a
`C¹` section `s` of a complex bundle `L`, with injective differentials whose images are the kernels
of the linearizations of `s`, and let these linearizations be surjective. Then
`f^* w₂(TX) = w₂(TZ) + f^* c₁(L) mod 2`. -/
theorem singularCohomologyMap_tangentStiefelWhitneyClass_two_eq_add_of_zeros
    (g : ContinuousRiemannianMetric E (TangentSpace I : X → Type))
    (h : ContinuousRiemannianMetric Y (TangentSpace J : Z → Type))
    {s : ∀ x, L x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 fun x ↦ TotalSpace.mk' F x (s x))
    (hreg : ∀ x, s x = 0 → Surjective (sectionLinearization (F := F) I id s x))
    {f : C(Z, X)} (hf : ContMDiff J I 1 f) (hfs : ∀ z, s (f z) = 0)
    (hinj : ∀ z, Injective (mfderiv J I f z))
    (hrange : ∀ z, (mfderiv J I f z).range = (sectionLinearization (F := F) I id s (f z)).ker) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (tangentStiefelWhitneyClass g 2) =
      tangentStiefelWhitneyClass h 2 +
        (TopCat.of Z).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
          ((TopCat.of Z).uliftIntegralCohomologyEquiv 2
            (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (firstChernClass F L))) := by
  rw [tangentStiefelWhitneyClass_def, tangentStiefelWhitneyClass_def]
  exact singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact g h
    (φ := fun z ↦ mfderiv J I f z)
    (ψ := fun z ↦ sectionLinearization (F := F) I id s (f z))
    (ContMDiff.continuous_tangentMap hf le_rfl)
    ((continuousOn_sectionLinearization hs).comp_continuous
      (Pullback.continuous_lift E (TangentSpace I) f) fun p ↦ hfs p.proj) hinj
    (fun z ↦ hreg _ (hfs z)) hrange

end TauCeti
