/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface

/-!
# Energy and the area of a homology class

For a closed two-form `σ` and a smooth pseudoholomorphic map on a closed connected Riemann
surface, the integral of the energy form is the area of the image of the fundamental class.
Here we use the complex orientation on the source, `SmoothTwoForm.energy` (with the factor
one half), and the signed area homomorphism `closedForms.classArea`. Tameness makes this
energy nonnegative but is not needed for the identity.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Lemma 2.2.1 (energy identity).
-/

public section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure closedForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X] {J : SmoothAlmostComplexStructure I X}

/-- The energy of a smooth pseudoholomorphic map from a closed connected Riemann surface
is the area of its integral homology class, in the complex orientation. -/
theorem energy_eq_classArea_mapFundamentalClass {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S]
    (σ : closedForms I X 2) {u : S → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    SmoothTwoForm.energy σ.val J (ofComplexManifold ℂ S)
        ((complexManifoldOrientation ℂ S).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) u =
      classArea σ ((complexHomologicalOrientation S).mapFundamentalClass
        Complex.finrank_real_complex ⟨u, hu.continuous⟩) := by
  rw [SmoothTwoForm.energy_eq_integralTopForm_mpullback (isPseudoholomorphic_iff.mp hhol),
    complexHomologicalOrientation_def]
  exact (closedForms.classArea_mapFundamentalClass Complex.finrank_real_complex _ hu σ).symm

end TauCeti
