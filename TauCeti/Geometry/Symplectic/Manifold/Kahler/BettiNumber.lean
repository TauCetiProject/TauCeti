/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Kahler.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# The first Betti number of a compact Kähler surface is even

Let `M` be a compact Hausdorff smooth four-manifold carrying a Kähler pair `(σ, J)`
(`TauCeti.SmoothTwoForm.IsKahler`): a closed two-form `σ` compatible with an almost complex
structure `J` whose Nijenhuis tensor vanishes. Then the first de Rham Betti number of `M` is even
(`TauCeti.SmoothTwoForm.IsKahler.even_finrank_deRhamCohomology_one`).

This repackages `TauCeti.SeibergWitten.even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero`,
which is stated for an oriented Riemannian four-manifold modelled on `CoordinateSpace 4` with an
orthogonal `J` compatible with the orientation, whose Kähler two-form `⟪J ·, ·⟫` is closed. The
Kähler pair supplies all of these data:

* the metric is `g(u, w) = σ(u, J w)` (`TauCeti.SmoothTwoForm.Compatible.metric`), for which `J`
  is orthogonal with Kähler two-form `σ`
  (`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq`);
* the orientation is the symplectic orientation of `σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`), with which `J` is compatible
  (`TauCeti.SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic`).

A manifold modelled on any four-dimensional normed space `E` is first remodelled on
`CoordinateSpace 4`, by following its charts with a linear isomorphism
(`Diffeomorph.chartedSpaceCompDiffeomorph`). The identity is then a diffeomorphism between the two
atlases, along which the Kähler pair pulls back (`TauCeti.SmoothTwoForm.IsKahler.pullback`) and the
de Rham cohomology is unchanged (`TauCeti.deRhamCohomology.equivOfDiffeomorph`).

On a compact symplectic manifold the even-degree Betti numbers are nonzero (the powers `[σ]ᵏ`
are nonzero), so they cannot tell Kähler surfaces apart from symplectic ones, while the parity of
`b₁` can; it applies to the Kodaira–Thurston manifold, whose first Betti number is three.

## References

* W. Barth, K. Hulek, C. Peters and A. Van de Ven, *Compact Complex Surfaces*, 2nd ed., Springer,
  2004, Theorem IV.2.7.
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.2:
  the odd Betti numbers of a compact Kähler manifold are even.
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

/-- The parity of `b₁` on the model `CoordinateSpace 4`, where the Seiberg–Witten statement
applies directly. -/
private theorem IsKahler.even_finrank_deRhamCohomology_one_coordinateSpace {M : Type*}
    [TopologicalSpace M] [ChartedSpace (CoordinateSpace 4) M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, CoordinateSpace 4) ∞ M] {σ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace 4) M}
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace 4) M} (hσ : σ.IsKahler J) :
    Even (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace 4) M 1)) := by
  have hc := hσ.compatible
  have hn := hσ.isNondegenerate
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace 4) x) :=
    ⟨hc.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace 4) ∞ (CoordinateSpace 4)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace 4) x) :=
    Bundle.instIsContMDiffRiemannianBundle hc.metric
  have hk : finrank ℝ (CoordinateSpace 4) = 2 + 2 := finrank_euclideanSpace_fin
  have hJo : J.IsCompatibleOrientation (hn.orientation hk) :=
    SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic _ hn hc.inner_eq_eval₂
      fun x ↦ (hn.orientationAt_orientation hk x).symm
  have hω := SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hc.inner_eq_eval₂
  exact SeibergWitten.even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero hJo
    (by rw [hω]; exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ.isClosed)
    hσ.nijenhuis_eq_zero

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}

/-- **The first Betti number of a compact Kähler surface is even.** If a compact Hausdorff
four-manifold carries a Kähler pair `(σ, J)`, its first de Rham cohomology has even dimension. -/
theorem IsKahler.even_finrank_deRhamCohomology_one (hσ : σ.IsKahler J) (hE : finrank ℝ E = 4) :
    Even (finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M 1)) := by
  -- Remodel `M` on `CoordinateSpace 4` along a linear isomorphism of the model spaces.
  let Φ : E ≃ₘ[ℝ] CoordinateSpace 4 :=
    (ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)).toDiffeomorph
  let : ChartedSpace (CoordinateSpace 4) M := Φ.toHomeomorph.chartedSpaceComp M
  have : IsManifold 𝓘(ℝ, CoordinateSpace 4) ∞ M := Φ.isManifold_chartedSpaceComp M
  let D := Φ.chartedSpaceCompDiffeomorph M
  rw [(deRhamCohomology.equivOfDiffeomorph D 1).finrank_eq]
  exact (hσ.pullback D).even_finrank_deRhamCohomology_one_coordinateSpace

end TauCeti.SmoothTwoForm
