/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.PeriodicTorus
public import TauCeti.Geometry.Symplectic.Manifold.Torus.RiemannSurface
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Symplectic.Manifold.Torus.FundamentalClass

/-!
# Orbit tori as embedded pseudoholomorphic curves

Let `φ` be a diffeomorphism of a finite-dimensional boundaryless manifold `M`, and `x` a periodic
point of `φ` of least period `d > 0`. Its orbit torus `(s, t) ↦ (s, [t, x])`
(`TauCeti.SmoothMappingTorus.orbitTorus`) embeds the torus `ℝ / ℤ × ℝ / dℤ` in
`(ℝ / ℤ)_s × Y_φ`, with image `(ℝ / ℤ) × γ` for the closed suspension orbit `γ` through `x`. For
an almost complex structure `J` on `(ℝ / ℤ) × Y_φ` sending `∂_s` to the suspension vector field
`T` along this image, for instance any block structure descended from a periodic family of
vertical structures satisfying the seam identity
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`), the orbit torus is
pseudoholomorphic for the standard structure of the parameter torus
(`TauCeti.SmoothMappingTorus.isPseudoholomorphic_periodicTorus_iff`).

This file shows that its image is then an embedded pseudoholomorphic image
(`TauCeti.SmoothMappingTorus.isEmbeddedPseudoholomorphicImage_range_orbitTorus`): the image of an
embedded `J`-holomorphic curve parametrized by the Riemann surface `ℂ ⧸ (ℤ + d i ℤ)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.ofAddCircleProd`). So the orbit tori of the primitive
periodic orbits of `φ` are candidates of the weighted count of embedded curves
(`TauCeti.embeddedCurveConfigurations`), with distinct orbits giving disjoint candidates
(`TauCeti.SmoothMappingTorus.disjoint_range_orbitTorus_iff`). For a periodic point whose period
`d` is not its least period, the orbit torus is a multiple cover of the embedded orbit torus of
its least period and is not injective (`TauCeti.SmoothMappingTorus.injective_orbitTorus_iff`); it
enters a configuration through a multiplicity on that image, not as a candidate of its own.

The class of such a candidate in `H₂((ℝ / ℤ) × Y_φ; ℤ)` is minus the integral class of the
parametrized orbit torus, the cross product `[ℝ / ℤ] × [γ]` of the time circle with the closed
orbit (`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass`)
(`TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus`). The
candidate carries the complex orientation of its parametrizing Riemann surface, that of the frame
`(∂_s, ∂_t)`, whose fundamental class is minus the cross product of the circuit classes of the two
circles
(`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`).

## Main results

* `TauCeti.SmoothMappingTorus.isEmbeddedPseudoholomorphicImage_range_orbitTorus`: the image of the
  orbit torus of a point of least period `d` is an embedded pseudoholomorphic image for every `J`
  with `J ∂_s = T` along it.
* `isEmbeddedPseudoholomorphicImage_range_orbitTorus_suspensionAlmostComplexStructure`, in the
  namespace `TauCeti.SmoothMappingTorus`: the same for the descended block structures.
* `TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus`: read with
  coefficients `ℤ`, the class of that image is minus the class of the orbit torus.
* `uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus_suspensionAlmostComplexStructure`, in
  the namespace `TauCeti.SmoothMappingTorus`: the same for the descended block structures.

## References

* E. Ionel and T. Parker, *Gromov invariants and symplectic maps*, Mathematische Annalen
  314 (1999), 127–158 (tori associated to periodic orbits).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1 (configurations of embedded curves).
-/

public section

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.SmoothMappingTorus

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
  [Fact (0 < (d : ℝ))]

/-- **Orbit tori are embedded pseudoholomorphic images.** Let `x` be a periodic point of `φ` of
least period `d > 0`, and `J` an almost complex structure on `(ℝ / ℤ) × Y_φ` sending `∂_s` to the
suspension vector field `T` along the orbit torus of `x`. Then the image `(ℝ / ℤ) × γ` of the
orbit torus is an embedded `J`-holomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_range_orbitTorus
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hmin : minimalPeriod φ x = d)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    IsEmbeddedPseudoholomorphicImage J (range (orbitTorus φ hx)) := by
  rw [← periodicTorus_eq_orbitTorus] at hJ ⊢
  exact ((isPseudoholomorphic_periodicTorus_iff hx).2 hJ).isEmbeddedPseudoholomorphicImage_range
    ((isImmersion_periodicTorus hx (by simp)).of_le (by simp))
    (periodicTorus_eq_orbitTorus hx ▸ (injective_orbitTorus_iff hx).2 hmin)

/-- **Orbit tori are embedded pseudoholomorphic images for the block structures.** The image of
the orbit torus of a periodic point of least period `d > 0` is an embedded pseudoholomorphic image
for every block almost complex structure descended from a periodic family of vertical structures
satisfying the seam identity. -/
theorem isEmbeddedPseudoholomorphicImage_range_orbitTorus_suspensionAlmostComplexStructure
    {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
    {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (K p).toLinearMap.toContinuousLinearMap)}
    {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
    {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}
    (hmin : minimalPeriod φ x = d) :
    IsEmbeddedPseudoholomorphicImage (suspensionAlmostComplexStructure φ hK hs ht)
      (range (orbitTorus φ hx)) :=
  isEmbeddedPseudoholomorphicImage_range_orbitTorus hx hmin fun y _ ↦
    suspensionAlmostComplexStructure_apply_symm_one_zero φ hK hs ht y

end Image

/-! ### The class of an orbit torus -/

section HomologyClass

-- The integral class of the orbit torus is defined for models in `Type`.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
  [Fact (0 < (d : ℝ))]

/-- **The class of an orbit torus.** Let `x` be a periodic point of `φ` of least period `d > 0`,
and `J` an almost complex structure on `(ℝ / ℤ) × Y_φ` sending `∂_s` to the suspension vector
field `T` along the orbit torus of `x`. Read with coefficients `ℤ`, the class of the embedded
`J`-holomorphic image `(ℝ / ℤ) × γ` of the orbit torus, for the complex orientation of its
parametrizing Riemann surface, is minus the integral class `[ℝ / ℤ] × [γ]` of the parametrized
orbit torus. -/
theorem uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hmin : minimalPeriod φ x = d)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        (embeddedCurveClass J (range (orbitTorus φ hx))) =
      -orbitTorusHomologyClass hx := by
  rw [← periodicTorus_eq_orbitTorus] at hJ
  -- The orbit torus parametrizes an embedded curve through `ℂ ⧸ (ℤ + d i ℤ)`.
  have hhol := (isPseudoholomorphic_periodicTorus_iff hx).2 hJ
  have hu : IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 1 (periodicTorus φ hx) :=
    (isImmersion_periodicTorus hx (by simp)).of_le (by simp)
  have hinj := periodicTorus_eq_orbitTorus hx ▸ (injective_orbitTorus_iff hx).2 hmin
  have hcont : (⟨periodicTorus φ hx, hu.contMDiff.continuous⟩ :
      C(UnitAddCircle × AddCircle (d : ℝ), UnitAddCircle × SmoothMappingTorus φ)) =
      ⟨orbitTorus φ hx, continuous_orbitTorus hx⟩ :=
    ContinuousMap.ext fun p ↦ congrFun (periodicTorus_eq_orbitTorus hx) p
  rw [← periodicTorus_eq_orbitTorus,
    ← EmbeddedPseudoholomorphicCurve.range_toFun_ofAddCircleProd hu hinj hhol,
    embeddedCurveClass_range,
    EmbeddedPseudoholomorphicCurve.uliftIntHomologyIso_homologyClass_ofAddCircleProd, hcont,
    singularHomologyMap_orbitTorus_addCircleProdFundamentalClass]

/-- **The class of an orbit torus for the block structures.** Read with coefficients `ℤ`, the class
of the image of the orbit torus of a periodic point of least period `d > 0`, an embedded
pseudoholomorphic image for every block almost complex structure descended from a periodic family
of vertical structures satisfying the seam identity, is minus the integral class of the
parametrized orbit torus. -/
theorem uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus_suspensionAlmostComplexStructure
    {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
    {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (K p).toLinearMap.toContinuousLinearMap)}
    {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
    {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}
    (hmin : minimalPeriod φ x = d) :
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        (embeddedCurveClass (suspensionAlmostComplexStructure φ hK hs ht)
          (range (orbitTorus φ hx))) =
      -orbitTorusHomologyClass hx :=
  uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin fun y _ ↦
    suspensionAlmostComplexStructure_apply_symm_one_zero φ hK hs ht y

end HomologyClass

end TauCeti.SmoothMappingTorus
