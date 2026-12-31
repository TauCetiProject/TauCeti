/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.EulerClass
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Topology.VectorBundle.Complex.EulerClass
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The first Chern number of a closed almost complex surface

Let `M` be a compact boundaryless smooth surface with an almost complex structure `J`, and orient
`M` by `J` (`TauCeti.SmoothAlmostComplexStructure.orientation`), so that every complex frame
`(e, J e)` is positive. The tangent bundle with `J` as multiplication by `i` is a complex line
bundle `(TM, J)` (`TauCeti.Bundle.ContinuousComplexStructure.Fiber`), and its first Chern class
evaluates on the fundamental class of `M` to the Euler characteristic:

`c₁(TM, J)[M] = χ(M)`

(`TauCeti.SmoothAlmostComplexStructure.evalFundamentalClass_firstChernClass_eq_eulerChar`). For a
surface of genus `g` this is `2 - 2g`, the tangent term of the adjunction formula for an embedded
pseudoholomorphic curve. The first Chern class of `(TM, J)` is the Euler class of the real tangent
bundle in the complex orientation of `J`
(`TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_fiber_eq_eulerClass`,
`TauCeti.SmoothAlmostComplexStructure.toVectorBundleOrientation_orientation`), and the Euler
number of the tangent bundle of a closed oriented manifold is its Euler characteristic
(`TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar`).

No integrability of `J` is used, and `M` need not be connected. For a compact Riemann surface with
its holomorphic tangent bundle the same identity is
`TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar`. On a Riemann surface,
the homological orientation of the complex orientation of its almost complex structure is its
canonical homological orientation
(`TauCeti.toHomologicalOrientation_orientation_ofComplexManifold`), so both identities evaluate on
the same fundamental class. A map between Riemann surfaces that is pseudoholomorphic with injective
derivative at the only point of its fibre carries the canonical local orientation there to that of
the target (`TauCeti.localHomologyMap_complexHomologicalOrientation_of_isPseudoholomorphicAt`).

## Main results

* `TauCeti.SmoothAlmostComplexStructure.evalFundamentalClass_firstChernClass_eq_eulerChar`:
  `c₁(TM, J)[M] = χ(M)` for a closed almost complex surface `M`.
* `TauCeti.toHomologicalOrientation_orientation_ofComplexManifold`: on a Riemann surface, the
  complex orientation of its almost complex structure gives its canonical homological orientation.
* `TauCeti.localHomologyMap_complexHomologicalOrientation_of_isPseudoholomorphicAt`: a map of
  Riemann surfaces, pseudoholomorphic with injective derivative at the only point of its fibre,
  carries local orientation to local orientation.
* `TauCeti.comap_complexHomologicalOrientation_of_isPseudoholomorphicAt`: an open embedding of a
  connected Riemann surface, pseudoholomorphic with injective derivative at one point, pulls the
  canonical homological orientation back to the canonical homological orientation.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula, whose tangent term is
  `c₁(TΣ)[Σ] = χ(Σ)`).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 and Corollary 11.12.
-/

public section

noncomputable section

open Module Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {X M : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, X) ∞ M] (J : SmoothAlmostComplexStructure 𝓘(ℝ, X) M) (n : ℕ∞)
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ X = 2 * finrank ℂ G)] (hX : finrank ℝ X = 2)

/-- **The first Chern number of a closed almost complex surface is its Euler characteristic.**
For a compact boundaryless surface `M` with an almost complex structure `J`, the first Chern class
of the complex line bundle `(TM, J)`, evaluated on the fundamental class of the complex orientation
of `M`, is the Euler characteristic of `M`: `c₁(TM, J)[M] = χ(M)`. -/
theorem evalFundamentalClass_firstChernClass_eq_eulerChar :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) M
    (((J.orientation hX).toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (firstChernClass G (J.toContMDiff n).toContinuousComplexStructure.Fiber)).down =
      eulerChar M := by
  rw [(J.toContMDiff n).toContinuousComplexStructure.firstChernClass_fiber_eq_eulerClass G hX,
    ← J.toVectorBundleOrientation_orientation hX n]
  exact Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar hX (J.orientation hX)

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti

section RiemannSurfaceOrientation

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, ℂ) ∞ M]

/-- The complex orientation of the almost complex structure of a Riemann surface is its canonical
homological orientation. -/
theorem toHomologicalOrientation_orientation_ofComplexManifold :
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ M).orientation
        Complex.finrank_real_complex).toHomologicalOrientation Complex.finrank_real_complex =
      complexHomologicalOrientation M := by
  rw [complexHomologicalOrientation_def,
    ← SmoothAlmostComplexStructure.orientation_ofComplexManifold,
    SmoothAlmostComplexStructure.orientation_reindex_finCongr]

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]
  [IsManifold 𝓘(ℝ, ℂ) ∞ N]

open SmoothAlmostComplexStructure in
/-- **Pseudoholomorphic maps preserve the local orientations of Riemann surfaces.** If a map
`φ : M → N` of Riemann surfaces is pseudoholomorphic at `x` with injective derivative there, and
`x` is the only point of `M` sent to `y = φ x`, then `φ` carries the canonical local orientation of
`M` at `x` to that of `N` at `y`. Nothing is assumed about `φ` away from `x` but continuity. -/
theorem localHomologyMap_complexHomologicalOrientation_of_isPseudoholomorphicAt (φ : C(M, N))
    {x : M} {y : N} (hxy : φ x = y) (h : φ ⁻¹' {y} ⊆ {x})
    (hφ : IsPseudoholomorphicAt (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ x)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ h (1 + 1)
        (complexHomologicalOrientation M x).val =
      (complexHomologicalOrientation N y).val := by
  rw [← toHomologicalOrientation_orientation_ofComplexManifold,
    ← toHomologicalOrientation_orientation_ofComplexManifold]
  exact
    Manifold.Orientation.localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt
      Complex.finrank_real_complex Complex.finrank_real_complex _ _ φ hxy h
      ((ofComplexManifold ℂ M).isOrientationPreservingAt_orientation Complex.finrank_real_complex
        Complex.finrank_real_complex hφ.mfderiv_apply_commute hinj)

open SmoothAlmostComplexStructure in
/-- **Pseudoholomorphic open embeddings of a connected Riemann surface pull back the canonical
orientation.** If an open embedding `φ : M → N` of a connected Riemann surface is pseudoholomorphic
at one point `x`, with injective derivative there, then it pulls the canonical homological
orientation of `N` back to that of `M`. Nothing is assumed about `φ` away from `x` but
continuity. -/
theorem comap_complexHomologicalOrientation_of_isPseudoholomorphicAt [ConnectedSpace M]
    {φ : C(M, N)} (hφo : IsOpenEmbedding φ) {x : M}
    (hφ : IsPseudoholomorphicAt (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ x)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x)) :
    (complexHomologicalOrientation N).comap hφo = complexHomologicalOrientation M := by
  refine HomologicalOrientation.eq_of_apply_eq (x := x)
    ((hφo.localOrientationEquiv x (1 + 1)).injective (Subtype.ext ?_))
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply,
    ← localHomologyMap_complexHomologicalOrientation_of_isPseudoholomorphicAt φ rfl
      (fun _ h ↦ hφo.injective h) hφ hinj, IsOpenEmbedding.coe_localOrientationEquiv,
    localHomologyIsoOfIsOpenEmbedding_hom]
  -- The two sides differ only in the bundling of `φ` as a continuous map, `⟨⇑φ, _⟩` against `φ`,
  -- which `congr` closes by structure eta.
  congr 1

end RiemannSurfaceOrientation

end TauCeti
