/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.BundleEquiv
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization.Pullback

/-!
# The incidence sign does not depend on the parametrization

Let `f : S → X` and `g : S' → X` be smooth pseudoholomorphic embeddings of closed Riemann surfaces
with `g = f ∘ φ` for a pseudoholomorphic diffeomorphism `φ : S' → S`. The incidence sign of `g`
through points `x : ι → S'` is that of `f` through the points `φ ∘ x`
(`TauCeti.SmoothEmbedding.normalIncidenceSign_of_comp_eq`). Both signs are defined through a normal
Cauchy–Riemann operator, but over different surfaces and on different bundles.

The proof compares the two operators. The normal space of `g` at `x` and that of `f` at `φ x` are
quotients of the same tangent space `T_{g x} X = T_{f (φ x)} X` by the same subspace, the tangent
plane of the curve. So the identity of `X` induces isomorphisms `N_g x ≃ N_f (φ x)`, which are
complex linear and depend smoothly on `x`: the complex normal bundle of `g` is the pullback of that
of `f` (`TauCeti.SmoothEmbedding.contMDiff_normalCompEquiv`). Under these isomorphisms the normal
operator of `g` is the normal operator of `f` pulled back along `φ`
(`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`), and the
incidence sign is invariant under isomorphisms of complex normal bundles covering a biholomorphism
and intertwining the normal operators
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_of_bundleEquiv`).

Two parametrizations of an embedded pseudoholomorphic image differ by such a `φ`, so the incidence
sign is an invariant of the image and of the points of `X`; see
`TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign_eq_of_range_eq`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve) and
  Appendix A.2 (determinant lines).
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S S' X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X} {g : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S' X}
  {J : SmoothAlmostComplexStructure I' X}
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn) (g.isImmersion.tangentRange x hn))
  {φ : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (h : f ∘ φ = g)

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The complex structure `J_N` on the normal bundle of `g`. -/
local notation "JNg" => (g.normalComplexStructure hn J hdim hJg)

variable [I'.Boundaryless] [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S']
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

include h in
/-- **The incidence sign of a curve does not depend on the parametrization.** Let `f : S → X` and
`g : S' → X` be smooth pseudoholomorphic embeddings of closed Riemann surfaces, with `g = f ∘ φ` for
a pseudoholomorphic diffeomorphism `φ : S' → S`. The incidence sign of `g` through points `x i` of
`S'` is the incidence sign of `f` through the points `φ (x i)` of `S`. -/
theorem normalIncidenceSign_of_comp_eq (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hg : IsPseudoholomorphic (ofComplexManifold ℂ S') J g)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S) φ)
    {ι : Type*} [Finite ι] (x : ι → S') :
    g.normalIncidenceSign P G J hn hdim hJg hg x =
      f.normalIncidenceSign P G J hn hdim hJ hf (φ ∘ x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  refine normalIncidenceSign_eq_of_bundleEquiv hn hdim hdim hJ hJg hf hg hφ
    (contMDiff_normalCompEquiv G hn hn hdim hJ hJg h (m := ∞) (by simp) (by simp))
    (fun ν hν₁ hν y v ↦ ?_) x
  -- The normal operator of `g` is that of `f` pulled back along `φ`, under the normal maps.
  refine ((JN).fiberEquiv (φ y)).injective
    ((fiberEquiv_normalCompEquiv hn hn hdim hJ hJg h y _).trans ?_)
  exact normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right hn hn h (by simp) (by simp)
    hdim (.of_forall hf.isPseudoholomorphicAt) (.of_forall hφ.isPseudoholomorphicAt) hJ hJg
    ((hν₁ (φ y)).mdifferentiableAt one_ne_zero) ((hν y).mdifferentiableAt one_ne_zero)
    (.of_forall fun z ↦
      normalMap_fiberEquiv_normalCompEquiv_symm hn hn hdim hJ hJg h z (ν (φ z))) v

end TauCeti.SmoothEmbedding
