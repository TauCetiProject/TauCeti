/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Pullback

/-!
# The incidence sign under isomorphisms of complex normal bundles

Let `f : S → X` and `g : S' → X'` be smooth pseudoholomorphic embeddings of closed Riemann surfaces
into almost complex manifolds `(X, J)` and `(X', K)`, and let `φ : S' → S` be a pseudoholomorphic
diffeomorphism. A smooth family of complex linear isomorphisms `Φ x : N_g x ≃ N_f (φ x)` of the
complex normal bundles which intertwines the normal Cauchy–Riemann operators identifies the
incidence sign of `g` through points `x i` with that of `f` through the points `φ (x i)`
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_of_bundleEquiv`): the incidence sign of a real
Cauchy–Riemann operator is invariant under bundle isomorphisms covering a biholomorphism
(`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_bundleEquiv`).

This is the common step of the invariance of the incidence sign under reparametrization of the
source (`TauCeti.SmoothEmbedding.normalIncidenceSign_of_comp_eq`) and under pseudoholomorphic maps
of the target (`TauCeti.SmoothEmbedding.normalIncidenceSign_of_comp_left_eq`).

## Main results

* `TauCeti.SmoothEmbedding.normalIncidenceSign_eq_of_bundleEquiv`: a smooth isomorphism of complex
  normal bundles intertwining the normal operators preserves the incidence sign.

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

variable {V V' P P' H' H'' S S' X X' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ V' H''} [I''.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S'] [T2Space S'] [CompactSpace S']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H'' X'] [IsManifold I'' ∞ X']
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]
  {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X} {g : SmoothEmbedding 𝓘(ℝ, ℂ) I'' ∞ S' X'}
  {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I'' X'}
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hK : ∀ x, MapsTo (K (g x)) (g.isImmersion.tangentRange x hn) (g.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The complex structure `K_N` on the normal bundle of `g`. -/
local notation "KN" => (g.normalComplexStructure hn K hdim' hK)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' ∞ V' (fun y : X' ↦ TangentSpace I'' y)]

/-- **The incidence sign under isomorphisms of complex normal bundles.** Let `f : S → X` and
`g : S' → X'` be smooth pseudoholomorphic embeddings of closed Riemann surfaces, `φ : S' → S` a
pseudoholomorphic diffeomorphism, and `Φ x : N_g x ≃ N_f (φ x)` a smooth family of complex linear
isomorphisms of the complex normal bundles. If `Φ` carries the normal operator of `g` to that of `f`
on `C¹` sections, read through `φ`, then the incidence sign of `g` through points `x i` of `S'` is
the incidence sign of `f` through the points `φ (x i)` of `S`. -/
theorem normalIncidenceSign_eq_of_bundleEquiv
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hg : IsPseudoholomorphic (ofComplexManifold ℂ S') K g) {φ : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S) φ)
    {Φ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn hdim'
      letI := g.normalSpaceVectorBundle hn hdim'
      ∀ x, (KN).Fiber x ≃L[ℂ] ((φ : S' → S) *ᵖ (JN).Fiber) x}
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn hdim'
      letI := g.normalSpaceVectorBundle hn hdim'
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      letI := VectorBundle.restrictScalars ℝ ℂ G' (KN).Fiber
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G' →L[ℝ] G)) ∞ fun x ↦
        TotalSpace.mk' (G' →L[ℝ] G)
          (E := fun x ↦ (KN).Fiber x →L[ℝ] ((φ : S' → S) *ᵖ (JN).Fiber) x) x
          ((Φ x).restrictScalars' ℝ : (KN).Fiber x →L[ℝ] ((φ : S' → S) *ᵖ (JN).Fiber) x))
    (hD : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn hdim'
      letI := g.normalSpaceVectorBundle hn hdim'
      ∀ ν : Π y, (JN).Fiber y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1 (fun y ↦ TotalSpace.mk' G y (ν y)) →
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G')) 1
          (fun y ↦ TotalSpace.mk' G' y ((Φ y).symm (ν (φ y)))) →
        ∀ y w, Φ y (g.normalCauchyRiemannOperator P' hn (ofComplexManifold ℂ S') K hdim' hK
            (fun z ↦ (Φ z).symm (ν (φ z))) y w) =
          f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ ν (φ y)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y w))
    {ι : Type*} [Finite ι] (x : ι → S') :
    g.normalIncidenceSign P' G' K hn hdim' hK hg x =
      f.normalIncidenceSign P G J hn hdim hJ hf (φ ∘ x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim'
  let := g.normalSpaceVectorBundle hn hdim'
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G' (KN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  have := g.contMDiffVectorBundle_normalComplexStructure hn K G' (m := ∞) (by simp) hdim' hK
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := G) (V := (JN).Fiber)
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S') (F := G') (V := (KN).Fiber)
  rw [f.normalIncidenceSign_eq J hn hdim hJ hf (φ ∘ x) A (p := 4) (by norm_num) (by norm_num)
      (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)),
    g.normalIncidenceSign_eq K hn hdim' hK hg x B (p := 4) (by norm_num) (by norm_num)
      (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num))]
  exact IsRealCauchyRiemannOperator.incidenceSign_eq_of_bundleEquiv A hφ _ _ _ _ B hΦ
    (fun ν hν ↦ hD ν ν.contMDiff hν) _ _ _ _ x

end TauCeti.SmoothEmbedding
