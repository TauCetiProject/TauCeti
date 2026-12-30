/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.BundleEquiv
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization

/-!
# The normal operator on coverings of a reparametrized curve

Let `f : M → X` be a pseudoholomorphic embedding and `g = f ∘ φ` its reparametrization by a
pseudoholomorphic diffeomorphism `φ : M' → M`. A covering `ψ : R → M'` of the domain of `g` is, up
to `φ`, the covering `φ ∘ ψ : R → M` of the domain of `f`. This file shows that the normal
Cauchy–Riemann operators of `g` and of `f`, pulled back to `R` along these two maps, are the same
operator, under the isomorphisms `N_g y ≃ N_f (φ y)` of the normal spaces
(`TauCeti.SmoothEmbedding.cauchyRiemannOperatorPullback_normalCompEquiv`). So whether the normal
operator of an embedded curve has a kernel on its coverings depends only on the image of the curve.

The map `ψ` need not be a covering: any pseudoholomorphic map will do. The proof combines the
naturality of the normal operator under `φ`
(`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`) with the
naturality of pullbacks under bundle isomorphisms
(`TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_comp_apply_of_bundleEquiv`).

## Main results

* `TauCeti.SmoothEmbedding.cauchyRiemannOperatorPullback_normalCompEquiv`: the pullbacks of the
  normal operators of `g = f ∘ φ` and of `f` correspond.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the normal operator of a curve on its coverings).
-/

public section

noncomputable section

open Bundle Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E E₀ V P H H₀ H₁ H' M M' R X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E H₀} {I₁ : ModelWithCorners ℝ E₀ H₁}
  {I' : ModelWithCorners ℝ V H'} [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₀ M'] [IsManifold I₀ ∞ M']
  [TopologicalSpace R] [ChartedSpace H₁ R] [IsManifold I₁ ∞ R]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  {f : SmoothEmbedding I I' ∞ M X} {g : SmoothEmbedding I₀ I' ∞ M' X}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₀ M'}
  {i : SmoothAlmostComplexStructure I₁ R} {J : SmoothAlmostComplexStructure I' X}
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn) (g.isImmersion.tangentRange x hn))
  {φ : M' ≃ₘ⟮I₀, I⟯ M} (h : f ∘ φ = g)

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The complex structure `J_N` on the normal bundle of `g`. -/
local notation "JNg" => (g.normalComplexStructure hn J hdim hJg)

/-- **The normal operator on coverings of a reparametrized curve.** Let `f : M → X` and `g = f ∘ φ`
be pseudoholomorphic embeddings, for a pseudoholomorphic diffeomorphism `φ : M' → M`, and let
`ψ : R → M'` be pseudoholomorphic. Under the isomorphisms `N_g y ≃ N_f (φ y)` of the normal spaces,
the pullback along `ψ` of the normal operator of `g` is the pullback along `φ ∘ ψ` of the normal
operator of `f`, on the sections `σ` of `ψ*N_g` differentiable at the point in question. -/
theorem cauchyRiemannOperatorPullback_normalCompEquiv
    (hf : IsPseudoholomorphic j J f) (hg : IsPseudoholomorphic j' J g)
    (hφ : IsPseudoholomorphic j' j φ) {ψ : C^∞⟮I₁, R; I₀, M'⟯} (hψ : IsPseudoholomorphic i j' ψ)
    {σ : letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      Π x, ((ψ : R → M') *ᵖ (JNg).Fiber) x} {x : R}
    (hσ : letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I₁ (I₁.prod 𝓘(ℝ, G))
        (fun x ↦ TotalSpace.mk' G (E := (ψ : R → M') *ᵖ (JNg).Fiber) x (σ x)) x)
    (v : TangentSpace I₁ x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
    haveI := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
    haveI := g.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJg
    cauchyRiemannOperatorPullback G i (φ.toContMDiffMap.comp ψ)
        (f.normalCauchyRiemannOperator P hn j J hdim hJ)
        (fun z ↦ normalCompEquiv hn hn hdim hJ hJg h (ψ z) (σ z)) x v =
      normalCompEquiv hn hn hdim hJ hJg h (ψ x)
        (cauchyRiemannOperatorPullback G i ψ
          (g.normalCauchyRiemannOperator P hn j' J hdim hJg) σ x v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  have := g.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJg
  have : IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  have hΦ := contMDiff_normalCompEquiv G hn hn hdim hJ hJg h (m := ∞) (by simp) (by simp)
  refine (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := g) (hn := hn) P G
      (by simp) hdim hg).cauchyRiemannOperatorPullback_comp_apply_of_bundleEquiv
    (θ := φ.toContMDiffMap) hψ hΦ (fun s hs hs' v ↦ ?_) hσ v
  -- The normal operator of `g` is that of `f` pulled back along `φ`, under the normal maps.
  refine ((JN).fiberEquiv (φ (ψ x))).injective
    ((fiberEquiv_normalCompEquiv hn hn hdim hJ hJg h (ψ x) _).trans ?_)
  exact normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right hn hn h (by simp) (by simp)
    hdim (.of_forall hf.isPseudoholomorphicAt) (.of_forall hφ.isPseudoholomorphicAt) hJ hJg
    (hs.self_of_nhds.mdifferentiableAt (by simp)) hs'
    (.of_forall fun z ↦
      normalMap_fiberEquiv_normalCompEquiv_symm hn hn hdim hJ hJg h z (s (φ z))) v

end TauCeti.SmoothEmbedding
