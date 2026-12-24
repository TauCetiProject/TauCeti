/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization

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
of `f`. Under these isomorphisms the normal operator of `g` is the normal operator of `f` pulled
back along `φ`
(`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`), and the
incidence sign of a real Cauchy–Riemann operator is invariant under bundle isomorphisms covering a
biholomorphism (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_bundleEquiv`).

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

include h in
/-- The real linear isomorphism `T_{g x} X ⧸ range dg_x ≃ T_{f (φ x)} X ⧸ range df_{φ x}` of the
normal spaces of a reparametrized embedding `g = f ∘ φ`, induced by the identity of `X`. -/
private def normalReparamEquiv (x : S') :
    g.isImmersion.NormalSpace x hn ≃L[ℝ] f.isImmersion.NormalSpace (φ x) hn :=
  g.normalSpaceEquiv f (u := φ) (v := _root_.id) hn hn
    (by rw [mfderiv_id]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
    (φ.isInvertible_mfderiv (x := x) (by simp)).surjective (.of_eq h.symm)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℂ) ∞ S']
  [IsManifold I' ∞ X] in
private theorem normalReparamEquiv_apply (x : S') (w : g.isImmersion.NormalSpace x hn) :
    normalReparamEquiv hn h x w =
      g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm) w :=
  DFunLike.congr_fun (normalSpaceEquiv_toContinuousLinearMap g f hn hn _ _ _) w

/-- The isomorphisms `N_g x ≃ N_f (φ x)` of the normal spaces of `g = f ∘ φ` and of `f` intertwine
the normal complex structures. -/
private theorem normalReparamEquiv_normalComplexStructure (x : S')
    (w : g.isImmersion.NormalSpace x hn) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    normalReparamEquiv hn h x (JNg x w) = JN (φ x) (normalReparamEquiv hn h x w) := by
  rw [normalReparamEquiv_apply, normalReparamEquiv_apply, normalComplexStructure_apply,
    normalComplexStructure_apply]
  exact normalMap_normalComplexStructureAt (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
    (isPseudoholomorphicAt_id J _) (hJg x) (hJ (φ x)) w

/-- **The complex normal bundle of a reparametrized curve is the pullback**: the complex linear
isomorphisms `N_g x ≃ N_f (φ x)` for `g = f ∘ φ`. -/
private def normalFiberReparamEquiv (x : S') :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    (JNg).Fiber x ≃L[ℂ] ((φ : S' → S) *ᵖ (JN).Fiber) x :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := g.normalSpaceFiberBundle hn hdim
  letI := g.normalSpaceVectorBundle hn hdim
  (JNg).fiberEquivOfIntertwines (JN) (f := φ) (normalReparamEquiv hn h)
    (normalReparamEquiv_normalComplexStructure hn hdim hJ hJg h) x

private theorem fiberEquiv_normalFiberReparamEquiv (x : S')
    (w : letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      (JNg).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    (JN).fiberEquiv (φ x) (normalFiberReparamEquiv hn hdim hJ hJg h x w) =
      g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm) ((JNg).fiberEquiv x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfIntertwines (JNg) (JN)
    (f := φ) _ _ x w).trans (normalReparamEquiv_apply hn h x _)

variable (G) in
/-- The isomorphism of the normal bundle of `g = f ∘ φ` with the pullback of that of `f` is
smooth. -/
private theorem contMDiff_normalFiberReparamEquiv :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] G)) ∞ (fun x ↦
      TotalSpace.mk' (G →L[ℝ] G)
        (E := fun x ↦ (JNg).Fiber x →L[ℝ] ((φ : S' → S) *ᵖ (JN).Fiber) x) x
        ((normalFiberReparamEquiv hn hdim hJ hJg h x).restrictScalars' ℝ :
          (JNg).Fiber x →L[ℝ] ((φ : S' → S) *ᵖ (JN).Fiber) x)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
  have := FiniteDimensional.completeSpace ℝ G
  -- On the real normal bundles the isomorphism is the smooth map induced by the identity of `X`.
  have hN := contMDiff_normalBundleMap (P := P) (P' := P) (r := ∞) g f hn hn (by simp) (by simp)
    hdim hdim (u := φ) contMDiff_id h.symm
  refine (contMDiff_hom_bundle_iff _).2 ((Bundle.Pullback.contMDiff_iff φ φ.contMDiff).2
    ⟨contMDiff_proj _, ?_⟩)
  refine (((JN).contMDiff_totalSpace_fiberEquiv_symm G
    (f.contMDiff_normalComplexStructure hn J (m := ∞) (by simp) hdim hJ)).comp (hN.comp
      ((JNg).contMDiff_totalSpace_fiberEquiv G
        (g.contMDiff_normalComplexStructure hn J (m := ∞) (by simp) hdim hJg)))).congr fun p ↦ ?_
  obtain ⟨x, w⟩ := p
  rw [Function.comp_apply, Function.comp_apply, normalBundleMap_apply]
  refine congrArg (TotalSpace.mk' G (E := (JN).Fiber) (φ x)) (((JN).fiberEquiv (φ x)).injective ?_)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars']
  refine (fiberEquiv_normalFiberReparamEquiv hn hdim hJ hJg h x w).trans ?_
  simp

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
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  have := g.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJg
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := G) (V := (JN).Fiber)
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S') (F := G) (V := (JNg).Fiber)
  rw [f.normalIncidenceSign_eq J hn hdim hJ hf (φ ∘ x) A (p := 4) (by norm_num) (by norm_num)
      (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)),
    g.normalIncidenceSign_eq J hn hdim hJg hg x B (p := 4) (by norm_num) (by norm_num)
      (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num))]
  refine IsRealCauchyRiemannOperator.incidenceSign_eq_of_bundleEquiv A hφ _ _ _ _ B
    (contMDiff_normalFiberReparamEquiv G hn hdim hJ hJg h) (fun ν hν y v ↦ ?_) _ _ _ _ x
  -- The normal operator of `g` is that of `f` pulled back along `φ`, under the normal maps.
  refine ((JN).fiberEquiv (φ y)).injective
    ((fiberEquiv_normalFiberReparamEquiv hn hdim hJ hJg h y _).trans ?_)
  exact normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right hn hn h (by simp) (by simp)
    hdim (.of_forall hf.isPseudoholomorphicAt) (.of_forall hφ.isPseudoholomorphicAt) hJ hJg
    ((ν.contMDiff (φ y)).mdifferentiableAt one_ne_zero) ((hν y).mdifferentiableAt one_ne_zero)
    (.of_forall fun z ↦ (fiberEquiv_normalFiberReparamEquiv hn hdim hJ hJg h z _).symm.trans
      (congrArg ((JN).fiberEquiv (φ z)) ((normalFiberReparamEquiv hn hdim hJ hJg h
        z).apply_symm_apply (ν (φ z))))) v

end TauCeti.SmoothEmbedding
