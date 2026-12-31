/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map

/-!
# The complex normal bundle of a reparametrized curve

Let `f : M → X` and `g : M' → X` be embeddings of real manifolds of the same dimension with
`g = f ∘ φ` for a diffeomorphism `φ : M' → M`, whose tangent spaces are invariant under an almost
complex structure `J` on `X`, so that their normal bundles carry the induced complex structures.
No complex structure on `M` or `M'` is needed; the motivating case is that of curves, where `M` and
`M'` are Riemann surfaces. The normal space of `g` at `x` and that of `f` at `φ x` are quotients of
the same tangent space `T_{g x} X = T_{f (φ x)} X` by the same subspace, the tangent space of the
embedded manifold. So the identity of `X` induces complex linear isomorphisms `N_g x ≃ N_f (φ x)`
(`TauCeti.SmoothEmbedding.normalCompEquiv`), which depend smoothly on `x`
(`TauCeti.SmoothEmbedding.contMDiff_normalCompEquiv`): the complex normal bundle of `g` is the
pullback of that of `f`. This is the embedded counterpart of the isomorphism `N_(u ∘ φ) ≃ φ*N_u`
of generalized normal bundles (`TauCeti.contMDiff_generalizedNormalCompEquiv`).

## Main definitions

* `TauCeti.SmoothEmbedding.normalCompEquiv`: the isomorphism `N_g x ≃ (φ^* N_f) x`.

## Main results

* `TauCeti.SmoothEmbedding.fiberEquiv_normalCompEquiv`: on the real normal spaces it is the normal
  map induced by the identity of `X`.
* `TauCeti.SmoothEmbedding.fiberEquiv_normalCompEquiv_symm`: on the real normal spaces its inverse
  is the inverse of that normal map.
* `TauCeti.SmoothEmbedding.contMDiff_normalCompEquiv`: it is `C^m` when `f` and `g` are
  `C^(m + 1)`.
* `TauCeti.SmoothEmbedding.normalCompEquiv_normalCauchyRiemannOperator`: it carries the normal
  Cauchy–Riemann operator of `g` to that of `f`, pulled back along `φ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve).
-/

public section

noncomputable section

open Bundle Filter Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {E V P H H₀ H' M M' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace H₀] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E H₀} {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₀ M'] [IsManifold I₀ ∞ M']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I₀ I' n' M' X}
  {J : SmoothAlmostComplexStructure I' X}
  (hn : n ≠ 0) (hn' : n' ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn')
    (g.isImmersion.tangentRange x hn'))
  {φ : M' ≃ₘ⟮I₀, I⟯ M} (h : f ∘ φ = g)

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The complex structure `J_N` on the normal bundle of `g`. -/
local notation "JNg" => (g.normalComplexStructure hn' J hdim hJg)

include h in
/-- The real linear isomorphism `T_{g x} X ⧸ range dg_x ≃ T_{f (φ x)} X ⧸ range df_{φ x}` of the
normal spaces of a reparametrized embedding `g = f ∘ φ`, induced by the identity of `X`. -/
private def normalSpaceCompEquiv (x : M') :
    g.isImmersion.NormalSpace x hn' ≃L[ℝ] f.isImmersion.NormalSpace (φ x) hn :=
  g.normalSpaceEquiv f (u := φ) (v := _root_.id) hn' hn
    (by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id)
    (φ.isInvertible_mfderiv (x := x) (by simp)).surjective (.of_eq h.symm)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold I₀ ∞ M']
  [IsManifold I' ∞ X] in
private theorem normalSpaceCompEquiv_apply (x : M') (w : g.isImmersion.NormalSpace x hn') :
    normalSpaceCompEquiv hn hn' h x w =
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) w :=
  DFunLike.congr_fun (normalSpaceEquiv_toContinuousLinearMap g f hn' hn _ _ _) w

/-- The isomorphisms `N_g x ≃ N_f (φ x)` of the normal spaces of `g = f ∘ φ` and of `f` intertwine
the normal complex structures. -/
private theorem normalSpaceCompEquiv_normalComplexStructure (x : M')
    (w : g.isImmersion.NormalSpace x hn') :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    normalSpaceCompEquiv hn hn' h x (JNg x w) = JN (φ x) (normalSpaceCompEquiv hn hn' h x w) := by
  rw [normalSpaceCompEquiv_apply, normalSpaceCompEquiv_apply, normalComplexStructure_apply,
    normalComplexStructure_apply]
  exact normalMap_normalComplexStructureAt (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
    (isPseudoholomorphicAt_id J _) (hJg x) (hJ (φ x)) w

/-- **The complex normal bundle of a reparametrized curve is the pullback**: the complex linear
isomorphisms `N_g x ≃ N_f (φ x)` for `g = f ∘ φ`. -/
def normalCompEquiv (x : M') :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    (JNg).Fiber x ≃L[ℂ] ((φ : M' → M) *ᵖ (JN).Fiber) x :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := g.normalSpaceFiberBundle hn' hdim
  letI := g.normalSpaceVectorBundle hn' hdim
  (JNg).fiberEquivOfIntertwines (JN) (f := φ) (normalSpaceCompEquiv hn hn' h)
    (normalSpaceCompEquiv_normalComplexStructure hn hn' hdim hJ hJg h) x

/-- Read in the real normal spaces, the isomorphism `N_g x ≃ N_f (φ x)` is the normal map induced
by the identity of `X`. -/
@[simp]
theorem fiberEquiv_normalCompEquiv (x : M')
    (w : letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      (JNg).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    (JN).fiberEquiv (φ x) (normalCompEquiv hn hn' hdim hJ hJg h x w) =
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) ((JNg).fiberEquiv x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfIntertwines (JNg) (JN)
    (f := φ) _ _ x w).trans (normalSpaceCompEquiv_apply hn hn' h x _)

/-- The normal map `N_g x → N_f (φ x)` induced by the identity of `X` undoes the inverse of the
isomorphism `N_g x ≃ N_f (φ x)`. -/
theorem normalMap_fiberEquiv_normalCompEquiv_symm (x : M')
    (v : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (JN).Fiber (φ x)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
        ((JNg).fiberEquiv x ((normalCompEquiv hn hn' hdim hJ hJg h x).symm v)) =
      (JN).fiberEquiv (φ x) v := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  exact (fiberEquiv_normalCompEquiv hn hn' hdim hJ hJg h x _).symm.trans
    (congrArg ((JN).fiberEquiv (φ x)) ((normalCompEquiv hn hn' hdim hJ hJg h x).apply_symm_apply v))

/-- Read in the real normal spaces, the inverse isomorphism `N_f (φ x) ≃ N_g x` is the inverse of
the normal map induced by the identity of `X`. -/
@[simp]
theorem fiberEquiv_normalCompEquiv_symm (x : M')
    (v : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (JN).Fiber (φ x)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    (JNg).fiberEquiv x ((normalCompEquiv hn hn' hdim hJ hJg h x).symm v) =
      (g.normalSpaceEquiv f (u := φ) (v := _root_.id) hn' hn
        (by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id)
        (φ.isInvertible_mfderiv (x := x) (by simp)).surjective (.of_eq h.symm)).symm
          ((JN).fiberEquiv (φ x) v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
  exact (normalSpaceCompEquiv_apply hn hn' h x _).trans
    (normalMap_fiberEquiv_normalCompEquiv_symm hn hn' hdim hJ hJg h x v)

variable (G) in
/-- The isomorphism of the normal bundle of `g = f ∘ φ` with the pullback of that of `f` is `C^m`
when `f` is `C^n` and `g` is `C^n'` with `m + 1 ≤ n`, `m + 1 ≤ n'` and `m ≤ ∞`. -/
theorem contMDiff_normalCompEquiv {m : ℕ∞ω} [ENat.LEInfty m] (hm : m + 1 ≤ n) (hm' : m + 1 ≤ n') :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
    ContMDiff I₀ (I₀.prod 𝓘(ℝ, G →L[ℝ] G)) m (fun x ↦
      TotalSpace.mk' (G →L[ℝ] G)
        (E := fun x ↦ (JNg).Fiber x →L[ℝ] ((φ : M' → M) *ᵖ (JN).Fiber) x) x
        ((normalCompEquiv hn hn' hdim hJ hJg h x).restrictScalars' ℝ :
          (JNg).Fiber x →L[ℝ] ((φ : M' → M) *ᵖ (JN).Fiber) x)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
  -- On the real normal bundles the isomorphism is the `C^m` map induced by the identity of `X`.
  have hN := contMDiff_normalBundleMap (P := P) (P' := P) (r := m) g f hn' hn hm' hm hdim hdim
    (u := φ) contMDiff_id h.symm
  exact (JNg).contMDiff_hom_fiberEquivOfIntertwines G
    (g.contMDiff_normalComplexStructure hn' J hm' hdim hJg) G
    (f.contMDiff_normalComplexStructure hn J hm hdim hJ)
    (normalSpaceCompEquiv_normalComplexStructure hn hn' hdim hJ hJg h)
    (hN.congr fun p ↦ by rw [normalBundleMap_apply, normalSpaceCompEquiv_apply])

/-- **The normal operator of a reparametrized curve is the pullback.** Let `f` be a `C²` embedding,
pseudoholomorphic near `φ y`, and let `g = f ∘ φ` be a `C²` embedding, with `φ` pseudoholomorphic
near `y`. Under the isomorphisms `Φ z : N_g z ≃ N_f (φ z)`, the normal Cauchy–Riemann operators
`D_g` and `D_f` satisfy `Φ (D_g (Φ⁻¹ ∘ s ∘ φ)) = (D_f s) ∘ dφ` at `y`, for a section `s` of `N_f`
differentiable at `φ y` such that `Φ⁻¹ ∘ s ∘ φ` is differentiable at `y`. -/
theorem normalCompEquiv_normalCauchyRiemannOperator
    [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
    [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
    [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
    {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₀ M'}
    (h2 : 2 ≤ n) (h2' : 2 ≤ n') {y : M'}
    (hf : ∀ᶠ z in 𝓝 (φ y), IsPseudoholomorphicAt j J f z)
    (hφ : ∀ᶠ z in 𝓝 y, IsPseudoholomorphicAt j' j φ z)
    {s : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hs : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun x ↦ TotalSpace.mk' G x (s x)) (φ y))
    (hs' : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, G)) (fun z ↦ TotalSpace.mk' G z
        ((normalCompEquiv hn hn' hdim hJ hJg h z).symm (s (φ z)))) y)
    (v : TangentSpace I₀ y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    normalCompEquiv hn hn' hdim hJ hJg h y (g.normalCauchyRiemannOperator P hn' j' J hdim hJg
        (fun z ↦ (normalCompEquiv hn hn' hdim hJ hJg h z).symm (s (φ z))) y v) =
      f.normalCauchyRiemannOperator P hn j J hdim hJ s (φ y) (mfderiv I₀ I φ y v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  refine ((JN).fiberEquiv (φ y)).injective
    ((fiberEquiv_normalCompEquiv hn hn' hdim hJ hJg h y _).trans ?_)
  exact normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right hn hn' h h2 h2' hdim hf hφ
    hJ hJg hs hs'
    (.of_forall fun z ↦ normalMap_fiberEquiv_normalCompEquiv_symm hn hn' hdim hJ hJg h z (s (φ z)))
    v

end TauCeti.SmoothEmbedding
