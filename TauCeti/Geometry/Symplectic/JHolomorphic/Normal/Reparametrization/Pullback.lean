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

Let `f : S → X` and `g : S' → X` be smooth embeddings of Riemann surfaces with `g = f ∘ φ` for a
diffeomorphism `φ : S' → S`, with normal complex structures induced by an almost complex structure
`J` on `X`. The normal space of `g` at `x` and that of `f` at `φ x` are quotients of the same
tangent space `T_{g x} X = T_{f (φ x)} X` by the same subspace, the tangent plane of the curve. So
the identity of `X` induces complex linear isomorphisms `N_g x ≃ N_f (φ x)`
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
* `TauCeti.SmoothEmbedding.contMDiff_normalCompEquiv`: it is smooth.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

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
private def normalSpaceCompEquiv (x : S') :
    g.isImmersion.NormalSpace x hn ≃L[ℝ] f.isImmersion.NormalSpace (φ x) hn :=
  g.normalSpaceEquiv f (u := φ) (v := _root_.id) hn hn
    (by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id)
    (φ.isInvertible_mfderiv (x := x) (by simp)).surjective (.of_eq h.symm)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℂ) ∞ S']
  [IsManifold I' ∞ X] in
private theorem normalSpaceCompEquiv_apply (x : S') (w : g.isImmersion.NormalSpace x hn) :
    normalSpaceCompEquiv hn h x w =
      g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm) w :=
  DFunLike.congr_fun (normalSpaceEquiv_toContinuousLinearMap g f hn hn _ _ _) w

/-- The isomorphisms `N_g x ≃ N_f (φ x)` of the normal spaces of `g = f ∘ φ` and of `f` intertwine
the normal complex structures. -/
private theorem normalSpaceCompEquiv_normalComplexStructure (x : S')
    (w : g.isImmersion.NormalSpace x hn) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    normalSpaceCompEquiv hn h x (JNg x w) = JN (φ x) (normalSpaceCompEquiv hn h x w) := by
  rw [normalSpaceCompEquiv_apply, normalSpaceCompEquiv_apply, normalComplexStructure_apply,
    normalComplexStructure_apply]
  exact normalMap_normalComplexStructureAt (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
    (isPseudoholomorphicAt_id J _) (hJg x) (hJ (φ x)) w

/-- **The complex normal bundle of a reparametrized curve is the pullback**: the complex linear
isomorphisms `N_g x ≃ N_f (φ x)` for `g = f ∘ φ`. -/
def normalCompEquiv (x : S') :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    (JNg).Fiber x ≃L[ℂ] ((φ : S' → S) *ᵖ (JN).Fiber) x :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := g.normalSpaceFiberBundle hn hdim
  letI := g.normalSpaceVectorBundle hn hdim
  (JNg).fiberEquivOfIntertwines (JN) (f := φ) (normalSpaceCompEquiv hn h)
    (normalSpaceCompEquiv_normalComplexStructure hn hdim hJ hJg h) x

/-- Read in the real normal spaces, the isomorphism `N_g x ≃ N_f (φ x)` is the normal map induced
by the identity of `X`. -/
@[simp]
theorem fiberEquiv_normalCompEquiv (x : S')
    (w : letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      (JNg).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    (JN).fiberEquiv (φ x) (normalCompEquiv hn hdim hJ hJg h x w) =
      g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm) ((JNg).fiberEquiv x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfIntertwines (JNg) (JN)
    (f := φ) _ _ x w).trans (normalSpaceCompEquiv_apply hn h x _)

/-- The normal map `N_g x → N_f (φ x)` induced by the identity of `X` undoes the inverse of the
isomorphism `N_g x ≃ N_f (φ x)`. -/
theorem normalMap_fiberEquiv_normalCompEquiv_symm (x : S')
    (v : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (JN).Fiber (φ x)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
        ((JNg).fiberEquiv x ((normalCompEquiv hn hdim hJ hJg h x).symm v)) =
      (JN).fiberEquiv (φ x) v := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  exact (fiberEquiv_normalCompEquiv hn hdim hJ hJg h x _).symm.trans
    (congrArg ((JN).fiberEquiv (φ x)) ((normalCompEquiv hn hdim hJ hJg h x).apply_symm_apply v))

/-- Read in the real normal spaces, the inverse isomorphism `N_f (φ x) ≃ N_g x` is the inverse of
the normal map induced by the identity of `X`. -/
@[simp]
theorem fiberEquiv_normalCompEquiv_symm (x : S')
    (v : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (JN).Fiber (φ x)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    (JNg).fiberEquiv x ((normalCompEquiv hn hdim hJ hJg h x).symm v) =
      (g.normalSpaceEquiv f (u := φ) (v := _root_.id) hn hn
        (by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id)
        (φ.isInvertible_mfderiv (x := x) (by simp)).surjective (.of_eq h.symm)).symm
          ((JN).fiberEquiv (φ x) v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
  exact (normalSpaceCompEquiv_apply hn h x _).trans
    (normalMap_fiberEquiv_normalCompEquiv_symm hn hdim hJ hJg h x v)

variable (G) in
/-- The isomorphism of the normal bundle of `g = f ∘ φ` with the pullback of that of `f` is
smooth. -/
theorem contMDiff_normalCompEquiv :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] G)) ∞ (fun x ↦
      TotalSpace.mk' (G →L[ℝ] G)
        (E := fun x ↦ (JNg).Fiber x →L[ℝ] ((φ : S' → S) *ᵖ (JN).Fiber) x) x
        ((normalCompEquiv hn hdim hJ hJg h x).restrictScalars' ℝ :
          (JNg).Fiber x →L[ℝ] ((φ : S' → S) *ᵖ (JN).Fiber) x)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (JNg).Fiber
  -- On the real normal bundles the isomorphism is the smooth map induced by the identity of `X`.
  have hN := contMDiff_normalBundleMap (P := P) (P' := P) (r := ∞) g f hn hn (by simp) (by simp)
    hdim hdim (u := φ) contMDiff_id h.symm
  exact (JNg).contMDiff_hom_fiberEquivOfIntertwines G
    (g.contMDiff_normalComplexStructure hn J (m := ∞) (by simp) hdim hJg) G
    (f.contMDiff_normalComplexStructure hn J (m := ∞) (by simp) hdim hJ)
    (normalSpaceCompEquiv_normalComplexStructure hn hdim hJ hJg h)
    (hN.congr fun p ↦ by rw [normalBundleMap_apply, normalSpaceCompEquiv_apply])

end TauCeti.SmoothEmbedding
