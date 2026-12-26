/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
public import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Orientation
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.TubularNeighborhood.Frame
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass

/-!
# Framed charts of the tube of a pseudoholomorphic curve preserve orientations

Let `f : S → X` be a pseudoholomorphic embedding of a Riemann surface into an almost complex
four-manifold `(X, J)`, with normal bundle `N_f` and its complex structure
(`TauCeti.SmoothEmbedding.normalComplexStructure`), and let `Φ = TauCeti.SmoothEmbedding.tube` be
its tube. A map `φ : ℂ → S` pseudoholomorphic at `0` with injective derivative there, and a frame
`Ψ w : ℂ ≃ N_f(φ w)` that reads a fixed real-linear equivalence `σ : ℂ ≃ ℂ` in the trivialization
of `N_f` at `φ 0` and carries the complex orientation of `ℂ` to that of `N_f(φ 0)`, give a framed
chart `τ (w, v) = Φ (Ψ w v)`. It preserves orientations at the origin, for the product of the
complex orientations of `ℂ` and the complex orientation of `X`
(`TauCeti.SmoothEmbedding.isOrientationPreservingAt_tube_frame`).

At the origin, `τ` is complex linear along `ℂ × {0}`, where it is `f ∘ φ`, and its derivative
along `{0} × ℂ` is complex linear modulo the tangent plane of the curve, for the complex structure
of `N_f(φ 0)` read on `ℂ` through `Ψ 0`, which orients `ℂ` as usual. This is what
`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_model_orientation` asks for.

In local homology, a framed chart sending only the origin to `f (φ 0)` therefore carries the cross
product of the complex local orientations of the two factors `ℂ` to the complex local orientation
of `X` (`TauCeti.SmoothEmbedding.localHomologyMap_tube_frame_localHomologyCross`): the Koszul sign
of the product orientation is `(-1) ^ (2 * 2) = 1`.
-/

public section

noncomputable section

open Bundle Set Module AlgebraicTopology
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.SmoothEmbedding

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace E X] [IsManifold I ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **A framed chart of the tube of a pseudoholomorphic curve preserves orientations.** Let
`τ (w, v) = Φ (Ψ w v)` be a framed chart of the tube `Φ` of a pseudoholomorphic embedding `f` of a
Riemann surface into an almost complex four-manifold, along a map `φ : ℂ → S` pseudoholomorphic at
`0` with injective derivative there, and a frame `Ψ` of the normal bundle that reads a fixed
real-linear equivalence `σ : ℂ ≃ ℂ` in the trivialization of `N_f` at `φ 0` and carries the complex
orientation of `ℂ` to that of `N_(φ 0)`. Then `τ` preserves orientations at the origin, for the
product of the complex orientations of `ℂ` and the complex orientation of the four-manifold. -/
theorem isOrientationPreservingAt_tube_frame (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) [IsManifold 𝓘(ℂ) ∞ S]
    (hE : finrank ℝ E = 4) {J : SmoothAlmostComplexStructure I X}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (φ : C(ℂ, S))
    (hφJ : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0)
    (hφinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0)) (σ : ℂ ≃L[ℝ] ℂ) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (Ψ : ∀ w, ℂ ≃L[ℝ] f.isImmersion.NormalSpace (φ w) hn)
      (hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2)),
      (∀ q : ℂ × ℂ, (trivializationAt ℂ (fun x ↦ f.isImmersion.NormalSpace x hn)
        (φ 0) (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2) →
      Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv =
        (f.normalComplexStructure hn J hdim fun x ↦
          SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
            (hf.isPseudoholomorphicAt x)).orientation Complex.finrank_real_complex (φ 0) →
      Manifold.Orientation.IsOrientationPreservingAt
        (((ofComplexManifold ℂ ℂ).orientation Complex.finrank_real_complex).prod
          (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation (by simp)))
        (J.orientation hE) ((f.tube hdim).comp ⟨_, hΨ⟩) (0, 0) := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro Ψ hΨ hfib ho
  have hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn) := fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
      (hf.isPseudoholomorphicAt x)
  set N : S → Type := fun x ↦ f.isImmersion.NormalSpace x hn
  set JN := f.normalComplexStructure hn J hdim hJ
  obtain ⟨r, _, hd₁, hd₂, hsum⟩ :=
    f.exists_mfderiv_tube_frame hdim φ hφJ.mdifferentiableAt σ Ψ hΨ hfib
  set τ := (f.tube hdim).comp ⟨_, hΨ⟩
  have hτ0 : τ (0, 0) = f (φ 0) :=
    (congrArg (f.tube hdim) (congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0)))).trans
      (f.tube_zeroSection hdim (φ 0))
  have hJτ : ∀ v : E, J (τ (0, 0)) v = J (f (φ 0)) v := fun v ↦ by rw [hτ0]
  -- The complex structure of `N_C` at `φ 0`, read on `ℂ` through `Ψ 0`, gives the orientation
  -- `Complex.orientation`.
  let JNa := JN.almostComplexStructureAt (φ 0)
  let K : AlmostComplexStructure ℂ := JNa.transport (Ψ 0).symm.toLinearEquiv
  have hkN : finrank ℝ (N (φ 0)) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ N (φ 0)).trans Complex.finrank_real_complex
  have hKo : K.orientation Complex.finrank_real_complex = Complex.orientation := by
    have he : IsComplexLinearMap JNa K (Ψ 0).symm.toLinearEquiv.toLinearMap :=
      JNa.isComplexLinearMap_transport (Ψ 0).symm.toLinearEquiv
    rw [← AlmostComplexStructure.map_orientation he hkN,
      ← JN.orientation_apply Complex.finrank_real_complex (φ 0), ← ho,
      ContinuousLinearEquiv.toLinearEquiv_symm, Orientation.map_symm_map]
  -- At the origin, `τ` is complex linear along `ℂ × {0}`.
  have hD : ∀ w, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 (ofComplexManifold ℂ ℂ 0 w) =
      J (τ (0, 0)) (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w) := fun w ↦
    (hd₁ _).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) I f (φ 0)) (hφJ.mfderiv_apply_commute w)).trans
      (((hf.isPseudoholomorphicAt (φ 0)).mfderiv_apply_commute _).trans
        ((hJτ _).symm.trans (congrArg (J (τ (0, 0))) (hd₁ w).symm))))
  -- Along the fibre, `τ` is complex linear for `K` modulo the tangent plane of the curve.
  have hl : ∀ ν : ℂ, ∃ w, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w =
      J (τ (0, 0)) (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν) -
        mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 (K ν) := fun ν ↦ by
    -- The two fibre derivatives, read in the tangent space at `f (φ 0) = τ (0, 0)`.
    let n : TangentSpace I (f (φ 0)) := mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν
    let m : TangentSpace I (f (φ 0)) := mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 (K ν)
    have hK : Ψ 0 (K ν) = JN (φ 0) (Ψ 0 ν) := by simp [K, JNa]
    have hn₂ : f.isImmersion.normalClass (φ 0) hn n = r • Ψ 0 ν := hd₂ ν
    have hm₂ : f.isImmersion.normalClass (φ 0) hn m = r • Ψ 0 (K ν) := hd₂ (K ν)
    have hzero : f.isImmersion.normalClass (φ 0) hn (J (f (φ 0)) n - m) = 0 := by
      rw [map_sub, ← SmoothEmbedding.normalComplexStructureAt_normalClass (hJ (φ 0)), hn₂, hm₂,
        hK, map_smul, ← SmoothEmbedding.normalComplexStructure_apply (hdim := hdim), sub_self]
    obtain ⟨u, hu⟩ := (f.isImmersion.mem_tangentRange_iff _ _ _).1
      ((f.isImmersion.normalClass_eq_zero_iff _ _ _).1 hzero)
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0).toLinearMap)).1 hφinj u
    exact ⟨w, (hd₁ w).trans (hu.trans
      (congrArg (fun x : TangentSpace I (f (φ 0)) ↦ x - m) (hJτ n).symm))⟩
  have hinj := f.injective_mfderiv_tube_frame hdim φ hφinj σ Ψ hΨ hfib
  have hpres := (ofComplexManifold ℂ ℂ).isOrientationPreservingAt_prod_model_orientation
    Complex.finrank_real_complex K Complex.finrank_real_complex
    (show finrank ℝ E = 2 + 2 by rw [hE]) hD hl hinj
  rwa [hKo] at hpres

/-- **A framed chart of the tube of a pseudoholomorphic curve, on local orientations.** For the
framed chart `τ (w, v) = Φ (Ψ w v)` of `isOrientationPreservingAt_tube_frame`, if `τ` sends only the
origin to `y = f (φ 0)`, then it carries the local cross product of the complex local orientations
of the two factors `ℂ` at `0` to the complex local orientation of the four-manifold at `y`. -/
theorem localHomologyMap_tube_frame_localHomologyCross (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) [IsManifold 𝓘(ℂ) ∞ S]
    (hE : finrank ℝ E = 4) {J : SmoothAlmostComplexStructure I X}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (φ : C(ℂ, S))
    (hφJ : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0)
    (hφinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0)) (σ : ℂ ≃L[ℝ] ℂ) {y : X}
    (hy : f (φ 0) = y) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (Ψ : ∀ w, ℂ ≃L[ℝ] f.isImmersion.NormalSpace (φ w) hn)
      (hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2)),
      (∀ q : ℂ × ℂ, (trivializationAt ℂ (fun x ↦ f.isImmersion.NormalSpace x hn)
        (φ 0) (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2) →
      Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv =
        (f.normalComplexStructure hn J hdim fun x ↦
          SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
            (hf.isPseudoholomorphicAt x)).orientation Complex.finrank_real_complex (φ 0) →
      ∀ hτ, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ((f.tube hdim).comp ⟨_, hΨ⟩)
          (S := {0}) (T := {y}) hτ (1 + 1 + 2)
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
            (singleton_prod_singleton.ge : ({0} : Set (ℂ × ℂ)) ⊆ {0} ×ˢ {0}) (1 + 1 + 2)
            (localHomologyCross {0} {0} (1 + 1) 2
              ((Complex.orientation.localOrientation Complex.finrank_real_complex).val ⊗ₜ
                (Complex.orientation.localOrientation Complex.finrank_real_complex).val))) =
        ((J.orientation hE).toHomologicalOrientation hE y).val := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro Ψ hΨ hfib ho hτ
  have hτ0 : (f.tube hdim).comp ⟨_, hΨ⟩ ((0 : ℂ), (0 : ℂ)) = y :=
    ((congrArg (f.tube hdim) (congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0)))).trans
      (f.tube_zeroSection hdim (φ 0))).trans hy
  open Manifold.Orientation in
  have key := localHomologyMap_prod_toHomologicalOrientation_of_isOrientationPreservingAt
    (m := 1) (k := 1) (x₁ := 0) (x₂ := 0) Complex.finrank_real_complex
    Complex.finrank_real_complex (show finrank ℝ E = 1 + 1 + 1 + 1 by rw [hE]) _ _
    (J.orientation hE) ((f.tube hdim).comp ⟨_, hΨ⟩) hτ0 hτ
    (f.isOrientationPreservingAt_tube_frame hdim hE hf φ hφJ hφinj σ Ψ hΨ hfib ho)
  rw [HomologicalOrientation.coe_prod_apply,
    toHomologicalOrientation_orientation_ofComplexManifold,
    complexHomologicalOrientation_complex_zero,
    Manifold.Orientation.toHomologicalOrientation_model_zero,
    show (-1 : ℤ) ^ ((1 + 1) * (1 + 1)) = 1 by norm_num, one_smul] at key
  exact key

end TauCeti.SmoothEmbedding
