/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Topology.FiberBundle.Pullback.Atlas
public import TauCeti.Topology.FiberBundle.Pullback.Section
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# Pulling back local frames

A local frame of a vector bundle over `U` pulls back to a local frame over the preimage of `U`.
The sections are evaluated at the image point, with values in the native pullback bundle. This
uses the same fibre coordinates in the original and pulled-back trivializations, so the
regularity assertion only needs smoothness of the base map on that preimage.

For the local frame of a trivialization `e` and a basis of the model fibre, the frame of the
pulled-back trivialization is the pulled-back frame (`Bundle.Trivialization.localFrame_pullback`,
and as sections `Bundle.Trivialization.localFrame_pullback_eq_sectionPullback`), with the same
coefficients (`Bundle.Trivialization.localFrameCoeff_pullback`).

For a local diffeomorphism the vector fields of a local frame of the tangent bundle also pull back
to vector fields on the source, and these form a local frame
(`IsLocalFrameOn.mpullback_vectorField`).
-/

public section

open Bundle Set Submodule
open scoped Manifold ContDiff Topology

variable {𝕜 E E' H H' M M' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  {n : ℕ∞ω} {ι : Type*} {s : ι → ∀ x, V x} {U : Set M}
  {K : Type*} [FunLike K M' M] [ContinuousMapClass K M' M]

/-- Evaluating a `C^n` local frame at the image points of a continuous map gives a `C^n` local
frame of the pullback bundle over the preimage of its domain, if the map is `C^n` there. -/
theorem IsLocalFrameOn.pullback (hs : IsLocalFrameOn I F n s U) (f : K)
    (hf : ContMDiffOn I' I n f (f ⁻¹' U)) :
    IsLocalFrameOn I' F n (V := (f : M' → M) *ᵖ V) (fun i x ↦ s i (f x)) (f ⁻¹' U) where
  linearIndependent hx := hs.linearIndependent hx
  generating hx := hs.generating hx
  contMDiffOn i := by
    intro x hx
    have hσ := (hs.contMDiffOn i).comp hf (mapsTo_preimage f U) x hx
    -- The pullback chart at `x` uses the same fibre coordinate as the original chart at `f x`.
    refine Bundle.contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id, ?_⟩
    simpa only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_apply, Pullback.lift_mk, Function.comp_apply]
      using (Bundle.contMDiffWithinAt_totalSpace_iff.mp hσ).2

/-- **Pulling back a frame of vector fields.** The pullbacks of a `C^n` local frame of the tangent
bundle along a `C^m` local diffeomorphism, with `n + 1 ≤ m`, are a `C^n` local frame over the
preimage of its domain. -/
theorem IsLocalFrameOn.mpullback_vectorField [IsManifold I 1 M] [IsManifold I' 1 M'] {m : ℕ∞ω}
    {W : ι → Π x : M, TangentSpace I x} (hW : IsLocalFrameOn I E n W U) (hU : IsOpen U) {p : M' → M}
    (hp : ∀ z ∈ p ⁻¹' U, IsLocalDiffeomorphAt I' I m p z) (hmn : n + 1 ≤ m) :
    IsLocalFrameOn I' E' n (fun i ↦ VectorField.mpullback I' I p (W i)) (p ⁻¹' U) := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hmn
  -- At `z` the pullbacks are the images of the frame under the inverse of the derivative.
  have hWz {z : M'} (hz : z ∈ p ⁻¹' U) (i : ι) : VectorField.mpullback I' I p (W i) z =
      ((hp z hz).mfderivToContinuousLinearEquiv hm).symm (W i (p z)) := by
    rw [ContinuousLinearEquiv.eq_symm_apply]
    exact (hp z hz).mfderiv_mpullback_apply hm (W i)
  refine ⟨fun {z} hz ↦ ?_, fun {z} hz ↦ ?_, fun i z hz ↦ ?_⟩
  · simp only [hWz hz]
    exact (hW.linearIndependent hz).map'
      ((hp z hz).mfderivToContinuousLinearEquiv hm).symm.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
  · let L := ((hp z hz).mfderivToContinuousLinearEquiv hm).symm.toLinearEquiv
    have hL : span 𝕜 (range (L ∘ fun i ↦ W i (p z))) = ⊤ := by
      rw [range_comp, ← LinearEquiv.coe_toLinearMap, span_image, top_le_iff.1 (hW.generating hz),
        Submodule.map_top, LinearEquiv.range]
    simp only [hWz hz]
    exact hL.ge
  · have hz' : p ⁻¹' U ∈ 𝓝 z := (hp z hz).contMDiffAt.continuousAt (hU.mem_nhds hz)
    exact (((hp z hz).contMDiffAt_iff_of_related hmn <| Filter.eventually_of_mem hz' fun w hw ↦
      (hp w hw).mfderiv_mpullback_apply hm (W i)).1
        ((hW.contMDiffOn i _ hz).contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt

namespace Bundle.Trivialization

variable [VectorBundle 𝕜 F V] (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
  [MemTrivializationAtlas e] (b : Module.Basis ι 𝕜 F) (f : K)

/-- The local frame of the pulled-back trivialization is the pullback of the local frame. -/
@[simp]
theorem localFrame_pullback (i : ι) (x : M') :
    (e.pullback f).localFrame (V := (f : M' → M) *ᵖ V) b i x = e.localFrame b i (f x) := by
  by_cases hx : f x ∈ e.baseSet
  · have hx' : x ∈ (e.pullback f).baseSet := by rwa [pullback_baseSet, mem_preimage]
    refine ((e.pullback f).localFrame_apply_of_mem_baseSet b hx').trans
      (Eq.trans ?_ (e.localFrame_apply_of_mem_baseSet b hx).symm)
    rw [basisAt, basisAt, Module.Basis.map_apply, Module.Basis.map_apply, linearEquivAt_pullback]
    -- Both sides are `(e.linearEquivAt 𝕜 (f x) hx).symm (b i)`, once the pullback fibre at `x`
    -- is read as the fibre `V (f x)` it is by definition.
    rfl
  · have hx' : x ∉ (e.pullback f).baseSet := by rwa [pullback_baseSet, mem_preimage]
    exact ((e.pullback f).localFrame_apply_of_notMem b hx').trans
      (e.localFrame_apply_of_notMem b hx).symm

/-- The local frame of the pulled-back trivialization is the pullback of the local frame, as
sections of the pullback bundle. -/
theorem localFrame_pullback_eq_sectionPullback (i : ι) :
    (e.pullback f).localFrame (V := (f : M' → M) *ᵖ V) b i =
      TauCeti.sectionPullback (f : M' → M) (e.localFrame b i) :=
  funext fun x ↦ (e.localFrame_pullback b f i x).trans (TauCeti.sectionPullback_apply _ _ x).symm

/-- The frame coefficients of a pulled-back vector are those of the vector over the image point. -/
theorem localFrameCoeff_pullback [ContMDiffVectorBundle 1 F V I]
    [ContMDiffVectorBundle 1 F ((f : M' → M) *ᵖ V) I'] (i : ι) (x : M') (v : V (f x)) :
    (e.pullback f).localFrameCoeff (V := (f : M' → M) *ᵖ V) I' b i x v =
      e.localFrameCoeff I b i (f x) v := by
  classical
  by_cases hx : f x ∈ e.baseSet
  · have hx' : x ∈ (e.pullback f).baseSet := by rwa [pullback_baseSet, mem_preimage]
    let s : Π y, V y := Function.update 0 (f x) v
    let t : Π y, ((f : M' → M) *ᵖ V) y := Function.update 0 x v
    have hs : s (f x) = v := Function.update_self ..
    have ht : t x = v := Function.update_self ..
    have h₁ : (e.pullback f).localFrameCoeff (V := (f : M' → M) *ᵖ V) I' b i x (t x) =
      b.repr ((e.pullback f) ⟨x, t x⟩).2 i := (e.pullback f).localFrameCoeff_eq_coeff hx'
    have h₂ : e.localFrameCoeff I b i (f x) (s (f x)) = b.repr (e ⟨f x, s (f x)⟩).2 i :=
      e.localFrameCoeff_eq_coeff hx
    simp only [pullback_apply] at h₁
    rw [Pullback.lift_mk (F := F) (E := V) (f : M' → M) x (t x), ht] at h₁
    rw [hs] at h₂
    exact h₁.trans h₂.symm
  · have hx' : x ∉ (e.pullback f).baseSet := by rwa [pullback_baseSet, mem_preimage]
    rw [(e.pullback f).localFrameCoeff_apply_of_notMem_baseSet b hx',
      e.localFrameCoeff_apply_of_notMem_baseSet b hx]
    -- Both sides are the zero functional on the fibre `V (f x)`, which is the pullback fibre at
    -- `x` by definition.
    rfl

end Bundle.Trivialization
