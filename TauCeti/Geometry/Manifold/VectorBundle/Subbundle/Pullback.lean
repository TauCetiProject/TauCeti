/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Pulling back subbundles with local frames

Let `V` be a family of subspaces of the fibres of a fibre bundle `E` over `B` with `C^n` local
frames (`TauCeti.HasLocalContMDiffSubbundleFrames`), and let `f : B' → B` be a `C^n` map. The
subspaces `V (f x)` of the fibres `(f^* E) x = E (f x)` of the pullback bundle again have `C^n`
local frames: near `x`, the values `X i (f x)` of a local frame `X` of `V` near `f x`
(`TauCeti.HasLocalContMDiffSubbundleFrames.pullback`).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] {ι : Type*} {V : Π x, Submodule 𝕜' (E x)}
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- **Pullbacks of subbundles.** If `V` has `C^n` local frames in `E` and `f : B' → B` is `C^n`,
then the subspaces `V (f x)` of the fibres of the pullback bundle `f^* E` have `C^n` local frames,
indexed by the same type: near `x`, the values at `f` of a local frame of `V` near `f x`. -/
theorem pullback (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) {f : K}
    (hf : ContMDiff IB' IB n f) :
    HasLocalContMDiffSubbundleFrames (E := (f : B' → B) *ᵖ E) IB' n F ι fun x ↦ V (f x) := by
  refine hasLocalContMDiffSubbundleFrames_iff.2 fun x₀ ↦ ?_
  obtain ⟨U, hU, hx₀, X, hX, hXn⟩ := hasLocalContMDiffSubbundleFrames_iff.1 hV (f x₀)
  -- The pulled-back frame `x ↦ X i (f x)`, on the preimage of `U`.
  have hXf (i : ι) : ContMDiffOn IB' (IB'.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (E := (f : B' → B) *ᵖ E) x (X i (f x))) (f ⁻¹' U) :=
    fun x hx ↦ ((Pullback.contMDiffAt_iff f hf.contMDiffAt).2 ⟨contMDiffAt_id,
      ((hXn i).contMDiffAt (hU.mem_nhds hx)).comp x hf.contMDiffAt⟩).contMDiffWithinAt
  exact ⟨f ⁻¹' U, hU.preimage (map_continuous f), hx₀, fun i x ↦ X i (f x),
    ⟨fun i ↦ (hXf i).continuousOn, fun hx ↦ hX.linearIndependent hx, fun hx ↦ hX.span_eq hx⟩,
    hXf⟩

end TauCeti.HasLocalContMDiffSubbundleFrames
