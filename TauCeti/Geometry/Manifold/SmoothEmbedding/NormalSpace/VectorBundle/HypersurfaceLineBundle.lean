/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.DefiningFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.HypersurfaceLineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The line bundle of a hypersurface restricts to its normal bundle

Let `L : TauCeti.LocalEquations I S` be local equations of a hypersurface `S` of `M`, and
`𝒪(S) = L.core` the line bundle of the hypersurface, with its canonical section
`L.canonicalSection` (`TauCeti.Geometry.Manifold.VectorBundle.HypersurfaceLineBundle`).

When `S` is the image of an embedding `i : Z → M`, the local equations restrict to local defining
functions of `i` (`TauCeti.LocalEquations.definingFunctions`), and the transitions of the
transition-cocycle model of the normal bundle of `i` are the restrictions to `Z` of the transitions
of `𝒪(S)` (`TauCeti.LocalEquations.coordChange_definingFunctions`). Hence the normal bundle of `Z`
is the restriction of `𝒪(S)` to `Z`: the intrinsic normal bundle `i* TM / TZ` is `C^m`
diffeomorphic over the identity of `Z` to the pullback of `𝒪(S)` along `i`
(`TauCeti.LocalEquations.normalBundleDiffeomorph`), a normal vector at `z` going to its image under
the differential of a local equation, that is, under the differential of the canonical section
along `S` (`TauCeti.LocalEquations.localTriv_normalBundleDiffeomorph_normalClass`). For a closed
complex hypersurface of a complex manifold, with `m = n = ∞`, this is a biholomorphism.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, version of 21 June 2012,
  Chapter VII, proof of Proposition (12.4) (the restriction of the line bundle of a smooth
  hypersurface to it is the normal bundle).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the adjunction formula).
-/

public noncomputable section

open Set Filter Function Topology Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

namespace LocalEquations

section Embedding

variable {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners 𝕜 EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] {n : ℕ∞ω}
  {i : SmoothEmbedding IZ I n Z M} (L : LocalEquations I (range i))

/-- **Local equations restrict to defining functions.** Local equations of the image of an
embedding `i` give local defining functions of `i`: at `x : Z`, the local equation chosen at
`i x`, on the preimage of its base set. -/
def definingFunctions : i.DefiningFunctions 𝕜 where
  baseSet x := i ⁻¹' L.baseSet (i x)
  isOpen_baseSet x := (L.isOpen_baseSet (i x)).preimage (map_continuous i)
  mem_baseSet x := L.mem_baseSet (i x)
  toFun x := L (i x)
  contMDiffAt _ _ hy := (L.contMDiffAt hy).of_le le_top
  eventually_eq x y hy := by
    filter_upwards [((L.isOpen_baseSet (i x)).preimage (map_continuous i)).mem_nhds hy] with z hz
    rw [(L.eq_zero_iff _ hz).2 (mem_range_self z), (L.eq_zero_iff _ hy).2 (mem_range_self y)]
  isRegularPoint x _ hy := L.isRegularPoint (i x) hy (mem_range_self _)

@[simp]
theorem definingFunctions_baseSet (x : Z) :
    L.definingFunctions.baseSet x = i ⁻¹' L.baseSet (i x) := (rfl)

@[simp]
theorem definingFunctions_apply (x : Z) : L.definingFunctions x = L (i x) := (rfl)

variable [CompleteSpace E] [I.Boundaryless] [IsManifold I ω M] [FiniteDimensional 𝕜 E]
  (hn : n ≠ 0) (hdim : finrank 𝕜 EZ + finrank 𝕜 𝕜 = finrank 𝕜 E)

/-- **The normal cocycle is the restriction of the cocycle of `𝒪(S)`.** The transitions of the
transition-cocycle model of the normal bundle of `i`, built from the restricted local equations,
are the transitions of the line bundle of the hypersurface `range i` at the image points. -/
theorem coordChange_definingFunctions {x₀ x₁ y : Z} (h₀ : i y ∈ L.baseSet (i x₀))
    (h₁ : i y ∈ L.baseSet (i x₁)) :
    L.definingFunctions.coordChange hn hdim x₀ x₁ y = L.core.coordChange (i x₀) (i x₁) (i y) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := isRegularPoint_iff.1 (L.isRegularPoint (i x₀) h₀ (mem_range_self y)) w
  have hd := congrArg (· v) (L.mvfderiv_eq_ratio_smul h₀ h₁ (mem_range_self y))
  have hc := L.definingFunctions.coordChange_mfderiv hn hdim h₀ h₁ v
  -- the defining function chosen at `x` is the local equation chosen at `i x`
  simp only [smul_apply, smul_eq_mul] at hd
  simp only [definingFunctions_apply, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, hd] at hc
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, hc, core_coordChange_apply]

/-- In the chart of the line bundle of `range i` at `i x₀`, the image under the differential of
the local equation at `i x` of a normal vector at `x` is read as its image under the differential
of the local equation at `i x₀`. -/
theorem localTriv_normalEquiv {x₀ x : Z} (hx : x ∈ L.definingFunctions.baseSet x₀)
    (ν : i.isImmersion.NormalSpace x hn) :
    (L.core.localTriv (i x₀) ⟨i x, L.definingFunctions.normalEquiv hn hdim x
      (L.definingFunctions.mem_baseSet x) ν⟩).2 =
      L.definingFunctions.normalEquiv hn hdim x₀ hx ν := by
  rw [VectorBundleCore.localTriv_apply, core_indexAt,
    ← L.coordChange_definingFunctions hn hdim (L.mem_baseSet (i x)) hx]
  exact L.definingFunctions.coordChange_normalEquiv hn hdim _ hx ν

variable [FiniteDimensional 𝕜 EZ] [IsManifold IZ 1 Z] {m : ℕ∞ω} [IsManifold IZ (m + 1) Z]
  (hm : m + 1 ≤ n)

/-- **The normal bundle of a hypersurface is the restriction of its line bundle.** For an
embedding `i` whose image `S` has local equations `L`, and `m + 1 ≤ n`, the intrinsic normal
bundle `i* TM / TZ` is `C^m`-diffeomorphic over the identity of `Z` to the pullback along `i` of
the line bundle `𝒪(S)` of the hypersurface. A normal vector at `x` goes to its image under the
differential of the local equation chosen at `i x`. For a closed complex hypersurface of a complex
manifold, with `m = n = ∞`, this is a biholomorphism of holomorphic line bundles. -/
def normalBundleDiffeomorph :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    TotalSpace 𝕜 (fun x ↦ i.isImmersion.NormalSpace x hn) ≃ₘ^m⟮IZ.prod 𝓘(𝕜), IZ.prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 ((i : Z → M) *ᵖ L.core.Fiber) :=
  letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  letI := i.normalSpaceVectorBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  TauCeti.bundleDiffeomorph (E₂ := (i : Z → M) *ᵖ L.core.Fiber)
    (fun x ↦ L.definingFunctions.normalEquiv hn hdim x (L.definingFunctions.mem_baseSet x)) <| by
    have : IsManifold I (m + 1) M := IsManifold.of_le le_top
    have hi : ContMDiff IZ I m i := i.contMDiff.of_le (le_self_add.trans hm)
    have := L.definingFunctions.isContMDiff_core hn hdim hm
    intro p₀
    rw [Bundle.Pullback.contMDiffAt_iff i hi.contMDiffAt]
    refine ⟨contMDiffAt_proj _, ?_⟩
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hi.contMDiffAt.comp p₀ (contMDiffAt_proj _), ?_⟩
    -- in the chart at `i x₀`, the map reads as the chart at `x₀` of the cocycle model
    have hφ := (L.definingFunctions.normalBundleDiffeomorph hn hdim hm).contMDiff p₀
    refine (contMDiffAt_snd.comp p₀ (((trivializationAt 𝕜 (L.definingFunctions.core hn hdim).Fiber
      p₀.proj).contMDiffOn.contMDiffAt ?_).comp p₀ hφ)).congr_of_eventuallyEq ?_
    · refine (trivializationAt _ _ p₀.proj).open_source.mem_nhds
        ((Trivialization.mem_source _).2 ?_)
      rw [L.definingFunctions.normalBundleDiffeomorph_apply]
      exact FiberBundle.mem_baseSet_trivializationAt' p₀.proj
    · filter_upwards [((L.definingFunctions.isOpen_baseSet p₀.proj).preimage
        (FiberBundle.continuous_proj 𝕜 _)).mem_nhds (L.definingFunctions.mem_baseSet p₀.proj)]
        with p hp
      -- both bundles are cores whose chart at a point is labelled by that point
      simp only [Function.comp_apply, core_trivializationAt,
        SmoothEmbedding.DefiningFunctions.core_trivializationAt,
        SmoothEmbedding.DefiningFunctions.localTriv_core_normalBundleDiffeomorph _ _ _ _ _
          (mem_preimage.1 hp)]
      exact L.localTriv_normalEquiv hn hdim hp p.snd

/-- The diffeomorphism sends a normal vector at `x` to its image under the differential of the
local equation chosen at `i x`. -/
@[simp]
theorem normalBundleDiffeomorph_apply
    (p : TotalSpace 𝕜 (fun x ↦ i.isImmersion.NormalSpace x hn)) :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    L.normalBundleDiffeomorph hn hdim hm p =
      ⟨p.proj, L.definingFunctions.normalEquiv hn hdim p.proj
        (L.definingFunctions.mem_baseSet p.proj) p.snd⟩ :=
  letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  letI := i.normalSpaceVectorBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  TauCeti.bundleDiffeomorph_apply _ _ p

/-- The inverse diffeomorphism sends a vector over `x` of the pullback of the line bundle to the
normal vector whose image under the differential of the local equation chosen at `i x` it is. -/
@[simp]
theorem normalBundleDiffeomorph_symm_apply
    (q : TotalSpace 𝕜 ((i : Z → M) *ᵖ L.core.Fiber)) :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    (L.normalBundleDiffeomorph hn hdim hm).symm q =
      ⟨q.proj, (L.definingFunctions.normalEquiv hn hdim q.proj
        (L.definingFunctions.mem_baseSet q.proj)).symm q.snd⟩ :=
  letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  letI := i.normalSpaceVectorBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  TauCeti.bundleDiffeomorph_symm_apply _ _ q

/-- **The differential of the canonical section identifies the normal bundle.** In the chart of
the line bundle `𝒪(S)` at any point `a`, the diffeomorphism sends the normal class of an ambient
tangent vector `v` at `i x` to the differential at `i x` of the canonical section, read in that
chart, applied to `v`. -/
theorem localTriv_normalBundleDiffeomorph_normalClass {a : M} {x : Z} (hx : i x ∈ L.baseSet a)
    (v : TangentSpace I (i x)) :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    (L.core.localTriv a
      ⟨i x, (L.normalBundleDiffeomorph hn hdim hm ⟨x, i.isImmersion.normalClass x hn v⟩).snd⟩).2 =
      mvfderiv I (fun y ↦ (L.core.localTriv a ⟨y, L.canonicalSection y⟩).2) (i x) v := by
  -- in the chart at `a`, the canonical section reads as the local equation at `a`
  have hS : (fun y ↦ (L.core.localTriv a ⟨y, L.canonicalSection y⟩).2) =ᶠ[𝓝 (i x)] L a := by
    filter_upwards [(L.isOpen_baseSet a).mem_nhds hx] with y hy
    exact congrArg Prod.snd (L.localTriv_canonicalSection hy)
  have hd := congrArg (· v)
    (L.mvfderiv_eq_ratio_smul (L.mem_baseSet (i x)) hx (mem_range_self x))
  simp only [smul_apply, smul_eq_mul] at hd
  rw [hS.mvfderiv_eq, hd, normalBundleDiffeomorph_apply]
  simp only [VectorBundleCore.localTriv_apply, core_indexAt,
    SmoothEmbedding.DefiningFunctions.normalEquiv_normalClass, definingFunctions_apply,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, core_coordChange_apply]

end Embedding

end LocalEquations

end TauCeti
