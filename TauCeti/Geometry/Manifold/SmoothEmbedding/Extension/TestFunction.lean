/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.CompactSupport

/-!
# Test functions on an embedded submanifold with parameters

Let `e : M → V` be a smooth embedding of a boundaryless manifold in a normed space, let `P` be a
normed space of parameters, and let `C ⊆ P × V` be compact. A smooth compactly supported family of
functions `K z` on `M`, for `z ∈ P`, such that `(z, e x)` is in the interior of `C` for all `(z, x)`
in the support, is of the form `K z x = h(z, e x)` for a smooth function `h` on `P × V` supported in
`C` (`Manifold.IsSmoothEmbedding.exists_contDiffMapSupportedIn_comp_eq`). The function `h` is an
element of Mathlib's space `𝓓_{C}(P × V, W)`, so the support is prescribed, unlike in
`Manifold.IsSmoothEmbedding.exists_contMDiff_extension_hasCompactSupport`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Lemma 5.34 (extension from
  embedded submanifolds).
-/

public section

open Function Set TopologicalSpace
open scoped Distributions Manifold

namespace Manifold.IsSmoothEmbedding

variable {E G M P V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : M → V} {C : Compacts (P × V)}

/-- **Families of test functions on an embedded manifold extend to the ambient space.** Let
`e : M → V` be a smooth embedding of a boundaryless manifold in a normed space, and `C ⊆ P × V` a
compact set. A smooth compactly supported family `K : P → M → W` such that `(z, e x)` is in the
interior of `C` for all `(z, x)` in the support of `K` is `K z x = h(z, e x)` for a smooth function
`h` on `P × V` supported in `C`. -/
theorem exists_contDiffMapSupportedIn_comp_eq (he : IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
    {K : P → M → W} (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) (⊤ : ℕ∞) (uncurry K))
    (hKc : HasCompactSupport (uncurry K))
    (hKC : ∀ q ∈ tsupport (uncurry K), (q.1, e q.2) ∈ interior (C : Set (P × V))) :
    ∃ h : 𝓓_{C}(P × V, W), ∀ z x, h (z, e x) = K z x := by
  obtain hK0 | ⟨q, hq⟩ := (tsupport (uncurry K)).eq_empty_or_nonempty
  · exact ⟨0, fun z x ↦ (congrFun (tsupport_eq_empty_iff.1 hK0) (z, x)).symm⟩
  -- The compact set `C` has interior points, so `P` and `V` are finite-dimensional.
  have := C.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_interior_iff_mem_nhds.1 (hKC q hq))
  have : FiniteDimensional ℝ (P × V) := .of_locallyCompactSpace ℝ
  have : FiniteDimensional ℝ P := .of_surjective (LinearMap.fst ℝ P V) LinearMap.fst_surjective
  have : FiniteDimensional ℝ V := .of_surjective (LinearMap.snd ℝ P V) LinearMap.snd_surjective
  -- Extend `K` from the embedded submanifold `P × M` of `P × V`, and cut the extension off.
  obtain ⟨f, hf, -, hfK⟩ := (IsSmoothEmbedding.id (I := 𝓘(ℝ, P)) (M := P)).prodMap he
    |>.exists_contMDiff_extension_hasCompactSupport hK hKc
  have hc : IsCompact (Prod.map id e '' tsupport (uncurry K)) :=
    hKc.isCompact.image (continuous_id.prodMap he.isEmbedding.continuous)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, P × V)
    (n := ⊤) hc.isClosed (image_subset_iff.2 hKC)
  refine ⟨.of_support_subset (f := fun q ↦ χ q • f q) (χ.contMDiff.contDiff.smul ?_) fun q hq ↦ ?_,
    fun z x ↦ ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
    exact hf.contDiff
  · by_contra h
    exact hq (by simp [hχ0 q h])
  · have hfz : f (z, e x) = K z x := congrFun hfK (z, x)
    by_cases h : (z, x) ∈ tsupport (uncurry K)
    · have h1 : χ (z, e x) = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 _
        (mem_image_of_mem _ h)).self_of_nhds
      exact (congrArg₂ _ h1 hfz).trans (one_smul _ _)
    · have h0 : K z x = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry K) h
      exact (congrArg _ (hfz.trans h0)).trans ((smul_zero _).trans h0.symm)

end Manifold.IsSmoothEmbedding
