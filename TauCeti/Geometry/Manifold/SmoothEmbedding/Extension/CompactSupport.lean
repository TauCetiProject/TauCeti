/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Compactly supported extensions from an embedded submanifold

Let `i : S → M` be a smooth embedding of a boundaryless manifold. Every compactly supported
vector-valued function of class `C^k` on `S` is the restriction along `i` of a compactly supported
function of class `C^k` on `M`
(`Manifold.IsSmoothEmbedding.exists_contMDiff_extension_hasCompactSupport`). The image need not be
closed, and no finite-dimensionality assumption on the source is needed.

Use these results to represent compactly supported test functions on a submanifold as ambient
test functions, with equality along the entire submanifold. The ambient manifold is assumed
finite-dimensional, Hausdorff and of class `C^k`; σ-compactness is not required. The data may take
values in any normed real vector space. Both unbundled and bundled forms are provided.

## Main statements

* `Manifold.IsSmoothEmbedding.exists_contMDiff_extension_hasCompactSupport`: compactly supported
  data on an embedded submanifold extend to compactly supported data.
* `Manifold.IsSmoothEmbedding.exists_contMDiffMap_extension_hasCompactSupport_comp_eq`: the same for
  bundled smooth maps.
-/

public section

open Set Function Topology
open scoped ContDiff Manifold

namespace Manifold.IsSmoothEmbedding

variable {E E' H H' S M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace M] [ChartedSpace H' M]
  [I.Boundaryless] [IsManifold J k M] [T2Space M]

/-- **Compactly supported extension from an embedded submanifold.** A compactly supported
vector-valued function of class `C^k` on an embedded boundaryless submanifold,
closed or not, is the restriction of a compactly supported function of class `C^k` on the ambient
manifold. -/
theorem exists_contMDiff_extension_hasCompactSupport
    {i : S → M} (hi : IsSmoothEmbedding I J k i) {f : S → V} (hf : ContMDiff I 𝓘(ℝ, V) k f)
    (hc : HasCompactSupport f) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ HasCompactSupport F ∧ F ∘ i = f := by
  classical
  choose W hW hiW r hr hri using fun x : S ↦
    (hi.isImmersion.isImmersionAt x).exists_contMDiffOn_retraction hi.isEmbedding
  obtain ⟨s, ρ, hρW, hρc, -, -, hρsum⟩ :=
    (hc.isCompact.image hi.isEmbedding.continuous).exists_finset_contMDiff_sum_eq_one
      J (n := (k : ℕ∞ω)) (by simp) hW (by
        rintro _ ⟨x, -, rfl⟩
        exact ⟨x, hiW x⟩)
  refine ⟨fun y ↦ ∑ x ∈ s, ρ x y • f (r x y),
    ContMDiff.sum (fun x _ ↦ (hf.comp_contMDiffOn (hr x)).contMDiff_smul_of_tsupport_subset
      (hW x) (ρ x).contMDiff.contMDiffOn (hρW x)),
    ?_, funext fun x ↦ ?_⟩
  · simpa only [Finset.sum_fn] using
      (HasCompactSupport.finset_sum (s := s)
        (f := fun x y ↦ ρ x y • f (r x y)) fun x _ ↦ (hρc x).smul_right)
  dsimp only [comp_apply]
  have heq : ∀ z ∈ s, ρ z (i x) • f (r z (i x)) = ρ z (i x) • f x := by
    intro z _
    by_cases hz : i x ∈ W z
    · rw [hri z x hz]
    · have hzero : ρ z (i x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (hρW z h)
      simp [hzero]
  rw [Finset.sum_congr rfl heq, ← Finset.sum_smul]
  by_cases hx : x ∈ tsupport f
  · rw [hρsum (i x) (mem_image_of_mem i hx), one_smul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Compactly supported extension from an embedded submanifold**, for bundled smooth maps.
The image need not be closed. -/
theorem exists_contMDiffMap_extension_hasCompactSupport_comp_eq
    {i : S → M} (hi : IsSmoothEmbedding I J k i)
    (f : C^k⟮I, S; 𝓘(ℝ, V), V⟯) (hc : HasCompactSupport f) :
    ∃ F : C^k⟮J, M; 𝓘(ℝ, V), V⟯, HasCompactSupport F ∧ F ∘ i = f := by
  obtain ⟨F, hF, hFc, hFi⟩ := hi.exists_contMDiff_extension_hasCompactSupport f.contMDiff hc
  exact ⟨⟨F, hF⟩, hFc, hFi⟩

end Manifold.IsSmoothEmbedding
