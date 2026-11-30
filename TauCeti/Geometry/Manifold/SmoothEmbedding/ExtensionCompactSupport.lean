/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# Compactly supported extensions from an embedded submanifold

Let `i : S → M` be a smooth embedding of a boundaryless manifold. Every compactly supported
vector-valued function of class `C^k` on `S` is the restriction along `i` of a compactly supported
function of class `C^k` on `M`
(`Manifold.IsSmoothEmbedding.exists_contMDiff_hasCompactSupport_extension`). The image need not be
closed: an embedded submanifold is closed in an open neighbourhood of each compact subset of it.
When the image is closed, the source need not be finite-dimensional
(`Manifold.IsSmoothEmbedding.exists_contMDiff_hasCompactSupport_extension_of_isClosed_range`).

The extension needs no tubular neighbourhood. A global extension `F` is given by Tau Ceti's
`Manifold.IsSmoothEmbedding.exists_contMDiff_extension_of_isClosed_range`, which glues the local
extensions through the smooth retractions of the immersion normal form with a partition of unity.
Multiplying it by a compactly supported smooth function equal to `1` on the compact image of the
support makes it compactly supported, without changing it along `S`: off the support of the data
both vanish there. For a non-closed image, the function is first extended from the closure of a
relatively compact open neighbourhood `O` of the support, and the bump is supported in an open set
`U` with `i ⁻¹' U = O`, which exists since `i` is an embedding.

## Main statements

* `Manifold.IsSmoothEmbedding.exists_contMDiff_hasCompactSupport_extension`: compactly supported
  data on an embedded submanifold extend to compactly supported data.
* `Manifold.IsSmoothEmbedding.exists_contMDiff_hasCompactSupport_extension_of_isClosed_range`:
  compactly supported data on a closed embedded submanifold extend to compactly supported data.
* `Manifold.IsSmoothEmbedding.exists_contMDiffMap_hasCompactSupport_comp_eq`: the same for
  bundled smooth maps.
-/

public section

open Set Function
open scoped ContDiff Manifold

namespace Manifold.IsSmoothEmbedding

variable {E E' H H' S M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace M] [ChartedSpace H' M]
  [I.Boundaryless] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Compactly supported extension from a closed embedded submanifold.** A compactly supported
vector-valued function of class `C^k` on a closed embedded boundaryless submanifold is the
restriction of a compactly supported function of class `C^k` on the ambient manifold. -/
theorem exists_contMDiff_hasCompactSupport_extension_of_isClosed_range {i : S → M}
    (hi : IsSmoothEmbedding I J k i) (hclosed : IsClosed (range i))
    {f : S → V} (hf : ContMDiff I 𝓘(ℝ, V) k f) (hc : HasCompactSupport f) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ HasCompactSupport F ∧ F ∘ i = f := by
  obtain ⟨F, hF, hFi⟩ := hi.exists_contMDiff_extension_of_isClosed_range hclosed hf
  let e := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding i hi
  obtain ⟨χ, hχ, hχc, -⟩ := e.exists_contMDiffMap_extension_hasCompactSupport
    (⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩ : C^k⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯) hc isOpen_univ
    (subset_univ _)
  refine ⟨fun y ↦ χ y • F y, χ.contMDiff.smul hF, hχc.smul_right, funext fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · have h1 : χ (i x) = 1 := by simpa [e] using hχ hx
    simp [h1, ← hFi]
  · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h0' : F (i x) = 0 := by rw [← h0, ← hFi, comp_apply]
    simp [h0, h0']

/-- **Compactly supported extension from an embedded submanifold.** A compactly supported
vector-valued function of class `C^k` on an embedded finite-dimensional boundaryless submanifold,
closed or not, is the restriction of a compactly supported function of class `C^k` on the ambient
manifold. -/
theorem exists_contMDiff_hasCompactSupport_extension [FiniteDimensional ℝ E] [T2Space S]
    {i : S → M} (hi : IsSmoothEmbedding I J k i) {f : S → V} (hf : ContMDiff I 𝓘(ℝ, V) k f)
    (hc : HasCompactSupport f) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ HasCompactSupport F ∧ F ∘ i = f := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  obtain ⟨O, hO, hfO, hOc⟩ := exists_isOpen_superset_and_isCompact_closure hc.isCompact
  obtain ⟨U, hU, hUO⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 hO
  let e := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding i hi
  obtain ⟨G, hG, hGc, -⟩ := e.exists_contMDiffMap_extension_hasCompactSupport
    (⟨f, hf⟩ : C^k⟮I, S; 𝓘(ℝ, V), V⟯) hOc isOpen_univ (subset_univ _)
  obtain ⟨χ, hχ, -, hχU⟩ := e.exists_contMDiffMap_extension_hasCompactSupport
    (⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩ : C^k⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯) hc hU (by
      rintro _ ⟨x, hx, rfl⟩
      have : x ∈ i ⁻¹' U := hUO ▸ hfO hx
      simpa [e] using this)
  refine ⟨fun y ↦ χ y • G y, χ.contMDiff.smul G.contMDiff, hGc.smul_left, funext fun x ↦ ?_⟩
  have hGx (hx : x ∈ closure O) : G (i x) = f x := by simpa [e] using hG hx
  by_cases hx : x ∈ tsupport f
  · have h1 : χ (i x) = 1 := by simpa [e] using hχ hx
    simp [h1, hGx (subset_closure (hfO hx))]
  · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hxO : x ∈ O
    · simp [hGx (subset_closure hxO), h0]
    · have hχ0 : χ (i x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hxO (hUO ▸ (hχU h : i x ∈ U))
      simp [hχ0, h0]

/-- **Compactly supported extension from a closed embedded submanifold**, for bundled smooth
maps. -/
theorem exists_contMDiffMap_hasCompactSupport_comp_eq {i : S → M}
    (hi : IsSmoothEmbedding I J k i) (hclosed : IsClosed (range i))
    (f : C^k⟮I, S; 𝓘(ℝ, V), V⟯) (hc : HasCompactSupport f) :
    ∃ F : C^k⟮J, M; 𝓘(ℝ, V), V⟯, HasCompactSupport F ∧ F ∘ i = f := by
  obtain ⟨F, hF, hFc, hFi⟩ :=
    hi.exists_contMDiff_hasCompactSupport_extension_of_isClosed_range hclosed f.contMDiff hc
  exact ⟨⟨F, hF⟩, hFc, hFi⟩

end Manifold.IsSmoothEmbedding
