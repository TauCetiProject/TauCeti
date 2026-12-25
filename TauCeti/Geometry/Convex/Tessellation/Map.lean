/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import TauCeti.Geometry.Convex.Tessellation.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts

import TauCeti.Analysis.Convex.Exposed
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Images of tessellations under continuous affine equivalences

A continuous affine equivalence `e : E ≃ᴬ[ℝ] F` carries a nonempty compact set `K` to the nonempty
compact set `K.map e e.continuous`. It carries exposed subsets to exposed subsets and preserves the
dimension of affine hulls, so it carries the `k`-faces of `K` onto the `k`-faces of the image, and
the `k`-faces of a set of cells onto the `k`-faces of its image. The image of a tessellation is a
tessellation, and the image of a face-to-face set of cells is face-to-face.

Translations are the case used for stationary random tessellations, where the face counting
measures of a translated tessellation are the images of the original ones. The translate
`NonemptyCompacts.shift (x, K)` of a nonempty compact set is its image under the continuous affine
equivalence `y ↦ x + y`, so translates of tessellations and of face-to-face sets of cells are again
such.

## Main results

* `TauCeti.faces_map`: the `k`-faces of the image of `K` are the images of the `k`-faces of `K`.
* `TauCeti.tessFaces_image_map`: the same for the `k`-faces of a set of cells.
* `TauCeti.IsTessellation.image_map`: the image of a tessellation is a tessellation.
* `TauCeti.IsFaceToFace.image_map`: the image of a face-to-face set of cells is face-to-face.
* `TopologicalSpace.NonemptyCompacts.shift_eq_map_constVAdd`: translating a nonempty compact set
  is taking its image under a continuous affine translation.
* `TauCeti.IsTessellation.image_shift` and `TauCeti.IsFaceToFace.image_shift`: the translate of a
  tessellation is a tessellation, and that of a face-to-face set of cells is face-to-face.
-/

public section

open Set TopologicalSpace Module

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The `k`-faces of the image of `K` under a continuous affine equivalence are the images of the
`k`-faces of `K`. -/
theorem faces_map (e : E ≃ᴬ[ℝ] F) (k : ℕ) (K : NonemptyCompacts E) :
    faces k (K.map e e.continuous) = (fun G ↦ G.map e e.continuous) '' faces k K := by
  ext G
  simp only [mem_faces, mem_image, NonemptyCompacts.coe_map]
  constructor
  · rintro ⟨hG, hk⟩
    refine ⟨G.map e.symm e.symm.continuous, ⟨?_, ?_⟩, ?_⟩
    · simpa only [NonemptyCompacts.coe_map, e.symm_image_image] using
        hG.image_continuousAffineEquiv e.symm
    · rwa [NonemptyCompacts.coe_map, ← e.symm.coe_coe, AffineEquiv.finrank_vectorSpan_image]
    · ext x
      simp only [NonemptyCompacts.coe_map, SetLike.mem_coe, e.image_symm_image]
  · rintro ⟨G, ⟨hG, hk⟩, rfl⟩
    refine ⟨by simpa using hG.image_continuousAffineEquiv e, ?_⟩
    rwa [NonemptyCompacts.coe_map, ← e.coe_coe, AffineEquiv.finrank_vectorSpan_image]

/-- The `k`-faces of the image of a set of cells under a continuous affine equivalence are the
images of its `k`-faces. -/
theorem tessFaces_image_map (e : E ≃ᴬ[ℝ] F) (k : ℕ) (T : Set (NonemptyCompacts E)) :
    tessFaces k ((fun K ↦ K.map e e.continuous) '' T) =
      (fun G ↦ G.map e e.continuous) '' tessFaces k T := by
  ext G
  simp only [mem_tessFaces, mem_image, exists_exists_and_eq_and, faces_map]
  aesop

/-- The image of a tessellation under a continuous affine equivalence is a tessellation. -/
theorem IsTessellation.image_map {T : Set (NonemptyCompacts E)} (hT : IsTessellation T)
    (e : E ≃ᴬ[ℝ] F) : IsTessellation ((fun K ↦ K.map e e.continuous) '' T) where
  locallyFinite := by
    refine LocallyFinite.of_comp_surjective imageFactorization_surjective ?_
    have := hT.locallyFinite.preimage_continuous e.symm.continuous
    simpa only [Function.comp_def, imageFactorization, NonemptyCompacts.coe_map,
      e.preimage_symm] using this
  convex := by
    rintro _ ⟨K, hK, rfl⟩
    rw [NonemptyCompacts.coe_map, ← e.coe_coe, ← AffineEquiv.coe_toAffineMap]
    exact (hT.convex K hK).affine_image _
  interior_nonempty := by
    rintro _ ⟨K, hK, rfl⟩
    have he : IsHomeomorph e := e.toHomeomorph.isHomeomorph
    rw [NonemptyCompacts.coe_map, ← he.image_interior]
    exact (hT.interior_nonempty K hK).image _
  biUnion_eq_univ := by
    rw [biUnion_image]
    simp only [NonemptyCompacts.coe_map, ← image_iUnion₂, hT.biUnion_eq_univ,
      image_univ_of_surjective e.surjective]
  pairwise_disjoint_interior := by
    refine (InjOn.pairwise_image ((NonemptyCompacts.map_injective e.continuous
      e.injective).injOn)).2 fun K hK L hL hKL ↦ ?_
    have he : IsHomeomorph e := e.toHomeomorph.isHomeomorph
    simp only [Function.onFun, NonemptyCompacts.coe_map,
      ← he.image_interior]
    exact (disjoint_image_iff e.injective).2 (hT.pairwise_disjoint_interior hK hL hKL)

/-- The image of a face-to-face set of cells under a continuous affine equivalence is
face-to-face. -/
theorem IsFaceToFace.image_map {T : Set (NonemptyCompacts E)} (hT : IsFaceToFace T)
    (e : E ≃ᴬ[ℝ] F) : IsFaceToFace ((fun K ↦ K.map e e.continuous) '' T) := by
  rw [isFaceToFace_iff]
  rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩
  simp only [NonemptyCompacts.coe_map, ← image_inter e.injective]
  exact (hT.isExposed_inter hK hL).image_continuousAffineEquiv e

end TauCeti

namespace TopologicalSpace.NonemptyCompacts

/-- The translate `K + x` of a nonempty compact set is its image under the continuous affine
equivalence `y ↦ x + y`. -/
theorem shift_eq_map_constVAdd {k E : Type*} [Ring k] [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (x : E) :
    (fun K ↦ shift (x, K)) =
      fun K : NonemptyCompacts E ↦ K.map (ContinuousAffineEquiv.constVAdd k E x)
        (ContinuousAffineEquiv.constVAdd k E x).continuous := by
  funext K
  refine NonemptyCompacts.ext ?_
  simp only [coe_shift, coe_map]
  refine image_congr fun y _ ↦ ?_
  simp [← ContinuousAffineEquiv.coe_coe, ContinuousAffineEquiv.constVAdd_coe, add_comm]

end TopologicalSpace.NonemptyCompacts

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The translate of a tessellation is a tessellation. -/
theorem IsTessellation.image_shift {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) (x : E) :
    IsTessellation ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) := by
  rw [NonemptyCompacts.shift_eq_map_constVAdd (k := ℝ)]
  exact hT.image_map _

/-- The translate of a face-to-face set of cells is face-to-face. -/
theorem IsFaceToFace.image_shift {T : Set (NonemptyCompacts E)} (hT : IsFaceToFace T) (x : E) :
    IsFaceToFace ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) := by
  rw [NonemptyCompacts.shift_eq_map_constVAdd (k := ℝ)]
  exact hT.image_map _

end TauCeti
