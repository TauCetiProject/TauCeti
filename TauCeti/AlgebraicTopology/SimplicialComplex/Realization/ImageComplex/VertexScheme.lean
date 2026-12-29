/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex

/-!
# The vertex scheme of an image complex

Let `p : ι → E` be vertex data whose linear extension over the realization of `K` is injective, so
that it spans the image complex `K.imageComplex p hp` in `E`. Its vertices are the points `p v`,
and `v ↦ p v` relabels the vertices of `K` bijectively onto them
(`AbstractSimplicialComplex.imageComplexVertexEmbedding`). This relabelling carries the faces of
`K` exactly onto the faces of the vertex scheme of the image complex
(`AbstractSimplicialComplex.mem_vertexScheme_imageComplex_iff`), and on realizations, read in `E`,
it is the linear extension of `p`
(`AbstractSimplicialComplex.realizationToAmbient_realizationMap_imageComplexVertexEmbedding`).

So a statement about the realization of the vertex scheme of an image complex, such as a
refinement homeomorphism of a geometric subdivision, can be read on the realization of `K`
itself.
-/

public section

noncomputable section

open Set Function
open _root_.PreAbstractSimplicialComplex (SimplicialMap)

namespace AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {K : AbstractSimplicialComplex ι}
  {p : ι → E} {hp : Injective (K.linearExtension p)}

/-- The point `p v` is a vertex of the image complex. -/
theorem mem_vertices_imageComplex (v : ι) : p v ∈ (K.imageComplex p hp).vertices := by
  rw [vertices_imageComplex]
  exact ⟨v, rfl⟩

variable (K hp) in
/-- The relabelling of the vertices of `K` by their points `p v`, as an injective map onto the
vertices of the image complex. -/
def imageComplexVertexEmbedding : ι ↪ (K.imageComplex p hp).vertices where
  toFun v := ⟨p v, mem_vertices_imageComplex v⟩
  inj' v w hvw := vertex_injective K (hp (by
    rw [linearExtension_vertex, linearExtension_vertex]
    exact congrArg Subtype.val hvw))

/-- The relabelling sends a vertex `v` of `K` to the point `p v`. -/
@[simp]
theorem coe_imageComplexVertexEmbedding_apply (v : ι) :
    (imageComplexVertexEmbedding K hp v : E) = p v :=
  (rfl)

/-- Every vertex of the image complex is the point `p v` of a vertex `v` of `K`. -/
theorem surjective_imageComplexVertexEmbedding :
    Surjective (imageComplexVertexEmbedding K hp) := by
  rintro ⟨w, hw⟩
  rw [vertices_imageComplex] at hw
  obtain ⟨v, rfl⟩ := hw
  exact ⟨v, Subtype.ext (coe_imageComplexVertexEmbedding_apply v)⟩

/-- The faces of the vertex scheme of the image complex are exactly the faces of `K`, relabelled
by their points. -/
theorem mem_vertexScheme_imageComplex_iff {ρ : Finset (K.imageComplex p hp).vertices} :
    ρ ∈ (K.imageComplex p hp).vertexScheme ↔
      ρ ∈ K.toPreAbstractSimplicialComplex.map (imageComplexVertexEmbedding K hp) := by
  rw [Geometry.SimplicialComplex.mem_vertexScheme_iff, mem_imageComplex_faces,
    PreAbstractSimplicialComplex.mem_map_iff]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  have himg : p '' (σ : Set ι) = Subtype.val '' (imageComplexVertexEmbedding K hp '' σ) := by
    simp only [image_image, coe_imageComplexVertexEmbedding_apply]
  rw [Finset.coe_map, Embedding.coe_subtype, himg, ← Finset.coe_image]
  exact Subtype.val_injective.image_injective.eq_iff.trans Finset.coe_inj

/-- Relabelling the vertices of `K` by their points is simplicial into the vertex scheme of the
image complex. -/
theorem map_imageComplexVertexEmbedding_le :
    K.toPreAbstractSimplicialComplex.map (imageComplexVertexEmbedding K hp) ≤
      (K.imageComplex p hp).vertexScheme.toPreAbstractSimplicialComplex :=
  fun _ hρ => mem_vertexScheme_imageComplex_iff.mpr hρ

/-- Read in `E`, the relabelling of `|K|` onto the realization of the vertex scheme of the image
complex is the linear extension of `p`. -/
@[simp]
theorem realizationToAmbient_realizationMap_imageComplexVertexEmbedding (x : Realization K) :
    (K.imageComplex p hp).realizationToAmbient
        ((SimplicialMap.ofMapLE _ map_imageComplexVertexEmbedding_le).realizationMap x) =
      K.linearExtension p x := by
  rw [Geometry.SimplicialComplex.realizationToAmbient_apply, ← linearExtension_apply,
    linearExtension_realizationMap]
  congr 1
  funext v
  rw [comp_apply, SimplicialMap.coe_ofMapLE, coe_imageComplexVertexEmbedding_apply]

end AbstractSimplicialComplex
