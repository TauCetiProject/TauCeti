/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Geometric
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion

/-!
# Gluing embedded complexes along common faces

In Whitehead's and Munkres' construction of a smooth triangulation of a manifold, an embedded
complex in a coordinate chart is first made rectilinear near a polyhedron of the chart, and fitted
together with it along a common subcomplex
(`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_space_eq_union`). This file supplies
the gluing used after fitting, once the fitted complex has been subdivided compatibly with the
triangulation of the overlap: the embedded complex and the polyhedron together are again one
embedded complex, a single injective star immersion of one complex.

Injective star immersions represent the embedded complexes used here. A star immersion
(`TauCeti.IsStarImmersion`) is an immersion on every closed simplex whose differential at every
point is injective on the closed star of that point; global injectivity is a separate requirement.
Being an immersion on every closed simplex is a condition on one simplex at a
time and glues freely; injectivity on stars does not. Two edges leaving a common vertex, embedded
in the plane as `t ↦ (t, t ^ 2)` and `t ↦ (t, -t ^ 2)`, are each star immersions and meet only at
the vertex, but the glued map is not a star immersion: its differential identifies the two edges.
The gluing theorems therefore ask that the closed star of every point lies in one of the pieces.

The general form glues two injective star immersions `GA : |A| → M` and `GB : |B| → M` into a
manifold (`TauCeti.IsStarMImmersion`), defined on two subcomplexes of a complex `K`, the
relabellings of `A` and `B` along injective vertex maps, which agree exactly on the common part.
For maps into a normed space with its trivial model these are the Euclidean star immersions, and
for those the polyhedral form constructs `K`: for an injective star
immersion `G : |A| → E` and a geometric simplicial complex `N` in `E`, labelling every vertex of
`A` by its image under `G`, the faces of `A` and of `N` form one complex on the labels, and `G`
together with the inclusion of `|N|` glues to an injective star immersion of it with image
`G(|A|) ∪ |N|`. The hypotheses require that `G` is linear on the faces it sends onto
faces of `N`, meets `|N|` only in them, and sends the whole closed star of any point where it meets
a face of `N` not coming from `A` onto faces of `N`.

## Main results

* `TauCeti.exists_isStarMImmersion_injective_comp_realizationMap_eq`: two injective star
  immersions into a manifold of subcomplexes covering a complex, agreeing exactly on their
  overlap, glue to an injective star immersion when every closed star lies in one of the
  subcomplexes.
* `TauCeti.exists_isStarImmersion_injective_range_eq_union`: an injective star immersion and a
  geometric complex meeting it along faces on which it is linear glue to an injective star
  immersion of one complex, with image the union of the two.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Definitions 8.1–8.3 (immersions and embeddings of complexes) and Section 10 (fitting together
  embedded complexes in coordinate charts).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

noncomputable section

open Set Function AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff
  realizationMap_ofMapLE_injective support_realizationMap)
open scoped Manifold ContDiff

namespace TauCeti

section Glue

variable {V α β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {K : AbstractSimplicialComplex V} {A : AbstractSimplicialComplex α}
  {B : AbstractSimplicialComplex β}

variable {f : α ↪ V}
  (hf : A.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)

/-- On the closed simplex of the image of a face `ρ` of `A`, a map `h` on `|K|` which restricts
to `G` on `|A|` is `G` on the closed simplex of `ρ`, read through the relabelling. -/
private theorem comp_faceInclusion_image {X : Type*} {h : Realization K → X}
    {G : Realization A → X}
    (hG : h ∘ (SimplicialMap.ofMapLE f hf).realizationMap = G) (ρ : Face A)
    (hρ : ρ.val.image f ∈ K) :
    h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩ =
      G ∘ faceInclusion A ρ ∘ fun x => StandardSimplex.comap (f := f) x := by
  rw [← hG, comp_assoc, ← comp_assoc _ (faceInclusion A ρ),
    SimplicialMap.realizationMap_comp_faceInclusion]
  -- The face of `K` is indexed by the vertex map `ofMapLE f hf`, which is `f`, so compare the
  -- points through their coordinates.
  funext x
  refine congrArg h (Subtype.ext ?_)
  rw [comp_apply, comp_apply, faceInclusion_val, faceInclusion_val, StandardSimplex.map_val,
    SimplicialMap.coe_ofMapLE,
    ← StandardSimplex.map_val, StandardSimplex.map_comap]

/-- The star condition of a star immersion holds on pairs of faces in the image of `A`. -/
private theorem eq_of_hasDerivWithinAt_image {h : Realization K → M} {G : Realization A → M}
    (hG : h ∘ (SimplicialMap.ofMapLE f hf).realizationMap = G) (hGs : IsStarMImmersion I n G)
    (ρ ρ' : Face A) (hρ : ρ.val.image f ∈ K) (hρ' : ρ'.val.image f ∈ K)
    (b x : StandardSimplex (ρ.val.image f)) (b' y : StandardSimplex (ρ'.val.image f)) (u : E)
    (hb : (b : V →₀ ℝ) = b')
    (hx : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I (h (faceInclusion K ⟨ρ.val.image f, hρ⟩ b)) ∘
        h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩ ∘ StandardSimplex.lineMap b x)) u (Icc 0 1) 0)
    (hy : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I (h (faceInclusion K ⟨ρ.val.image f, hρ⟩ b)) ∘
        h ∘ faceInclusion K ⟨ρ'.val.image f, hρ'⟩ ∘ StandardSimplex.lineMap b' y)) u (Icc 0 1) 0) :
    (x : V →₀ ℝ) = y := by
  have hseg {ρ : Face A} (hρ : ρ.val.image f ∈ K) (b x : StandardSimplex (ρ.val.image f)) :
      h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩ ∘ StandardSimplex.lineMap b x =
        G ∘ faceInclusion A ρ ∘ StandardSimplex.lineMap (StandardSimplex.comap (f := f) b)
          (StandardSimplex.comap (f := f) x) := funext fun t => by
    have := congrFun (comp_faceInclusion_image hf hG ρ hρ) (StandardSimplex.lineMap b x t)
    simpa only [comp_apply, StandardSimplex.comap_lineMap] using this
  have hp : h (faceInclusion K ⟨ρ.val.image f, hρ⟩ b) =
      G (faceInclusion A ρ (StandardSimplex.comap (f := f) b)) := by
    simpa only [comp_apply] using congrFun (comp_faceInclusion_image hf hG ρ hρ) b
  rw [hseg, hp] at hx
  rw [hseg, hp] at hy
  have hc := (isStarMImmersion_iff.mp hGs).2 ρ ρ' _ _ _ _ u (by ext a; simp [hb]) hx hy
  rw [← StandardSimplex.map_comap (f := f) x, ← StandardSimplex.map_comap (f := f) y,
    StandardSimplex.map_val, StandardSimplex.map_val, hc]

/-- On every face of `K` in the image of `A`, a map `h` restricting to an immersion `G` of every
closed simplex of `A` is an immersion of the closed simplex. -/
private theorem isSimplexImmersion_image {h : Realization K → M} {G : Realization A → M}
    (hG : h ∘ (SimplicialMap.ofMapLE f hf).realizationMap = G) (hGs : IsStarMImmersion I n G)
    (ρ : Face A) (hρ : ρ.val.image f ∈ K) :
    IsSimplexImmersion I n (h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩) := by
  rw [comp_faceInclusion_image hf hG ρ hρ, ← comp_assoc]
  exact (hGs.isSimplexImmersion ρ).comp_comap

omit hf

/-- The star condition for a map `h` on `|K|` restricting to star immersions `GA` on `|A|` and `GB`
on `|B|`, when the closed star of every point of `|K|` lies in one of the two subcomplexes. -/
private theorem eq_of_hasDerivWithinAt_of_star {fA : α ↪ V} {fB : β ↪ V}
    (hA : A.toPreAbstractSimplicialComplex.map fA ≤ K.toPreAbstractSimplicialComplex)
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    {GA : Realization A → M} {GB : Realization B → M}
    (hGA : IsStarMImmersion I n GA) (hGB : IsStarMImmersion I n GB) {h : Realization K → M}
    (hcA : h ∘ (SimplicialMap.ofMapLE fA hA).realizationMap = GA)
    (hcB : h ∘ (SimplicialMap.ofMapLE fB hB).realizationMap = GB)
    (hstar : ∀ y : Realization K,
      (∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ A.toPreAbstractSimplicialComplex.map fA) ∨
        ∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ B.toPreAbstractSimplicialComplex.map fB)
    (σ τ : Face K) (b x : StandardSimplex σ.val) (b' y : StandardSimplex τ.val) (u : E)
    (hb : (b : V →₀ ℝ) = b')
    (hx : HasDerivWithinAt (IccExtend zero_le_one (extChartAt I (h (faceInclusion K σ b)) ∘
      h ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x)) u (Icc 0 1) 0)
    (hy : HasDerivWithinAt (IccExtend zero_le_one (extChartAt I (h (faceInclusion K σ b)) ∘
      h ∘ faceInclusion K τ ∘ StandardSimplex.lineMap b' y)) u (Icc 0 1) 0) :
    (x : V →₀ ℝ) = y := by
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨τ, hτ⟩ := τ
  have hbσ : (faceInclusion K ⟨σ, hσ⟩ b).val.support ⊆ σ := by
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset b
  have hbτ : (faceInclusion K ⟨σ, hσ⟩ b).val.support ⊆ τ := by
    rw [faceInclusion_val, hb]
    exact StandardSimplex.support_subset b'
  rcases hstar (faceInclusion K ⟨σ, hσ⟩ b) with hall | hall
  · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp (hall σ hσ hbσ)
    obtain ⟨ρ', hρ', rfl⟩ := mem_map_iff.mp (hall τ hτ hbτ)
    exact eq_of_hasDerivWithinAt_image hA hcA hGA ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ hσ hτ b x b' y u hb hx hy
  · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp (hall σ hσ hbσ)
    obtain ⟨ρ', hρ', rfl⟩ := mem_map_iff.mp (hall τ hτ hbτ)
    exact eq_of_hasDerivWithinAt_image hB hcB hGB ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ hσ hτ b x b' y u hb hx hy

/-- **Gluing two embedded complexes along common faces.** Let `K` contain two subcomplexes,
the relabellings of complexes `A` and `B` along injective vertex
maps `fA` and `fB`. Let `GA : |A| → M` and `GB : |B| → M` be injective `Cⁿ` star immersions into a
manifold which agree exactly on the common part: a point of `|A|` and a point of `|B|` have the
same image in `|K|` if and only if they have the same image in `M`. Suppose that the closed star of
every point of `|K|` lies in one of the two subcomplexes. Then `GA` and `GB` glue to an injective
`Cⁿ` star immersion of `|K|` into `M`.

The hypothesis on stars is needed: two edges sharing a vertex, each embedded by a star immersion
of its own, can be tangent at that vertex. -/
theorem exists_isStarMImmersion_injective_comp_realizationMap_eq {fA : α ↪ V} {fB : β ↪ V}
    (hA : A.toPreAbstractSimplicialComplex.map fA ≤ K.toPreAbstractSimplicialComplex)
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    {GA : Realization A → M} {GB : Realization B → M}
    (hGA : IsStarMImmersion I n GA) (hGB : IsStarMImmersion I n GB)
    (hGAi : Injective GA) (hGBi : Injective GB)
    (hAB : ∀ x z, (SimplicialMap.ofMapLE fA hA).realizationMap x =
      (SimplicialMap.ofMapLE fB hB).realizationMap z ↔ GA x = GB z)
    (hstar : ∀ y : Realization K,
      (∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ A.toPreAbstractSimplicialComplex.map fA) ∨
        ∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ B.toPreAbstractSimplicialComplex.map fB) :
    ∃ h : Realization K → M, IsStarMImmersion I n h ∧ Injective h ∧
      h ∘ (SimplicialMap.ofMapLE fA hA).realizationMap = GA ∧
      h ∘ (SimplicialMap.ofMapLE fB hB).realizationMap = GB := by
  classical
  have hK (σ : Finset V) (hσ : σ ∈ K) :
      σ ∈ A.toPreAbstractSimplicialComplex.map fA ∨
        σ ∈ B.toPreAbstractSimplicialComplex.map fB := by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have hs : (vertex K v).val.support ⊆ σ := by
      simpa only [support_vertex, Finset.singleton_subset_iff] using hv
    exact (hstar (vertex K v)).imp (fun h => h σ hσ hs) (fun h => h σ hσ hs)
  set iA := (SimplicialMap.ofMapLE fA hA).realizationMap
  set iB := (SimplicialMap.ofMapLE fB hB).realizationMap
  have hiA : Injective iA := realizationMap_ofMapLE_injective fA.injective hA
  have hiB : Injective iB := realizationMap_ofMapLE_injective fB.injective hB
  have hcov (y : Realization K) : y ∈ range iA ∨ y ∈ range iB :=
    (hK _ (support_mem K y)).imp (mem_range_realizationMap_ofMapLE_iff hA).mpr
      (mem_range_realizationMap_ofMapLE_iff hB).mpr
  -- Read a point of `|K|` in `|B|` when it comes from there, and in `|A|` otherwise.
  let h : Realization K → M := fun y =>
    if hy : y ∈ range iB then GB hy.choose else GA ((hcov y).resolve_right hy).choose
  have hhB (z : Realization B) : h (iB z) = GB z := by
    have hz : iB z ∈ range iB := ⟨z, rfl⟩
    dsimp only [h]
    rw [dite_eq_left hz]
    exact congrArg GB (hiB hz.choose_spec)
  have hhA (x : Realization A) : h (iA x) = GA x := by
    by_cases hx : iA x ∈ range iB
    · obtain ⟨z, hz⟩ := hx
      rw [← hz, hhB]
      exact ((hAB x z).mp hz.symm).symm
    · dsimp only [h]
      rw [dite_eq_right hx]
      exact congrArg GA (hiA ((hcov (iA x)).resolve_right hx).choose_spec)
  have hcA : h ∘ iA = GA := funext hhA
  have hcB : h ∘ iB = GB := funext hhB
  refine ⟨h, isStarMImmersion_iff.mpr ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩,
    fun y₁ y₂ he => ?_, hcA, hcB⟩
  · obtain ⟨σ, hσ⟩ := σ
    rcases hK σ hσ with hσA | hσB
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσA
      exact isSimplexImmersion_image hA hcA hGA ⟨ρ, hρ⟩ hσ
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσB
      exact isSimplexImmersion_image hB hcB hGB ⟨ρ, hρ⟩ hσ
  · -- The closed star of the common point lies in one of the two subcomplexes.
    exact eq_of_hasDerivWithinAt_of_star hA hB hGA hGB hcA hcB hstar σ τ b x b' y u hb hx hy
  · rcases hcov y₁ with ⟨x₁, rfl⟩ | ⟨z₁, rfl⟩ <;> rcases hcov y₂ with ⟨x₂, rfl⟩ | ⟨z₂, rfl⟩
    · exact congrArg iA (hGAi (by rwa [hhA, hhA] at he))
    · exact (hAB x₁ z₂).mpr (by rwa [hhA, hhB] at he)
    · rw [hhB, hhA] at he
      exact ((hAB x₂ z₁).mpr he.symm).symm
    · exact congrArg iB (hGBi (by rwa [hhB, hhB] at he))

end Glue

section Polyhedron

attribute [local instance] Classical.decEq

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
  {A : AbstractSimplicialComplex α} {G : Realization A → E} {N : Geometry.SimplicialComplex ℝ E}

variable (N) in
/-- The label of a vertex of `A`: its image under `G`. -/
private def labelA (hGi : Injective G) : α ↪ ↥(range (G ∘ vertex A) ∪ N.vertices) :=
  Embedding.codRestrict _ ⟨G ∘ vertex A, hGi.comp (vertex_injective A)⟩
    fun a => Or.inl ⟨a, rfl⟩

variable (G N) in
/-- The label of a vertex of `N`: the vertex itself. -/
private def labelN : N.vertices ↪ ↥(range (G ∘ vertex A) ∪ N.vertices) :=
  Set.embeddingOfSubset N.vertices (range (G ∘ vertex A) ∪ N.vertices) subset_union_right

/-- Reading the labels of `A` as points of `E` gives `G` on the vertices; this holds by the
definition of `labelA`. -/
private theorem val_comp_labelA (hGi : Injective G) :
    Subtype.val ∘ labelA N hGi = G ∘ vertex A :=
  rfl

/-- Reading the labels of `N` as points of `E` gives the vertices themselves; this holds by the
definition of `labelN`. -/
private theorem val_comp_labelN : Subtype.val ∘ labelN G N = Subtype.val :=
  rfl

variable (N) in
/-- The complex of the faces of `A` and of `N`, labelled by points of `E`. -/
private def unionComplex (hGi : Injective G) :
    AbstractSimplicialComplex ↥(range (G ∘ vertex A) ∪ N.vertices) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
    (A.toPreAbstractSimplicialComplex.map (labelA N hGi) ⊔
      N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N)) (by
      rintro ⟨w, ⟨a, rfl⟩ | hw⟩
      · exact Or.inl ⟨{a}, A.singleton_mem a, Finset.image_singleton (labelA N hGi) a⟩
      · exact Or.inr ⟨{⟨w, hw⟩}, N.vertexScheme.singleton_mem _,
          Finset.image_singleton (labelN G N) ⟨w, hw⟩⟩)

/-- The faces of `A`, labelled by `G`, are faces of the union complex. This is `le_sup_left`
by definition: `toAbstractSimplicialComplex` preserves the underlying precomplex. -/
private theorem map_labelA_le (hGi : Injective G) :
    A.toPreAbstractSimplicialComplex.map (labelA N hGi) ≤
      (unionComplex N hGi).toPreAbstractSimplicialComplex :=
  le_sup_left

/-- The faces of `N` are faces of the union complex. This is `le_sup_right` by definition:
`toAbstractSimplicialComplex` preserves the underlying precomplex. -/
private theorem map_labelN_le (hGi : Injective G) :
    N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N) ≤
      (unionComplex N hGi).toPreAbstractSimplicialComplex :=
  le_sup_right

/-- Every face of the union complex comes from `A` or from `N`. This holds by definition:
`toAbstractSimplicialComplex` preserves faces, and the supremum takes their set union. -/
private theorem mem_map_or_mem_map_of_mem_unionComplex (hGi : Injective G) {σ}
    (hσ : σ ∈ unionComplex N hGi) :
    σ ∈ A.toPreAbstractSimplicialComplex.map (labelA N hGi) ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N) :=
  hσ

/-- The labels of a set of vertices of `A`, read in `E`, are their images under `G`. -/
private theorem image_val_image_labelA (hGi : Injective G) (s : Finset α) :
    (s.image (labelA N hGi)).image Subtype.val = s.image (G ∘ vertex A) := by
  rw [Finset.image_image, val_comp_labelA]

/-- The labels of a set of vertices of `N`, read in `E`, are the vertices themselves. -/
private theorem image_val_image_labelN (t : Finset N.vertices) :
    (t.image (labelN G N)).image Subtype.val = t.map (Embedding.subtype (· ∈ N.vertices)) := by
  rw [Finset.image_image, val_comp_labelN, Finset.map_eq_image, Embedding.coe_subtype]

/-- A face of `A` whose image under `G` spans a face of `N` is, in the union complex, a face
coming from `N`. -/
private theorem image_labelA_mem_map_labelN (hGi : Injective G) (s : Finset α)
    (hs : s.image (G ∘ vertex A) ∈ N.faces) :
    s.image (labelA N hGi) ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N) := by
  obtain ⟨τ, hτ, hτs⟩ := Geometry.SimplicialComplex.mem_faces_iff_exists_mem_vertexScheme.mp hs
  refine ⟨τ, hτ, Finset.image_injective Subtype.val_injective ?_⟩
  rw [image_val_image_labelN, image_val_image_labelA, hτs]

/-- The copy of `|A|` in the union complex relabels supports along `labelA`. -/
private theorem support_realizationMap_labelA (hGi : Injective G) (x : Realization A) :
    ((SimplicialMap.ofMapLE (labelA N hGi) (map_labelA_le hGi)).realizationMap x).val.support =
      x.val.support.image (labelA N hGi) := by
  rw [support_realizationMap, SimplicialMap.coe_ofMapLE]

/-- The copy of `|N|` in the union complex relabels supports along `labelN`. -/
private theorem support_realizationMap_labelN (hGi : Injective G) (z : Realization N.vertexScheme) :
    ((SimplicialMap.ofMapLE (labelN G N) (map_labelN_le hGi)).realizationMap z).val.support =
      z.val.support.image (labelN G N) := by
  rw [support_realizationMap, SimplicialMap.coe_ofMapLE]

/-- Where the copies of `|A|` and `|N|` in the union complex meet, `G` and the comparison map of
`N` agree, as `G` is linear there. -/
private theorem eq_realizationToAmbient_of_realizationMap_eq (hGi : Injective G)
    (hlin : ∀ x : Realization A, x.val.support.image (G ∘ vertex A) ∈ N.faces →
      G x = A.linearExtension (G ∘ vertex A) x)
    (x : Realization A) (z : Realization N.vertexScheme)
    (hxz : (SimplicialMap.ofMapLE (labelA N hGi) (map_labelA_le hGi)).realizationMap x =
      (SimplicialMap.ofMapLE (labelN G N) (map_labelN_le hGi)).realizationMap z) :
    G x = N.realizationToAmbient z := by
  have hs : x.val.support.image (G ∘ vertex A) ∈ N.faces := by
    have := congrArg (fun y : Realization (unionComplex N hGi) =>
      y.val.support.image Subtype.val) hxz
    simp only [support_realizationMap_labelA, support_realizationMap_labelN,
      image_val_image_labelA, image_val_image_labelN] at this
    rw [this]
    exact Geometry.SimplicialComplex.mem_vertexScheme_iff.mp (support_mem _ z)
  have hlinA := linearExtension_realizationMap
    (SimplicialMap.ofMapLE (labelA N hGi) (map_labelA_le hGi)) Subtype.val x
  have hlinN := linearExtension_realizationMap
    (SimplicialMap.ofMapLE (labelN G N) (map_labelN_le hGi)) Subtype.val z
  rw [SimplicialMap.coe_ofMapLE, val_comp_labelA] at hlinA
  rw [SimplicialMap.coe_ofMapLE, val_comp_labelN] at hlinN
  rw [hlin x hs, ← hlinA, hxz, hlinN, Geometry.SimplicialComplex.realizationToAmbient_apply,
    linearExtension_apply]

/-- The closed star of every point of the union complex lies in the copy of `A` or in the copy of
`N`. -/
private theorem star_subset_map_labelA_or_map_labelN (hGi : Injective G)
    (hlin : ∀ x : Realization A, x.val.support.image (G ∘ vertex A) ∈ N.faces →
      G x = A.linearExtension (G ∘ vertex A) x)
    (hstar : ∀ x : Realization A, ∀ τ ∈ N.faces, G x ∈ convexHull ℝ (τ : Set E) →
      (∀ ρ ∈ A, ρ.image (G ∘ vertex A) ≠ τ) →
      ∀ ρ ∈ A, x.val.support ⊆ ρ → ρ.image (G ∘ vertex A) ∈ N.faces)
    (y : Realization (unionComplex N hGi)) :
    (∀ σ ∈ unionComplex N hGi, y.val.support ⊆ σ →
        σ ∈ A.toPreAbstractSimplicialComplex.map (labelA N hGi)) ∨
      ∀ σ ∈ unionComplex N hGi, y.val.support ⊆ σ →
        σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N) := by
  have hK {σ} (hσ : σ ∈ unionComplex N hGi) := mem_map_or_mem_map_of_mem_unionComplex hGi hσ
  by_cases hy : y.val.support ∈ A.toPreAbstractSimplicialComplex.map (labelA N hGi)
  · obtain ⟨x, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff (map_labelA_le hGi)).mpr hy
    by_cases hall : ∀ σ ∈ unionComplex N hGi,
        ((SimplicialMap.ofMapLE (labelA N hGi) (map_labelA_le hGi)).realizationMap x).val.support ⊆
          σ → σ ∈ A.toPreAbstractSimplicialComplex.map (labelA N hGi)
    · exact Or.inl hall
    right
    push Not at hall
    obtain ⟨σ, hσK, hxσ, hσA⟩ := hall
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp ((hK hσK).resolve_left hσA)
    rw [support_realizationMap_labelA] at hxσ
    have hτN := Geometry.SimplicialComplex.mem_vertexScheme_iff.mp hτ
    have hxN : x.val.support.image (G ∘ vertex A) ∈ N.faces := by
      refine N.down_closed hτN ?_ ((support_nonempty A x).image _)
      rw [← image_val_image_labelA hGi, ← image_val_image_labelN]
      exact Finset.image_subset_image hxσ
    -- `G x` is the comparison point of a point of `|N|` carried by `τ`.
    obtain ⟨z, hz⟩ := (mem_range_realizationMap_ofMapLE_iff (map_labelN_le hGi)).mpr <| by
      rw [support_realizationMap_labelA]
      exact image_labelA_mem_map_labelN hGi _ hxN
    have hzτ : z.val.support ⊆ τ := by
      rw [← Finset.image_subset_image_iff (labelN G N).injective,
        ← support_realizationMap_labelN hGi, hz, support_realizationMap_labelA]
      exact hxσ
    have hGτ : G x ∈ convexHull ℝ ((τ.map (Embedding.subtype (· ∈ N.vertices)) : Finset E) :
        Set E) := by
      rw [eq_realizationToAmbient_of_realizationMap_eq hGi hlin x z hz.symm]
      exact (Geometry.SimplicialComplex.realizationToAmbient_mem_convexHull_map_iff
        ⟨τ, hτ⟩ z).mpr hzτ
    have hnot (ρ : Finset α) (hρ : ρ ∈ A) :
        ρ.image (G ∘ vertex A) ≠ τ.map (Embedding.subtype (· ∈ N.vertices)) := fun he =>
      hσA ⟨ρ, hρ, Finset.image_injective Subtype.val_injective (by
        rw [image_val_image_labelA, image_val_image_labelN, he])⟩
    intro σ' hσ' hxσ'
    rcases hK hσ' with hσ'A | hσ'B
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ'A
      rw [support_realizationMap_labelA, Finset.image_subset_image_iff (labelA N hGi).injective]
        at hxσ'
      exact image_labelA_mem_map_labelN hGi ρ (hstar x _ hτN hGτ hnot ρ hρ hxσ')
    · exact hσ'B
  · refine Or.inr fun σ hσ hyσ => (hK hσ).resolve_left fun hσA => hy ?_
    exact ((A.toPreAbstractSimplicialComplex.map (labelA N hGi)).isRelLowerSet_faces hσA).2 hyσ
      (support_nonempty _ y)

/-- **Gluing an embedded complex and a polyhedron along common faces.** Let `G : |A| → E` be an
injective `Cⁿ` star immersion of a complex `A`, and `N` a geometric simplicial complex in `E`.
Label each vertex `a` of `A` by its image `G a`. Suppose that

* `G` is linear in barycentric coordinates at every point whose carrier is sent onto a face of
  `N`,
* every point which `G` sends into `|N|` has its carrier sent onto a face of `N`, and
* wherever `G` meets the closed simplex of a face of `N` which is not the image of a face of `A`,
  every face of `A` in the closed star of that point is sent onto a face of `N`.

Then the faces of `A` and of `N`, labelled by points of `E`, form a complex `K` on the vertex set
`G(vertices of A) ∪ vertices of N`, and `G` and the inclusion of `|N|` glue to an injective `Cⁿ`
star immersion `h : |K| → E` with image `G(|A|) ∪ |N|`. On the copies of `A` and of the vertex
scheme of `N` in `K`, `h` restricts to `G` and to the comparison map of `N`.

The third condition keeps `h` an immersion on stars: near a point of a face of `N` not coming
from `A`, all the simplices of `K` are rectilinear. -/
theorem exists_isStarImmersion_injective_range_eq_union (hG : IsStarImmersion n G)
    (hGi : Injective G)
    (hlin : ∀ x : Realization A, x.val.support.image (G ∘ vertex A) ∈ N.faces →
      G x = A.linearExtension (G ∘ vertex A) x)
    (hseam : ∀ x : Realization A, G x ∈ N.space →
      x.val.support.image (G ∘ vertex A) ∈ N.faces)
    (hstar : ∀ x : Realization A, ∀ τ ∈ N.faces, G x ∈ convexHull ℝ (τ : Set E) →
      (∀ ρ ∈ A, ρ.image (G ∘ vertex A) ≠ τ) →
      ∀ ρ ∈ A, x.val.support ⊆ ρ → ρ.image (G ∘ vertex A) ∈ N.faces) :
    ∃ (K : AbstractSimplicialComplex ↥(range (G ∘ vertex A) ∪ N.vertices))
      (fA : SimplicialMap A.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
      (fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
        K.toPreAbstractSimplicialComplex)
      (h : Realization K → E),
      (∀ a, (fA a : E) = G (vertex A a)) ∧ (∀ w, (fN w : E) = w) ∧
      (∀ σ ∈ K, σ ∈ A.toPreAbstractSimplicialComplex.map fA ∨
        σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) ∧
      IsStarImmersion n h ∧ Injective h ∧
      h ∘ fA.realizationMap = G ∧ h ∘ fN.realizationMap = N.realizationToAmbient ∧
      range h = range G ∪ N.space := by
  have hA := map_labelA_le (N := N) hGi
  have hB := map_labelN_le (N := N) hGi
  have hK {σ} (hσ : σ ∈ unionComplex N hGi) := mem_map_or_mem_map_of_mem_unionComplex hGi hσ
  have hAB (x : Realization A) (z : Realization N.vertexScheme) :
      (SimplicialMap.ofMapLE _ hA).realizationMap x =
          (SimplicialMap.ofMapLE _ hB).realizationMap z ↔ G x = N.realizationToAmbient z := by
    refine ⟨eq_realizationToAmbient_of_realizationMap_eq hGi hlin x z, fun he => ?_⟩
    have hs := hseam x (he ▸ Geometry.SimplicialComplex.realizationToAmbient_mem_space z)
    obtain ⟨z', hz'⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr <| by
      rw [support_realizationMap_labelA]
      exact image_labelA_mem_map_labelN hGi _ hs
    rw [← hz', Geometry.SimplicialComplex.realizationToAmbient_injective
      ((eq_realizationToAmbient_of_realizationMap_eq hGi hlin x z' hz'.symm).symm.trans he)]
  obtain ⟨h, hsi, hinj, hcA, hcB⟩ := exists_isStarMImmersion_injective_comp_realizationMap_eq hA hB
    (isStarMImmersion_modelWithCornersSelf_iff.mpr hG)
    (isStarMImmersion_modelWithCornersSelf_iff.mpr
      Geometry.SimplicialComplex.isStarImmersion_realizationToAmbient) hGi
    Geometry.SimplicialComplex.realizationToAmbient_injective hAB
    (star_subset_map_labelA_or_map_labelN hGi hlin hstar)
  rw [isStarMImmersion_modelWithCornersSelf_iff] at hsi
  refine ⟨unionComplex N hGi, SimplicialMap.ofMapLE _ hA, SimplicialMap.ofMapLE _ hB, h,
    fun a => by rw [SimplicialMap.coe_ofMapLE]; exact congrFun (val_comp_labelA hGi) a,
    fun w => by rw [SimplicialMap.coe_ofMapLE]; exact congrFun val_comp_labelN w,
    by simpa only [SimplicialMap.coe_ofMapLE] using fun _ => hK, hsi, hinj, hcA, hcB,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rcases hK (support_mem _ y) with hy | hy
    · obtain ⟨x, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hA).mpr hy
      exact Or.inl ⟨x, (congrFun hcA x).symm⟩
    · obtain ⟨z, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr hy
      rw [← Geometry.SimplicialComplex.range_realizationToAmbient]
      exact Or.inr ⟨z, (congrFun hcB z).symm⟩
  · rintro _ (⟨x, rfl⟩ | hp)
    · exact ⟨_, congrFun hcA x⟩
    · rw [← Geometry.SimplicialComplex.range_realizationToAmbient] at hp
      obtain ⟨z, rfl⟩ := hp
      exact ⟨_, congrFun hcB z⟩

end Polyhedron

end TauCeti
