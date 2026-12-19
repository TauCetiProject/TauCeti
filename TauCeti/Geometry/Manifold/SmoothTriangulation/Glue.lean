/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Geometric

/-!
# Gluing embedded complexes along common faces

In Whitehead's and Munkres' construction of a smooth triangulation of a manifold, an embedded
complex in a coordinate chart is first made rectilinear near a polyhedron of the chart, and fitted
together with it along a common subcomplex
(`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_space_eq_union`). This file supplies
the step after that: the embedded complex and the polyhedron together are again one embedded
complex, a single injective star immersion of one complex.

Star immersions (`TauCeti.IsStarImmersion`) are the embeddings of complexes used there: an
immersion on every closed simplex whose differential at every point is injective on the closed
star of that point. Being an immersion on every closed simplex is a condition on one simplex at a
time and glues freely; injectivity on stars does not. Two edges leaving a common vertex, embedded
in the plane as `t ↦ (t, t ^ 2)` and `t ↦ (t, -t ^ 2)`, are each star immersions and meet only at
the vertex, but the glued map is not a star immersion: its differential identifies the two edges.
The gluing theorems therefore ask that the closed star of every point lies in one of the pieces.

The general form glues two injective star immersions `GA : |A| → E` and `GB : |B| → E` defined on
two subcomplexes of a complex `K`, the relabellings of `A` and `B` along injective vertex maps,
which agree exactly on the common part. The polyhedral form constructs `K`: for an injective star
immersion `G : |A| → E` and a geometric simplicial complex `N` in `E`, labelling every vertex of
`A` by its image under `G`, the faces of `A` and of `N` form one complex on the labels, and `G`
together with the inclusion of `|N|` glues to an injective star immersion of it with image
`G(|A|) ∪ |N|`. The hypotheses are those left by fitting: `G` is linear on the faces it sends onto
faces of `N`, meets `|N|` only in them, and sends the whole closed star of any point where it meets
a face of `N` not coming from `A` onto faces of `N`.

## Main results

* `TauCeti.exists_isStarImmersion_injective_comp_realizationMap_eq`: two injective star
  immersions of subcomplexes covering a complex, agreeing exactly on their overlap, glue to an
  injective star immersion when every closed star lies in one of the subcomplexes.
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
  support_realizationMap)
open scoped Manifold ContDiff

namespace TauCeti

section Glue

variable {V α β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq V]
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
  funext x
  rw [← hG]
  simp only [comp_apply]
  congr 1
  apply Subtype.ext
  rw [SimplicialMap.realizationMap_val, faceInclusion_val, faceInclusion_val,
    SimplicialMap.coe_ofMapLE, ← StandardSimplex.map_val]
  exact (congrArg Subtype.val (StandardSimplex.map_comap (f := f) x)).symm

/-- The star condition of a star immersion holds on pairs of faces in the image of `A`. -/
private theorem eq_of_hasDerivWithinAt_image {h : Realization K → E} {G : Realization A → E}
    (hG : h ∘ (SimplicialMap.ofMapLE f hf).realizationMap = G) (hGs : IsStarImmersion n G)
    (ρ ρ' : Face A) (hρ : ρ.val.image f ∈ K) (hρ' : ρ'.val.image f ∈ K)
    (b x : StandardSimplex (ρ.val.image f)) (b' y : StandardSimplex (ρ'.val.image f)) (u : E)
    (hb : (b : V →₀ ℝ) = b')
    (hx : HasDerivWithinAt (IccExtend zero_le_one
      (h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩ ∘ StandardSimplex.lineMap b x)) u (Icc 0 1) 0)
    (hy : HasDerivWithinAt (IccExtend zero_le_one
      (h ∘ faceInclusion K ⟨ρ'.val.image f, hρ'⟩ ∘ StandardSimplex.lineMap b' y)) u (Icc 0 1) 0) :
    (x : V →₀ ℝ) = y := by
  have hseg {ρ : Face A} (hρ : ρ.val.image f ∈ K) (b x : StandardSimplex (ρ.val.image f)) :
      h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩ ∘ StandardSimplex.lineMap b x =
        G ∘ faceInclusion A ρ ∘ StandardSimplex.lineMap (StandardSimplex.comap (f := f) b)
          (StandardSimplex.comap (f := f) x) := funext fun t => by
    have := congrFun (comp_faceInclusion_image hf hG ρ hρ) (StandardSimplex.lineMap b x t)
    simpa only [comp_apply, StandardSimplex.comap_lineMap] using this
  rw [hseg] at hx
  rw [hseg] at hy
  have hc := (isStarImmersion_iff.mp hGs).2 ρ ρ' _ _ _ _ u (by ext a; simp [hb]) hx hy
  rw [← StandardSimplex.map_comap (f := f) x, ← StandardSimplex.map_comap (f := f) y,
    StandardSimplex.map_val, StandardSimplex.map_val, hc]

/-- On every face of `K` in the image of `A`, a map `h` restricting to an immersion `G` of every
closed simplex of `A` is an immersion of the closed simplex. -/
private theorem isSimplexImmersion_image {h : Realization K → E} {G : Realization A → E}
    (hG : h ∘ (SimplicialMap.ofMapLE f hf).realizationMap = G) (hGs : IsStarImmersion n G)
    (ρ : Face A) (hρ : ρ.val.image f ∈ K) :
    IsSimplexImmersion 𝓘(ℝ, E) n (h ∘ faceInclusion K ⟨ρ.val.image f, hρ⟩) := by
  rw [comp_faceInclusion_image hf hG ρ hρ, ← comp_assoc]
  exact (hGs.isSimplexImmersion ρ).comp_comap

omit hf

/-- **Gluing two embedded complexes along common faces.** Let `K` be a complex whose faces are
the faces of two subcomplexes, the relabellings of complexes `A` and `B` along injective vertex
maps `fA` and `fB`. Let `GA : |A| → E` and `GB : |B| → E` be injective `Cⁿ` star immersions which
agree exactly on the common part: a point of `|A|` and a point of `|B|` have the same image in
`|K|` if and only if they have the same image in `E`. Suppose that the closed star of every point
of `|K|` lies in one of the two subcomplexes. Then `GA` and `GB` glue to an injective `Cⁿ` star
immersion of `|K|`.

The hypothesis on stars is needed: two edges sharing a vertex, each embedded by a star immersion
of its own, can be tangent at that vertex. -/
theorem exists_isStarImmersion_injective_comp_realizationMap_eq {fA : α ↪ V} {fB : β ↪ V}
    (hA : A.toPreAbstractSimplicialComplex.map fA ≤ K.toPreAbstractSimplicialComplex)
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hK : ∀ σ ∈ K, σ ∈ A.toPreAbstractSimplicialComplex.map fA ∨
      σ ∈ B.toPreAbstractSimplicialComplex.map fB)
    {GA : Realization A → E} {GB : Realization B → E}
    (hGA : IsStarImmersion n GA) (hGB : IsStarImmersion n GB)
    (hGAi : Injective GA) (hGBi : Injective GB)
    (hAB : ∀ x z, (SimplicialMap.ofMapLE fA hA).realizationMap x =
      (SimplicialMap.ofMapLE fB hB).realizationMap z ↔ GA x = GB z)
    (hstar : ∀ y : Realization K,
      (∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ A.toPreAbstractSimplicialComplex.map fA) ∨
        ∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ B.toPreAbstractSimplicialComplex.map fB) :
    ∃ h : Realization K → E, IsStarImmersion n h ∧ Injective h ∧
      h ∘ (SimplicialMap.ofMapLE fA hA).realizationMap = GA ∧
      h ∘ (SimplicialMap.ofMapLE fB hB).realizationMap = GB := by
  classical
  set iA := (SimplicialMap.ofMapLE fA hA).realizationMap
  set iB := (SimplicialMap.ofMapLE fB hB).realizationMap
  have hiA : Injective iA := (SimplicialMap.realizationMap_injective_iff _).mpr <| by
    rw [SimplicialMap.coe_ofMapLE]
    exact fA.injective
  have hiB : Injective iB := (SimplicialMap.realizationMap_injective_iff _).mpr <| by
    rw [SimplicialMap.coe_ofMapLE]
    exact fB.injective
  have hcov (y : Realization K) : y ∈ range iA ∨ y ∈ range iB :=
    (hK _ (support_mem K y)).imp (mem_range_realizationMap_ofMapLE_iff hA).mpr
      (mem_range_realizationMap_ofMapLE_iff hB).mpr
  -- Read a point of `|K|` in `|B|` when it comes from there, and in `|A|` otherwise.
  let h : Realization K → E := fun y =>
    if hy : y ∈ range iB then GB hy.choose else if hy' : y ∈ range iA then GA hy'.choose else 0
  have hhB (z : Realization B) : h (iB z) = GB z := by
    have hz : iB z ∈ range iB := mem_range_self z
    simp only [h, hz, ↓reduceDIte]
    exact congrArg GB (hiB hz.choose_spec)
  have hhA (x : Realization A) : h (iA x) = GA x := by
    by_cases hx : iA x ∈ range iB
    · obtain ⟨z, hz⟩ := hx
      rw [← hz, hhB]
      exact ((hAB x z).mp hz.symm).symm
    · have hx' : iA x ∈ range iA := mem_range_self x
      simp only [h, hx, hx', ↓reduceDIte]
      exact congrArg GA (hiA hx'.choose_spec)
  have hcA : h ∘ iA = GA := funext hhA
  have hcB : h ∘ iB = GB := funext hhB
  refine ⟨h, isStarImmersion_iff.mpr ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩,
    fun y₁ y₂ he => ?_, hcA, hcB⟩
  · obtain ⟨σ, hσ⟩ := σ
    rcases hK σ hσ with hσA | hσB
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσA
      exact isSimplexImmersion_image hA hcA hGA ⟨ρ, hρ⟩ hσ
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσB
      exact isSimplexImmersion_image hB hcB hGB ⟨ρ, hρ⟩ hσ
  · -- The closed star of the common point lies in one of the two subcomplexes.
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
      exact eq_of_hasDerivWithinAt_image hB hcB hGB ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ hσ hτ b x b' y u
        hb hx hy
  · rcases hcov y₁ with ⟨x₁, rfl⟩ | ⟨z₁, rfl⟩ <;> rcases hcov y₂ with ⟨x₂, rfl⟩ | ⟨z₂, rfl⟩
    · rw [hhA, hhA] at he
      rw [hGAi he]
    · rw [hhA, hhB] at he
      exact (hAB x₁ z₂).mpr he
    · rw [hhB, hhA] at he
      exact ((hAB x₂ z₁).mpr he.symm).symm
    · rw [hhB, hhB] at he
      rw [hGBi he]

end Glue

section Polyhedron

attribute [local instance] Classical.decEq

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
  {A : AbstractSimplicialComplex α} {G : Realization A → E} {N : Geometry.SimplicialComplex ℝ E}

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
  set γ := G ∘ vertex A
  have hγ : Injective γ := hGi.comp (vertex_injective A)
  let fA : α ↪ ↥(range γ ∪ N.vertices) :=
    ⟨fun a => ⟨γ a, Or.inl ⟨a, rfl⟩⟩, fun a b hab => hγ (congrArg Subtype.val hab)⟩
  let fN : N.vertices ↪ ↥(range γ ∪ N.vertices) :=
    ⟨fun w => ⟨w.val, Or.inr w.property⟩, fun w w' hw => by
      have := congrArg Subtype.val hw
      exact Subtype.ext this⟩
  -- The complex of the faces of `A` and of `N`, labelled by points of `E`.
  let K : AbstractSimplicialComplex ↥(range γ ∪ N.vertices) :=
    PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
      (A.toPreAbstractSimplicialComplex.map fA ⊔
        N.vertexScheme.toPreAbstractSimplicialComplex.map fN) (by
        rintro ⟨w, ⟨a, rfl⟩ | hw⟩
        · exact Or.inl ⟨{a}, A.singleton_mem a, Finset.image_singleton fA a⟩
        · exact Or.inr ⟨{⟨w, hw⟩}, N.vertexScheme.singleton_mem _,
            Finset.image_singleton fN ⟨w, hw⟩⟩)
  have hA : A.toPreAbstractSimplicialComplex.map fA ≤ K.toPreAbstractSimplicialComplex :=
    le_sup_left
  have hB : N.vertexScheme.toPreAbstractSimplicialComplex.map fN ≤
      K.toPreAbstractSimplicialComplex :=
    le_sup_right
  have hK : ∀ σ ∈ K, σ ∈ A.toPreAbstractSimplicialComplex.map fA ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN := fun _ hσ => hσ
  set iA := (SimplicialMap.ofMapLE fA hA).realizationMap
  set iB := (SimplicialMap.ofMapLE fN hB).realizationMap
  -- Labels of the images of vertex sets.
  have hvalA (s : Finset α) : (s.image fA).image Subtype.val = s.image γ := by
    rw [Finset.image_image]
    rfl
  have hvalN (t : Finset N.vertices) :
      (t.image fN).image Subtype.val = t.map (Embedding.subtype (· ∈ N.vertices)) := by
    rw [Finset.image_image, Finset.map_eq_image]
    rfl
  have hconv (s : Finset α) (hs : s.image γ ∈ N.faces) :
      s.image fA ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN := by
    obtain ⟨τ, hτ, hτs⟩ := Geometry.SimplicialComplex.mem_faces_iff_exists_mem_vertexScheme.mp hs
    refine ⟨τ, hτ, Finset.image_injective Subtype.val_injective ?_⟩
    rw [hvalN, hvalA, hτs]
  -- On both parts, `h` will be the linear extension of the labels where that is linear.
  have hlinA (x : Realization A) :
      K.linearExtension Subtype.val (iA x) = A.linearExtension γ x := by
    rw [linearExtension_realizationMap, SimplicialMap.coe_ofMapLE]
    rfl
  have hlinN (z : Realization N.vertexScheme) :
      K.linearExtension Subtype.val (iB z) = N.realizationToAmbient z := by
    rw [linearExtension_realizationMap, SimplicialMap.coe_ofMapLE, linearExtension_apply,
      Geometry.SimplicialComplex.realizationToAmbient_apply]
    rfl
  have hsuppA (x : Realization A) : (iA x).val.support = x.val.support.image fA := by
    rw [support_realizationMap, SimplicialMap.coe_ofMapLE]
  have hsuppN (z : Realization N.vertexScheme) :
      (iB z).val.support = z.val.support.image fN := by
    rw [support_realizationMap, SimplicialMap.coe_ofMapLE]
  have hfwd (x : Realization A) (z : Realization N.vertexScheme) (hxz : iA x = iB z) :
      G x = N.realizationToAmbient z := by
    have hs : x.val.support.image γ ∈ N.faces := by
      have := congrArg (fun y : Realization K => y.val.support.image Subtype.val) hxz
      simp only [hsuppA, hsuppN, hvalA, hvalN] at this
      rw [this]
      exact Geometry.SimplicialComplex.mem_vertexScheme_iff.mp (support_mem _ z)
    rw [hlin x hs, ← hlinA, hxz, hlinN]
  have hAB (x : Realization A) (z : Realization N.vertexScheme) :
      iA x = iB z ↔ G x = N.realizationToAmbient z := by
    refine ⟨hfwd x z, fun he => ?_⟩
    have hs := hseam x (he ▸ Geometry.SimplicialComplex.realizationToAmbient_mem_space z)
    obtain ⟨z', hz'⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr <| by
      rw [hsuppA]
      exact hconv _ hs
    rw [← hz', Geometry.SimplicialComplex.realizationToAmbient_injective
      ((hfwd x z' hz'.symm).symm.trans he)]
  -- The closed star of every point of `|K|` lies in one of the two parts.
  have hst (y : Realization K) :
      (∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ A.toPreAbstractSimplicialComplex.map fA) ∨
        ∀ σ ∈ K, y.val.support ⊆ σ → σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN := by
    by_cases hy : y.val.support ∈ A.toPreAbstractSimplicialComplex.map fA
    · obtain ⟨x, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hA).mpr hy
      by_cases hall : ∀ σ ∈ K, (iA x).val.support ⊆ σ → σ ∈ A.toPreAbstractSimplicialComplex.map fA
      · exact Or.inl hall
      right
      push Not at hall
      obtain ⟨σ, hσK, hxσ, hσA⟩ := hall
      obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp ((hK σ hσK).resolve_left hσA)
      rw [hsuppA] at hxσ
      have hτN := Geometry.SimplicialComplex.mem_vertexScheme_iff.mp hτ
      have hxN : x.val.support.image γ ∈ N.faces := by
        refine N.down_closed hτN ?_ ((support_nonempty A x).image _)
        rw [← hvalA, ← hvalN]
        exact Finset.image_subset_image hxσ
      -- `G x` is the comparison point of a point of `|N|` carried by `τ`.
      obtain ⟨z, hz⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr <| by
        rw [hsuppA]
        exact hconv _ hxN
      have hzτ : z.val.support ⊆ τ := by
        rw [← Finset.image_subset_image_iff fN.injective, ← hsuppN, hz, hsuppA]
        exact hxσ
      have hGτ : G x ∈ convexHull ℝ ((τ.map (Embedding.subtype (· ∈ N.vertices)) : Finset E) :
          Set E) := by
        rw [hfwd x z hz.symm]
        exact (Geometry.SimplicialComplex.realizationToAmbient_mem_convexHull_map_iff
          ⟨τ, hτ⟩ z).mpr hzτ
      have hnot (ρ : Finset α) (hρ : ρ ∈ A) :
          ρ.image γ ≠ τ.map (Embedding.subtype (· ∈ N.vertices)) := fun he =>
        hσA ⟨ρ, hρ, Finset.image_injective Subtype.val_injective (by rw [hvalA, hvalN, he])⟩
      intro σ' hσ' hxσ'
      rcases hK σ' hσ' with hσ'A | hσ'B
      · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ'A
        rw [hsuppA, Finset.image_subset_image_iff fA.injective] at hxσ'
        exact hconv ρ (hstar x _ hτN hGτ hnot ρ hρ hxσ')
      · exact hσ'B
    · refine Or.inr fun σ hσ hyσ => (hK σ hσ).resolve_left fun hσA => hy ?_
      exact ((A.toPreAbstractSimplicialComplex.map fA).isRelLowerSet_faces hσA).2 hyσ
        (support_nonempty K y)
  obtain ⟨h, hsi, hinj, hcA, hcB⟩ := exists_isStarImmersion_injective_comp_realizationMap_eq hA hB
    hK hG Geometry.SimplicialComplex.isStarImmersion_realizationToAmbient hGi
    Geometry.SimplicialComplex.realizationToAmbient_injective hAB hst
  refine ⟨K, SimplicialMap.ofMapLE fA hA, SimplicialMap.ofMapLE fN hB, h,
    fun a => by rw [SimplicialMap.coe_ofMapLE]; rfl,
    fun w => by rw [SimplicialMap.coe_ofMapLE]; rfl,
    by simpa only [SimplicialMap.coe_ofMapLE] using hK, hsi, hinj, hcA, hcB, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rcases hK _ (support_mem K y) with hy | hy
    · obtain ⟨x, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hA).mpr hy
      exact Or.inl ⟨x, (congrFun hcA x).symm⟩
    · obtain ⟨z, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr hy
      rw [← Geometry.SimplicialComplex.range_realizationToAmbient]
      exact Or.inr ⟨z, (congrFun hcB z).symm⟩
  · rintro _ (⟨x, rfl⟩ | hp)
    · exact ⟨iA x, congrFun hcA x⟩
    · rw [← Geometry.SimplicialComplex.range_realizationToAmbient] at hp
      obtain ⟨z, rfl⟩ := hp
      exact ⟨iB z, congrFun hcB z⟩

end Polyhedron

end TauCeti
