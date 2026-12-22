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
embedded complex, a single injective star immersion of one complex. It also supplies the patching
which carries a change made inside one chart back to the whole embedded complex, after the part of
the complex over that chart has been modified there.

Injective star immersions represent the embedded complexes used here. A star immersion
(`TauCeti.IsStarImmersion`) is an immersion on every closed simplex whose differential at every
point is injective on the closed star of that point; global injectivity is a separate requirement.
Being an immersion on every closed simplex is a condition on one simplex at a
time and glues freely; injectivity on stars does not. Two edges leaving a common vertex, embedded
in the plane as `t ↦ (t, t ^ 2)` and `t ↦ (t, -t ^ 2)`, are each star immersions and meet only at
the vertex, but the glued map is not a star immersion: its differential identifies the two edges.
The two-piece and polyhedral gluing theorems therefore ask that the closed star of every point lies
in one of the pieces. The patching theorem
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_realizationMap_eq` replaces this condition
by agreement of the two maps near every closed simplex that does not come from the relabelled
complex.

The general form glues two injective star immersions `GA : |A| → M` and `GB : |B| → M` into a
manifold (`TauCeti.IsStarMImmersion`), defined on two subcomplexes of a complex `K`, the
relabellings of `A` and `B` along injective vertex maps, which agree exactly on the common part.
The form along a common subcomplex constructs `K`: two injective star immersions `GA : |A| → M`
and `GB : |B| → M` which agree on a complex `C` mapped into both, full in `A`, and meet only on its
image, glue to an injective star immersion of the complex of the faces of `A` and of `B`, labelled
by their images in `M`. The hypothesis on stars asks that every face of `A` through a point where
`GA` meets a face of `B` not coming from `C` comes from `C`.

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
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_realizationMap_eq`: a star immersion of
  a complex relabelled into `K`, which agrees with a star immersion of `K` near the closed
  simplices of `K` not coming from it, patches with it into one star immersion of `K`.
* `TauCeti.exists_isStarImmersion_injective_range_eq_union`: an injective star immersion and a
  geometric complex meeting it along faces on which it is linear glue to an injective star
  immersion of one complex, with image the union of the two.
* `TauCeti.exists_isStarMImmersion_injective_range_eq_union`: two injective star immersions into
  a manifold which agree on a common subcomplex, full in the first, and meet only there glue to an
  injective star immersion of one complex labelled by points of the manifold, with image the union
  of the two, when the closed stars of the points where they meet are compatible.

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
  realizationMap_ofMapLE_injective support_realizationMap
  realizationMap_ofMapLE_faceInclusion_comap)
open scoped Manifold ContDiff Topology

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
  rw [← hG]
  funext x
  exact congrArg h (realizationMap_ofMapLE_faceInclusion_comap hf ρ.property x).symm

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


/-- Along a segment of a closed simplex leaving `b`, the derivative from the right at `0` of a map
read in any fixed coordinates depends only on the germ of the map at `b`. -/
private theorem hasDerivWithinAt_IccExtend_lineMap_congr {σ : Finset α} {X : Type*}
    {G G' : StandardSimplex σ → X} {b : StandardSimplex σ} (hGG : G =ᶠ[𝓝 b] G') (c : X → E)
    (x : StandardSimplex σ) {u : E}
    (hd : HasDerivWithinAt (IccExtend zero_le_one (c ∘ G ∘ StandardSimplex.lineMap b x)) u
      (Icc 0 1) 0) :
    HasDerivWithinAt (IccExtend zero_le_one (c ∘ G' ∘ StandardSimplex.lineMap b x)) u
      (Icc 0 1) 0 := by
  have h0 : StandardSimplex.lineMap b x (projIcc 0 1 zero_le_one 0) = b := by
    rw [projIcc_left]
    exact StandardSimplex.lineMap_zero b x
  have ht : Filter.Tendsto (StandardSimplex.lineMap b x ∘ projIcc 0 1 zero_le_one) (𝓝 0)
      (𝓝 b) := by
    have := ((StandardSimplex.continuous_lineMap b x).comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).tendsto 0
    rwa [comp_apply, h0] at this
  have heq : IccExtend zero_le_one (c ∘ G' ∘ StandardSimplex.lineMap b x) =ᶠ[𝓝[Icc 0 1] 0]
      IccExtend zero_le_one (c ∘ G ∘ StandardSimplex.lineMap b x) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hGG.comp_tendsto ht] with t ht
    simp only [IccExtend, comp_apply] at ht ⊢
    rw [ht]
  exact hd.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin (left_mem_Icc.mpr zero_le_one))

/-- **Patching a star immersion along a relabelled complex.** Let `F₀ : |K| → M` be a `Cⁿ` star
immersion, let `A` be a complex relabelled into `K` along an injective vertex map `fA`, inducing
`j : |A| → |K|` on realizations, and let `G : |A| → M` be a `Cⁿ` star immersion. Suppose that `G`
agrees with `F₀ ∘ j` near every point of `|A|` which `j` sends into a closed simplex of `K` that is
not the image of a face of `A`. Then the map equal to `G` on the image of `j`, and to `F₀`
elsewhere, is a `Cⁿ` star immersion of `K`.

Unlike `TauCeti.exists_isStarMImmersion_injective_comp_realizationMap_eq`, no closed star needs
to lie in one piece: local agreement near the frontier of the image of `j` replaces it. This is how
a modification of an embedded complex made on the part of it lying in one coordinate chart is
carried back to the whole complex. -/
theorem IsStarMImmersion.exists_isStarMImmersion_comp_realizationMap_eq {fA : α ↪ V}
    (hA : A.toPreAbstractSimplicialComplex.map fA ≤ K.toPreAbstractSimplicialComplex)
    {F₀ : Realization K → M} (hF₀ : IsStarMImmersion I n F₀) {G : Realization A → M}
    (hG : IsStarMImmersion I n G)
    (hloc : ∀ y : Realization A, (∃ σ : Face K, σ.val ∉ A.toPreAbstractSimplicialComplex.map fA ∧
      (SimplicialMap.ofMapLE fA hA).realizationMap y ∈ range (faceInclusion K σ)) →
      G =ᶠ[𝓝 y] F₀ ∘ (SimplicialMap.ofMapLE fA hA).realizationMap) :
    ∃ h : Realization K → M, IsStarMImmersion I n h ∧
      h ∘ (SimplicialMap.ofMapLE fA hA).realizationMap = G ∧
      ∀ y ∉ range (SimplicialMap.ofMapLE fA hA).realizationMap, h y = F₀ y := by
  classical
  set j := (SimplicialMap.ofMapLE fA hA).realizationMap
  have hj : Injective j := realizationMap_ofMapLE_injective fA.injective hA
  set h := extend j G F₀ with hh
  have hhj : h ∘ j = G := funext fun y => hj.extend_apply G F₀ y
  refine ⟨h, ?_, hhj, fun y hy => extend_apply' G F₀ y fun ⟨x, hx⟩ => hy ⟨x, hx⟩⟩
  -- On a closed simplex not coming from `A`, the map `h` is `F₀`.
  have hout (σ : Face K) (hσ : σ.val ∉ A.toPreAbstractSimplicialComplex.map fA)
      (z : StandardSimplex σ.val) : h (faceInclusion K σ z) = F₀ (faceInclusion K σ z) := by
    by_cases hz : ∃ y, j y = faceInclusion K σ z
    · obtain ⟨y, hy⟩ := hz
      rw [← hy, hh, hj.extend_apply]
      exact (hloc y ⟨σ, hσ, z, hy.symm⟩).eq_of_nhds
    · exact extend_apply' G F₀ _ hz
  -- Near a point lying in a closed simplex not coming from `A`, the map `h` is `F₀` on every
  -- closed simplex through that point.
  have hnear (σ : Face K) (b : StandardSimplex σ.val)
      (hC : ∃ σ' : Face K, σ'.val ∉ A.toPreAbstractSimplicialComplex.map fA ∧
        faceInclusion K σ b ∈ range (faceInclusion K σ')) :
      h ∘ faceInclusion K σ =ᶠ[𝓝 b] F₀ ∘ faceInclusion K σ := by
    by_cases hσ : σ.val ∈ A.toPreAbstractSimplicialComplex.map fA
    · obtain ⟨σv, hσK⟩ := σ
      obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ
      have hc : Continuous (faceInclusion A ⟨ρ, hρ⟩ ∘ fun z => StandardSimplex.comap (f := fA) z) :=
        (continuous_faceInclusion A _).comp (StandardSimplex.continuous_comap fA)
      have hjb := realizationMap_ofMapLE_faceInclusion_comap hA hρ b
      rw [comp_faceInclusion_image hA hhj ⟨ρ, hρ⟩ hσK,
        comp_faceInclusion_image hA (rfl : F₀ ∘ j = F₀ ∘ j) ⟨ρ, hρ⟩ hσK]
      exact (hloc _ (hjb ▸ hC)).comp_tendsto (hc.tendsto b)
    · exact Filter.Eventually.of_forall (hout σ hσ)
  refine isStarMImmersion_iff.mpr ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩
  · by_cases hσ : σ.val ∈ A.toPreAbstractSimplicialComplex.map fA
    · obtain ⟨σv, hσK⟩ := σ
      obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ
      exact isSimplexImmersion_image hA hhj hG ⟨ρ, hρ⟩ hσK
    · rw [show h ∘ faceInclusion K σ = F₀ ∘ faceInclusion K σ from funext (hout σ hσ)]
      exact hF₀.isSimplexImmersion σ
  · have hbb : faceInclusion K τ b' = faceInclusion K σ b :=
      Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hb])
    by_cases hC : ∃ σ' : Face K, σ'.val ∉ A.toPreAbstractSimplicialComplex.map fA ∧
        faceInclusion K σ b ∈ range (faceInclusion K σ')
    · -- Near the common point both segments are read on `F₀`.
      have hσ := hnear σ b hC
      have hτ := hnear τ b' (hbb ▸ hC)
      have hhb : h (faceInclusion K σ b) = F₀ (faceInclusion K σ b) := hσ.eq_of_nhds
      rw [hhb] at hx hy
      exact (isStarMImmersion_iff.mp hF₀).2 σ τ b x b' y u hb
        (hasDerivWithinAt_IccExtend_lineMap_congr hσ _ x hx)
        (hasDerivWithinAt_IccExtend_lineMap_congr hτ _ y hy)
    · -- Otherwise both closed simplices come from `A`, and the segments are read on `G`.
      push Not at hC
      have hσ : σ.val ∈ A.toPreAbstractSimplicialComplex.map fA := by
        by_contra hσ
        exact hC σ hσ ⟨b, rfl⟩
      have hτ : τ.val ∈ A.toPreAbstractSimplicialComplex.map fA := by
        by_contra hτ
        exact hC τ hτ ⟨b', hbb⟩
      obtain ⟨σv, hσK⟩ := σ
      obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ
      obtain ⟨τv, hτK⟩ := τ
      obtain ⟨ρ', hρ', rfl⟩ := mem_map_iff.mp hτ
      exact eq_of_hasDerivWithinAt_image hA hhj hG ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ hσK hτK b x b' y u hb hx hy

end Glue

section Union

variable {α β V : Type*} [DecidableEq V] (A : AbstractSimplicialComplex α)
  (B : AbstractSimplicialComplex β) {eA : α ↪ V} {eB : β ↪ V}

variable (eA eB) in
/-- The complex on `V` of the faces of `A` and of `B`, relabelled along embeddings `eA` and `eB`
whose ranges cover `V`. -/
private def unionComplexOf (hcover : ∀ v, v ∈ range eA ∨ v ∈ range eB) :
    AbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
    (A.toPreAbstractSimplicialComplex.map eA ⊔ B.toPreAbstractSimplicialComplex.map eB) (by
      intro v
      rcases hcover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨{a}, A.singleton_mem a, Finset.image_singleton eA a⟩
      · exact Or.inr ⟨{b}, B.singleton_mem b, Finset.image_singleton eB b⟩)

/-- The faces of `A`, relabelled along `eA`, are faces of the union complex. This is
`le_sup_left` by definition: `toAbstractSimplicialComplex` preserves the underlying precomplex. -/
private theorem map_le_unionComplexOf_left (hcover : ∀ v, v ∈ range eA ∨ v ∈ range eB) :
    A.toPreAbstractSimplicialComplex.map eA ≤
      (unionComplexOf A B eA eB hcover).toPreAbstractSimplicialComplex :=
  le_sup_left

/-- The faces of `B`, relabelled along `eB`, are faces of the union complex. This is
`le_sup_right` by definition: `toAbstractSimplicialComplex` preserves the underlying
precomplex. -/
private theorem map_le_unionComplexOf_right (hcover : ∀ v, v ∈ range eA ∨ v ∈ range eB) :
    B.toPreAbstractSimplicialComplex.map eB ≤
      (unionComplexOf A B eA eB hcover).toPreAbstractSimplicialComplex :=
  le_sup_right

variable {A B} in
/-- Every face of the union complex comes from `A` or from `B`. This holds by definition:
`toAbstractSimplicialComplex` preserves faces, and the supremum takes their set union. -/
private theorem mem_map_or_mem_map_of_mem_unionComplexOf
    {hcover : ∀ v, v ∈ range eA ∨ v ∈ range eB} {σ} (hσ : σ ∈ unionComplexOf A B eA eB hcover) :
    σ ∈ A.toPreAbstractSimplicialComplex.map eA ∨ σ ∈ B.toPreAbstractSimplicialComplex.map eB :=
  hσ

end Union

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
  unionComplexOf A N.vertexScheme (labelA N hGi) (labelN G N) fun ⟨w, hw⟩ =>
    hw.imp (fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩) fun hw => ⟨⟨w, hw⟩, rfl⟩

/-- The faces of `A`, labelled by `G`, are faces of the union complex. -/
private theorem map_labelA_le (hGi : Injective G) :
    A.toPreAbstractSimplicialComplex.map (labelA N hGi) ≤
      (unionComplex N hGi).toPreAbstractSimplicialComplex :=
  map_le_unionComplexOf_left _ _ _

/-- The faces of `N` are faces of the union complex. -/
private theorem map_labelN_le (hGi : Injective G) :
    N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N) ≤
      (unionComplex N hGi).toPreAbstractSimplicialComplex :=
  map_le_unionComplexOf_right _ _ _

/-- Every face of the union complex comes from `A` or from `N`. -/
private theorem mem_map_or_mem_map_of_mem_unionComplex (hGi : Injective G) {σ}
    (hσ : σ ∈ unionComplex N hGi) :
    σ ∈ A.toPreAbstractSimplicialComplex.map (labelA N hGi) ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map (labelN G N) :=
  mem_map_or_mem_map_of_mem_unionComplexOf hσ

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

section Common

attribute [local instance] Classical.decEq

variable {α β γ M : Type*} {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
  {C : AbstractSimplicialComplex γ} {GA : Realization A → M} {GB : Realization B → M}

variable (GB) in
/-- The label of a vertex of `A`: its image under `GA`. -/
private def labelL (hGAi : Injective GA) :
    α ↪ ↥(range (GA ∘ vertex A) ∪ range (GB ∘ vertex B)) :=
  ⟨fun a => ⟨GA (vertex A a), Or.inl ⟨a, rfl⟩⟩, fun _ _ h =>
    vertex_injective A (hGAi (congrArg Subtype.val h))⟩

variable (GA) in
/-- The label of a vertex of `B`: its image under `GB`. -/
private def labelR (hGBi : Injective GB) :
    β ↪ ↥(range (GA ∘ vertex A) ∪ range (GB ∘ vertex B)) :=
  ⟨fun b => ⟨GB (vertex B b), Or.inr ⟨b, rfl⟩⟩, fun _ _ h =>
    vertex_injective B (hGBi (congrArg Subtype.val h))⟩

/-- The label of a vertex of `A` is its image under `GA`. -/
private theorem coe_labelL (hGAi : Injective GA) (a : α) :
    (labelL GB hGAi a : M) = GA (vertex A a) :=
  rfl

/-- The label of a vertex of `B` is its image under `GB`. -/
private theorem coe_labelR (hGBi : Injective GB) (b : β) :
    (labelR GA hGBi b : M) = GB (vertex B b) :=
  rfl

/-- The complex of the faces of `A` and of `B`, labelled by their images in `M`. -/
private def labelUnion (hGAi : Injective GA) (hGBi : Injective GB) :
    AbstractSimplicialComplex ↥(range (GA ∘ vertex A) ∪ range (GB ∘ vertex B)) :=
  unionComplexOf A B (labelL GB hGAi) (labelR GA hGBi) fun ⟨_, hw⟩ =>
    hw.imp (fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩) fun ⟨b, hb⟩ => ⟨b, Subtype.ext hb⟩

/-- The faces of `A`, labelled by `GA`, are faces of the union complex. -/
private theorem map_labelL_le (hGAi : Injective GA) (hGBi : Injective GB) :
    A.toPreAbstractSimplicialComplex.map (labelL GB hGAi) ≤
      (labelUnion hGAi hGBi).toPreAbstractSimplicialComplex :=
  map_le_unionComplexOf_left _ _ _

/-- The faces of `B`, labelled by `GB`, are faces of the union complex. -/
private theorem map_labelR_le (hGAi : Injective GA) (hGBi : Injective GB) :
    B.toPreAbstractSimplicialComplex.map (labelR GA hGBi) ≤
      (labelUnion hGAi hGBi).toPreAbstractSimplicialComplex :=
  map_le_unionComplexOf_right _ _ _

/-- Every face of the union complex comes from `A` or from `B`. -/
private theorem mem_map_or_mem_map_of_mem_labelUnion {hGAi : Injective GA}
    {hGBi : Injective GB} {σ} (hσ : σ ∈ labelUnion hGAi hGBi) :
    σ ∈ A.toPreAbstractSimplicialComplex.map (labelL GB hGAi) ∨
      σ ∈ B.toPreAbstractSimplicialComplex.map (labelR GA hGBi) :=
  mem_map_or_mem_map_of_mem_unionComplexOf hσ

variable [DecidableEq α] [DecidableEq β]

variable {cA : γ ↪ α}
  (hcA : C.toPreAbstractSimplicialComplex.map cA ≤ A.toPreAbstractSimplicialComplex)
  {cB : SimplicialMap C.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex}
  (hcomp : GA ∘ (SimplicialMap.ofMapLE cA hcA).realizationMap = GB ∘ cB.realizationMap)

include hcomp in
/-- Through the common complex `C`, the labels of `A` and of `B` agree. -/
private theorem labelL_comp_eq (hGAi : Injective GA) (hGBi : Injective GB) :
    (labelL GB hGAi : α → _) ∘ cA = labelR GA hGBi ∘ cB := funext fun c => by
  refine Subtype.ext ?_
  have := congrFun hcomp (vertex C c)
  rw [comp_apply, comp_apply, SimplicialMap.realizationMap_vertex,
    SimplicialMap.realizationMap_vertex, SimplicialMap.coe_ofMapLE] at this
  rw [comp_apply, comp_apply, coe_labelL, coe_labelR, this]

include hcomp in
/-- Through the common complex `C`, the labels of `A` and of `B` agree on realizations. -/
private theorem realizationMap_labelL_realizationMap_eq (hGAi : Injective GA)
    (hGBi : Injective GB) (x : Realization C) :
    (SimplicialMap.ofMapLE _ (map_labelL_le hGAi hGBi)).realizationMap
        ((SimplicialMap.ofMapLE cA hcA).realizationMap x) =
      (SimplicialMap.ofMapLE _ (map_labelR_le hGAi hGBi)).realizationMap
        (cB.realizationMap x) := by
  refine Subtype.ext ?_
  simp only [SimplicialMap.realizationMap_val, SimplicialMap.coe_ofMapLE, ← Finsupp.mapDomain_comp,
    labelL_comp_eq hcA hcomp hGAi hGBi]

include hcomp in
/-- A face of `C`, labelled through `B`, is a face of `A` labelled through `GA`. -/
private theorem image_image_labelR_mem (hGAi : Injective GA) (hGBi : Injective GB) {ρ : Finset γ}
    (hρ : ρ ∈ C) :
    (ρ.image cB).image (labelR GA hGBi) ∈
      A.toPreAbstractSimplicialComplex.map (labelL GB hGAi) := by
  refine ⟨ρ.image cA, hcA ⟨ρ, hρ, rfl⟩, ?_⟩
  dsimp only
  rw [Finset.image_image, Finset.image_image, labelL_comp_eq hcA hcomp hGAi hGBi]

include hcomp in
/-- The two copies of `|A|` and `|B|` in the union complex meet exactly where `GA` and `GB`
agree, when `C` is full in `A` and `GA` meets `GB` only on the copy of `|C|`. -/
private theorem realizationMap_eq_iff (hGAi : Injective GA) (hGBi : Injective GB)
    (hover : ∀ x z, GA x = GB z → x ∈ range (SimplicialMap.ofMapLE cA hcA).realizationMap)
    (hfull : ∀ ρ ∈ A, (ρ : Set α) ⊆ range cA → ρ ∈ C.toPreAbstractSimplicialComplex.map cA)
    (x : Realization A) (z : Realization B) :
    (SimplicialMap.ofMapLE _ (map_labelL_le hGAi hGBi)).realizationMap x =
        (SimplicialMap.ofMapLE _ (map_labelR_le hGAi hGBi)).realizationMap z ↔ GA x = GB z := by
  have hiB := realizationMap_ofMapLE_injective (labelR GA hGBi).injective
    (map_labelR_le hGAi hGBi)
  have hc (x' : Realization C) : GA ((SimplicialMap.ofMapLE cA hcA).realizationMap x') =
      GB (cB.realizationMap x') := congrFun hcomp x'
  constructor
  · intro hxz
    -- Every vertex of the carrier of `x` is sent where `GB` lands, so it comes from `C`.
    have hxs : x.val.support ∈ C.toPreAbstractSimplicialComplex.map cA := by
      refine hfull _ (support_mem A x) fun a ha => ?_
      have hab : labelL GB hGAi a ∈ z.val.support.image (labelR GA hGBi) := by
        rw [← SimplicialMap.coe_ofMapLE (labelR GA hGBi) (map_labelR_le hGAi hGBi),
          ← support_realizationMap, ← hxz, support_realizationMap, SimplicialMap.coe_ofMapLE]
        exact Finset.mem_image_of_mem _ ha
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hab
      have hva := (mem_range_realizationMap_ofMapLE_iff hcA).mp
        (hover _ _ (by rw [← coe_labelL (GB := GB) hGAi, ← coe_labelR (GA := GA) hGBi, hb]))
      rw [support_vertex] at hva
      obtain ⟨ρ, -, hρ⟩ := hva
      obtain ⟨c, -, hc'⟩ := Finset.mem_image.mp (hρ ▸ Finset.mem_singleton_self a)
      exact ⟨c, hc'⟩
    obtain ⟨x', rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hcA).mpr hxs
    obtain rfl := hiB (hxz.symm.trans (realizationMap_labelL_realizationMap_eq hcA hcomp hGAi hGBi
      x'))
    exact hc x'
  · intro hxz
    obtain ⟨x', rfl⟩ := hover x z hxz
    rw [← hGBi ((hc x').symm.trans hxz)]
    exact realizationMap_labelL_realizationMap_eq hcA hcomp hGAi hGBi x'

include hcomp in
/-- The closed star of every point of the union complex lies in the copy of `A` or in the copy
of `B`, when every face of `A` through a point that `GA` shares with a face of `B` not coming
from `C` itself comes from `C`. -/
private theorem star_subset_or (hGAi : Injective GA) (hGBi : Injective GB)
    (hover : ∀ x z, GA x = GB z → x ∈ range (SimplicialMap.ofMapLE cA hcA).realizationMap)
    (hfull : ∀ ρ ∈ A, (ρ : Set α) ⊆ range cA → ρ ∈ C.toPreAbstractSimplicialComplex.map cA)
    (hstar : ∀ τ ∈ B, τ ∉ C.toPreAbstractSimplicialComplex.map cB → ∀ z : Realization B,
      z.val.support ⊆ τ → ∀ ρ ∈ A, ∀ x : Realization A, x.val.support ⊆ ρ → GA x = GB z →
        ρ ∈ C.toPreAbstractSimplicialComplex.map cA)
    (y : Realization (labelUnion hGAi hGBi)) :
    (∀ σ ∈ labelUnion hGAi hGBi, y.val.support ⊆ σ →
        σ ∈ A.toPreAbstractSimplicialComplex.map (labelL GB hGAi)) ∨
      ∀ σ ∈ labelUnion hGAi hGBi, y.val.support ⊆ σ →
        σ ∈ B.toPreAbstractSimplicialComplex.map (labelR GA hGBi) := by
  have hA := map_labelL_le hGAi hGBi
  have hB := map_labelR_le hGAi hGBi
  by_cases hall : ∀ σ ∈ labelUnion hGAi hGBi, y.val.support ⊆ σ →
      σ ∈ A.toPreAbstractSimplicialComplex.map (labelL GB hGAi)
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨σ, hσK, hyσ, hσA⟩ := hall
  obtain ⟨τ, hτ, rfl⟩ := (mem_map_or_mem_map_of_mem_labelUnion hσK).resolve_left hσA
  have hτC : τ ∉ C.toPreAbstractSimplicialComplex.map cB := by
    rintro ⟨ρ, hρ, rfl⟩
    exact hσA (image_image_labelR_mem hcA hcomp hGAi hGBi hρ)
  have hyB : y.val.support ∈ B.toPreAbstractSimplicialComplex.map (labelR GA hGBi) :=
    ((B.toPreAbstractSimplicialComplex.map _).isRelLowerSet_faces ⟨_, hτ, rfl⟩).2 hyσ
      (support_nonempty _ y)
  obtain ⟨z, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr hyB
  rw [support_realizationMap, SimplicialMap.coe_ofMapLE,
    Finset.image_subset_image_iff (labelR GA hGBi).injective] at hyσ
  intro σ' hσ' hyσ'
  rcases mem_map_or_mem_map_of_mem_labelUnion hσ' with ⟨ρ, hρ, rfl⟩ | hσ'B
  · obtain ⟨x, hx⟩ := (mem_range_realizationMap_ofMapLE_iff hA).mpr
      (((A.toPreAbstractSimplicialComplex.map _).isRelLowerSet_faces ⟨ρ, hρ, rfl⟩).2 hyσ'
        (support_nonempty _ _))
    rw [← hx, support_realizationMap, SimplicialMap.coe_ofMapLE,
      Finset.image_subset_image_iff (labelL GB hGAi).injective] at hyσ'
    obtain ⟨ρ', hρ', rfl⟩ := hstar τ hτ hτC z hyσ ρ hρ x hyσ'
      ((realizationMap_eq_iff hcA hcomp hGAi hGBi hover hfull x z).mp hx)
    dsimp only
    rw [Finset.image_image, labelL_comp_eq hcA hcomp hGAi hGBi, ← Finset.image_image]
    exact ⟨_, cB.map_face hρ', rfl⟩
  · exact hσ'B

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

include hcomp in
/-- **Gluing two embedded complexes along a common subcomplex.** Let `GA : |A| → M` and
`GB : |B| → M` be injective `Cⁿ` star immersions into a manifold, and let `C` be a complex
relabelled into `A` along an injective vertex map `cA`, and mapped into `B` by a simplicial map
`cB`, such that `GA` and `GB` agree on the two copies of `|C|`. Suppose that

* `GA` meets the image of `GB` only on the copy of `|C|`;
* `C` is full in `A`: a face of `A` whose vertices all come from `C` comes from `C`;
* wherever `GA` meets the closed simplex of a face of `B` not coming from `C`, every face of `A`
  in the closed star of that point comes from `C`.

Then the faces of `A` and of `B`, labelled by their images in `M`, form a complex `K`, and `GA`
and `GB` glue to an injective `Cⁿ` star immersion `h : |K| → M` with image `GA(|A|) ∪ GB(|B|)`,
restricting to `GA` and `GB` on the copies of `|A|` and `|B|` in `K`. -/
theorem exists_isStarMImmersion_injective_range_eq_union (hGA : IsStarMImmersion I n GA)
    (hGB : IsStarMImmersion I n GB) (hGAi : Injective GA) (hGBi : Injective GB)
    (hover : ∀ x z, GA x = GB z → x ∈ range (SimplicialMap.ofMapLE cA hcA).realizationMap)
    (hfull : ∀ ρ ∈ A, (ρ : Set α) ⊆ range cA → ρ ∈ C.toPreAbstractSimplicialComplex.map cA)
    (hstar : ∀ τ ∈ B, τ ∉ C.toPreAbstractSimplicialComplex.map cB → ∀ z : Realization B,
      z.val.support ⊆ τ → ∀ ρ ∈ A, ∀ x : Realization A, x.val.support ⊆ ρ → GA x = GB z →
        ρ ∈ C.toPreAbstractSimplicialComplex.map cA) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V)
      (fA : SimplicialMap A.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
      (fB : SimplicialMap B.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
      (h : Realization K → M),
      (∀ a, (fA a : M) = GA (vertex A a)) ∧ (∀ b, (fB b : M) = GB (vertex B b)) ∧
      (∀ σ ∈ K, σ ∈ A.toPreAbstractSimplicialComplex.map fA ∨
        σ ∈ B.toPreAbstractSimplicialComplex.map fB) ∧
      IsStarMImmersion I n h ∧ Injective h ∧
      h ∘ fA.realizationMap = GA ∧ h ∘ fB.realizationMap = GB ∧
      range h = range GA ∪ range GB := by
  have hA := map_labelL_le hGAi hGBi
  have hB := map_labelR_le hGAi hGBi
  obtain ⟨h, hsi, hinj, hcA', hcB'⟩ := exists_isStarMImmersion_injective_comp_realizationMap_eq hA
    hB hGA hGB hGAi hGBi (realizationMap_eq_iff hcA hcomp hGAi hGBi hover hfull)
    (star_subset_or hcA hcomp hGAi hGBi hover hfull hstar)
  refine ⟨_, labelUnion hGAi hGBi, SimplicialMap.ofMapLE _ hA, SimplicialMap.ofMapLE _ hB, h,
    fun a => by rw [SimplicialMap.coe_ofMapLE, coe_labelL],
    fun b => by rw [SimplicialMap.coe_ofMapLE, coe_labelR], fun σ hσ => ?_, hsi, hinj, hcA', hcB',
    Subset.antisymm ?_ ?_⟩
  · simpa only [SimplicialMap.coe_ofMapLE] using mem_map_or_mem_map_of_mem_labelUnion hσ
  · rintro _ ⟨y, rfl⟩
    rcases mem_map_or_mem_map_of_mem_labelUnion (support_mem _ y) with hy | hy
    · obtain ⟨x, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hA).mpr hy
      exact Or.inl ⟨x, (congrFun hcA' x).symm⟩
    · obtain ⟨z, rfl⟩ := (mem_range_realizationMap_ofMapLE_iff hB).mpr hy
      exact Or.inr ⟨z, (congrFun hcB' z).symm⟩
  · rintro _ (⟨x, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨_, congrFun hcA' x⟩
    · exact ⟨_, congrFun hcB' z⟩

end Common

end TauCeti
