/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Homogeneous

/-!
# Making finitely many points of a polyhedron vertices

Every finite set `S` of points of the weak realization `|K|` of an abstract simplicial complex
on a finite vertex type is a set of vertices of another triangulation of `|K|`: there are a
complex `L` on a finite vertex type and a homeomorphism `e : |L| ≃ₜ |K|` such that `S` lies in
the image under `e` of the vertices of `L`
(`AbstractSimplicialComplex.exists_homeomorph_subset_range_vertex`). The old vertices stay
vertices, and when `K` is a combinatorial `n`-manifold so is `L`.

One point `x` is made a vertex as follows. If `x` is not already a vertex, its support `σ` has at
least two elements. Relabel the vertices of `K` along `Option.some` and star the face `σ` at the
fresh vertex `none` (`PreAbstractSimplicialComplex.stellarSubdivision`). The barycentric stellar
map `PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision` identifies the starred
polyhedron with `|K|`, sending `none` to the barycentre of `σ` and fixing the old vertices. The
barycentre and `x` lie in the same open simplex, so a self-homeomorphism of `|K|` that fixes every
point whose support does not contain `σ`, in particular every vertex, moves the barycentre to `x`
(`AbstractSimplicialComplex.exists_homeomorph_apply_eq_of_support_eq`). Finite sets are handled
one point at a time. Stellar moves and relabelings preserve combinatorial manifolds
(`PreAbstractSimplicialComplex.IsCombinatorialManifold.stellarSubdivision`).

This is how a triangulated space is triangulated with prescribed finitely many points among the
vertices, for instance the branch values of a branched cover of a compact surface, or the points
removed from a compact triangulated space when computing the homotopy type of the complement.

## Main results

* `AbstractSimplicialComplex.exists_homeomorph_subset_range_vertex`: every point of a finite set
  of points of a finite polyhedron is a vertex of some triangulation of it, which keeps the old
  vertices and is a combinatorial manifold whenever the original complex is one.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (stellar subdivision).
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Graduate Texts in Mathematics 47,
  Springer (1977), Chapter 4 (subdivisions of triangulations).
-/

public section

noncomputable section

open Set PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

universe u

attribute [local instance] Classical.decEq

variable {ι : Type u}

/-- The vertex `none` is fresh for the relabelling of `K` along `Option.some`. -/
private theorem singleton_none_notMem_map_some (K : AbstractSimplicialComplex ι) :
    ({none} : Finset (Option ι)) ∉ K.toPreAbstractSimplicialComplex.map some := by
  rintro ⟨τ, -, hτ⟩
  have hmem : (none : Option ι) ∈ τ.image some := by
    simp only at hτ
    rw [hτ]
    exact Finset.mem_singleton_self _
  simp at hmem

/-- The complex `K`, relabelled along `Option.some` and starred at the image of a face `σ` with at
least two vertices, at the fresh vertex `none`. Every singleton is a face, `{none}` because `σ` is
a face and `{some i}` because it does not contain the image of `σ`. -/
private def starOption (K : AbstractSimplicialComplex ι) (σ : Finset ι) (hσK : σ ∈ K)
    (hσ : 2 ≤ σ.card) : AbstractSimplicialComplex (Option ι) where
  toPreAbstractSimplicialComplex :=
    stellarSubdivision (K.toPreAbstractSimplicialComplex.map some) (σ.image some) none
  singleton_mem v := by
    cases v with
    | none =>
      exact singleton_mem_stellarSubdivision_iff.mpr (mem_map_iff.mpr ⟨σ, hσK, rfl⟩)
    | some i =>
      refine (mem_stellarSubdivision_iff_of_notMem (by simp)).mpr
        ⟨mem_map_iff.mpr ⟨{i}, K.singleton_mem i, by simp⟩, fun h => ?_⟩
      have := Finset.card_le_card h
      rw [Finset.card_image_of_injective _ (Option.some_injective ι), Finset.card_singleton]
        at this
      omega

private theorem toPreAbstractSimplicialComplex_starOption (K : AbstractSimplicialComplex ι)
    (σ : Finset ι) (hσK : σ ∈ K) (hσ : 2 ≤ σ.card) :
    (starOption K σ hσK hσ).toPreAbstractSimplicialComplex =
      stellarSubdivision (K.toPreAbstractSimplicialComplex.map some) (σ.image some) none :=
  rfl

/-- Starring a face with at least two vertices: the starred polyhedron is identified with `|K|`
by a homeomorphism fixing the old vertices, under which the new vertex has support `σ`. -/
private theorem exists_homeomorph_starOption (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (hσK : σ ∈ K) (hσ : 2 ≤ σ.card) :
    ∃ e : Realization (starOption K σ hσK hσ) ≃ₜ Realization K,
      (e (vertex _ none)).val.support = σ ∧ ∀ i, e (vertex _ (some i)) = vertex K i := by
  let A : AbstractSimplicialComplex (Option ι) := ⊤
  let P := K.toPreAbstractSimplicialComplex.map some
  let L := starOption K σ hσK hσ
  have hv : ({none} : Finset (Option ι)) ∉ P := singleton_none_notMem_map_some K
  have hσP : σ.image some ∈ P := mem_map_iff.mpr ⟨σ, hσK, rfl⟩
  obtain ⟨st, hst⟩ := exists_homeomorph_stellarSubdivision hσP hv (A := A) (le_top _)
    (le_top _)
  let r₁ : Realization K ≃ₜ {y : Realization A // y.val.support ∈ P} :=
    K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph Function.Embedding.some
      rfl rfl (le_top _)
  have hmapL : L.toPreAbstractSimplicialComplex.map (Function.Embedding.refl (Option ι)) =
      stellarSubdivision P (σ.image some) none := by
    rw [Function.Embedding.coe_refl, PreAbstractSimplicialComplex.map_id]
    exact toPreAbstractSimplicialComplex_starOption K σ hσK hσ
  let r₂ : Realization L ≃ₜ {y : Realization A // y.val.support ∈
      stellarSubdivision P (σ.image some) none} :=
    L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (Function.Embedding.refl _) hmapL rfl (le_top _)
  let e := r₂.trans (st.trans r₁.symm)
  -- In coordinates, `e` relabels, applies the barycentric stellar map and pulls back along
  -- `some`.
  have he (z : Realization L) (i : ι) :
      (e z).val i = Finset.stellarSubdivisionLinearMap (σ.image some) none z.val (some i) := by
    have h₁ := K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val
      Function.Embedding.some rfl rfl (le_top _) (st (r₂ z))
    have h₂ := L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val
      (Function.Embedding.refl _) hmapL rfl (le_top _) z
    simp only [e, Homeomorph.trans_apply]
    -- `erw` is needed because the relabeling lemmas are stated with their own decidable
    -- equality instance on `Option ι`.
    erw [h₁, Finsupp.comapDomain_apply, hst, h₂]
    rw [Function.Embedding.coe_refl, Finsupp.mapDomain_id, Function.Embedding.some_apply]
  have hcard : (σ.card : ℝ) ≠ 0 := by norm_cast; omega
  refine ⟨e, ?_, fun i => ?_⟩
  · ext i
    rw [Finsupp.mem_support_iff, he, Finset.stellarSubdivisionLinearMap_apply, vertex_val]
    simp [Finset.card_image_of_injective _ (Option.some_injective ι), hcard]
  · refine Subtype.ext (Finsupp.ext fun j => ?_)
    rw [he, vertex_val, vertex_val, Finset.stellarSubdivisionLinearMap_single_of_ne (by simp)]
    simp [Finsupp.single_apply]

/-- One point of a finite polyhedron is a vertex of some triangulation of it which keeps the old
vertices and preserves combinatorial manifolds. -/
private theorem exists_homeomorph_mem_range_vertex [Finite ι] (K : AbstractSimplicialComplex ι)
    (x : Realization K) :
    ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ)
      (e : Realization L ≃ₜ Realization K),
      x ∈ range (e ∘ L.vertex) ∧ range K.vertex ⊆ range (e ∘ L.vertex) ∧
      ∀ n, K.toPreAbstractSimplicialComplex.IsCombinatorialManifold n →
        L.toPreAbstractSimplicialComplex.IsCombinatorialManifold n := by
  set σ := x.val.support
  have hσK : σ ∈ K := support_mem K x
  by_cases hσ : 2 ≤ σ.card
  · obtain ⟨e, he, hvert⟩ := exists_homeomorph_starOption K σ hσK hσ
    obtain ⟨h, hh, -, hfix⟩ := exists_homeomorph_apply_eq_of_support_eq (e (vertex _ none)) x
      (by rw [he])
    -- The shift fixes the old vertices, whose supports are singletons.
    have hfixv (i : ι) : h (vertex K i) = vertex K i := hfix _ fun hsub => by
      rw [he, support_vertex] at hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    refine ⟨Option ι, inferInstance, starOption K σ hσK hσ, e.trans h,
      ⟨none, by simp [hh]⟩, ?_, fun n hn => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨some i, by simp [hvert, hfixv]⟩
    · rw [toPreAbstractSimplicialComplex_starOption]
      -- `convert` reconciles the two decidable-equality instances on `Option ι`.
      convert (hn.map some (Option.some_injective ι)).stellarSubdivision (σ := σ.image some)
        (singleton_none_notMem_map_some K)
  · -- A point whose support has at most one element is a vertex.
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm (by omega)
      (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem hσK)))
    exact ⟨ι, inferInstance, K, Homeomorph.refl _,
      ⟨i, (Realization.eq_vertex_of_support_eq K x hi).symm⟩, subset_rfl, fun _ hn => hn⟩

/-- **Finitely many points of a polyhedron are vertices of a triangulation.** For a complex `K`
on a finite vertex type and a finite set `S` of points of its realization, there are a complex
`L` on a finite vertex type and a homeomorphism `e : |L| ≃ₜ |K|` under which every point of `S`
is the image of a vertex of `L`. The vertices of `K` are images of vertices of `L`, and `L` is a
combinatorial `n`-manifold whenever `K` is one. -/
theorem exists_homeomorph_subset_range_vertex [Finite ι] (K : AbstractSimplicialComplex ι)
    {S : Set (Realization K)} (hS : S.Finite) :
    ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ)
      (e : Realization L ≃ₜ Realization K),
      S ⊆ range (e ∘ L.vertex) ∧ range K.vertex ⊆ range (e ∘ L.vertex) ∧
      ∀ n, K.toPreAbstractSimplicialComplex.IsCombinatorialManifold n →
        L.toPreAbstractSimplicialComplex.IsCombinatorialManifold n := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨ι, inferInstance, K, Homeomorph.refl _, empty_subset _, subset_rfl,
      fun _ hn => hn⟩
  | @insert a S _ _ ih =>
    obtain ⟨κ, _, L, e, hS, hK, hmfd⟩ := ih
    obtain ⟨κ', _, L', e', ha, hL, hmfd'⟩ := exists_homeomorph_mem_range_vertex L (e.symm a)
    have hrange : range ((e'.trans e) ∘ L'.vertex) = e '' range (e' ∘ L'.vertex) := by
      ext; simp
    -- Every vertex of `L` is the image of a vertex of `L'`.
    have hsub : range (e ∘ L.vertex) ⊆ range ((e'.trans e) ∘ L'.vertex) := by
      rw [hrange, range_comp]
      exact image_mono hL
    refine ⟨κ', inferInstance, L', e'.trans e, insert_subset ?_ (hS.trans hsub), hK.trans hsub,
      fun n hn => hmfd' n (hmfd n hn)⟩
    rw [hrange]
    exact ⟨e.symm a, ha, e.apply_symm_apply a⟩

end AbstractSimplicialComplex
