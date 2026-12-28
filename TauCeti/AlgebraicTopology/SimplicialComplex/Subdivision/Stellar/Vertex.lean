/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Homogeneous
import Mathlib.Tactic.TypeStar

/-!
# Making finitely many points of a polyhedron vertices

Every finite set `S` of points of the weak realization `|K|` of an abstract simplicial complex
on a finite vertex type is a set of vertices of another triangulation of `|K|`: there are a
complex `L` on a finite vertex type and a homeomorphism `e : |L| ≃ₜ |K|` such that `S` lies in
the image under `e` of the vertices of `L`
(`AbstractSimplicialComplex.exists_homeomorph_subset_range_vertex`, which is stated for any space
`X` given with a homeomorphism `|K| ≃ₜ X`). The old vertices stay vertices, and when `K` is a
combinatorial `n`-manifold so is `L`.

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
* `AbstractSimplicialComplex.exists_homeomorph_vertex_eq_and_singleton_mem_manifoldBoundary_iff`
  places a given point of a finite combinatorial manifold at a vertex of a homeomorphic finite
  combinatorial manifold of the same dimension. The singleton of the chosen vertex belongs to the
  new combinatorial boundary if and only if the point's barycentric support belongs to the
  original combinatorial boundary.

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
        ⟨mem_map_iff.mpr ⟨{i}, K.singleton_mem i, by simp⟩,
          (Finset.one_lt_card_iff_nontrivial.mp ?_).not_subset_singleton⟩
      rwa [Finset.card_image_of_injective _ (Option.some_injective ι)]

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

/-- Place a point at a vertex while keeping the old vertices. For a combinatorial manifold the
new triangulation has the same dimension and the marked vertex preserves boundary membership. -/
private theorem exists_homeomorph_vertex_eq [Finite ι] {X : Type*} [TopologicalSpace X]
    (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ X) (y : X) :
    ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ) (v : κ)
      (g : Realization L ≃ₜ X),
      g (vertex L v) = y ∧ range (f ∘ K.vertex) ⊆ range (g ∘ L.vertex) ∧
      ∀ n, K.toPreAbstractSimplicialComplex.IsCombinatorialManifold n →
        L.toPreAbstractSimplicialComplex.IsCombinatorialManifold n ∧
          (({v} : Finset κ) ∈ manifoldBoundary L.toPreAbstractSimplicialComplex ↔
            (f.symm y).val.support ∈ manifoldBoundary K.toPreAbstractSimplicialComplex) := by
  set x := f.symm y
  set σ := x.val.support
  have hσK : σ ∈ K := support_mem K x
  by_cases hσ : 2 ≤ σ.card
  · obtain ⟨e, he, hvert⟩ := exists_homeomorph_starOption K σ hσK hσ
    obtain ⟨h, hh, -, hfix⟩ := exists_homeomorph_apply_eq_of_support_eq (e (vertex _ none)) x
      (by rw [he])
    -- The shift fixes the old vertices, whose supports are singletons.
    have hfixv (i : ι) : h (vertex K i) = vertex K i := hfix _ fun hsub => by
      rw [he, support_vertex] at hsub
      exact (Finset.one_lt_card_iff_nontrivial.mp hσ).not_subset_singleton hsub
    refine ⟨Option ι, inferInstance, starOption K σ hσK hσ, none, (e.trans h).trans f,
      by simp [hh, x], ?_, fun n hn => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨some i, by simp [hvert, hfixv]⟩
    · have hv := singleton_none_notMem_map_some K
      have hm := hn.map some (Option.some_injective ι)
      -- The conversions align the decidable-equality instances on `Option ι`.
      constructor
      · rw [toPreAbstractSimplicialComplex_starOption]
        convert hm.stellarSubdivision (σ := σ.image some) hv
      · have hboundary :
            ({none} : Finset (Option ι)) ∈
                manifoldBoundary (starOption K σ hσK hσ).toPreAbstractSimplicialComplex ↔
              σ ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
          rw [toPreAbstractSimplicialComplex_starOption, hm.manifoldBoundary_stellarSubdivision hv,
            singleton_mem_stellarSubdivision_iff, ← map_manifoldBoundary some
              (Option.some_injective ι)]
          exact image_mem_map_iff (Option.some_injective ι)
        convert hboundary
  · -- A point whose support has at most one element is a vertex.
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm (by omega)
      (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem hσK)))
    exact ⟨ι, inferInstance, K, i, f,
      by simp [← Realization.eq_vertex_of_support_eq K x hi, x], subset_rfl,
      fun _ hn => ⟨hn, by rw [hi]⟩⟩

/-- A point `x` of a finite combinatorial `n`-manifold `K` is the image of a vertex `v` under a
homeomorphism from the realization of a finite combinatorial `n`-manifold `L`. The singleton
`{v}` belongs to the combinatorial boundary of `L` if and only if the barycentric support of `x`
belongs to the combinatorial boundary of `K`. -/
theorem exists_homeomorph_vertex_eq_and_singleton_mem_manifoldBoundary_iff [Finite ι]
    (K : AbstractSimplicialComplex ι) {n : ℕ}
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex n) (x : Realization K) :
    ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ) (v : κ)
      (e : Realization L ≃ₜ Realization K),
      IsCombinatorialManifold L.toPreAbstractSimplicialComplex n ∧ e (vertex L v) = x ∧
        (({v} : Finset κ) ∈ manifoldBoundary L.toPreAbstractSimplicialComplex ↔
          x.val.support ∈ manifoldBoundary K.toPreAbstractSimplicialComplex) := by
  obtain ⟨κ, hκ, L, v, e, hv, -, hmanifold⟩ :=
    exists_homeomorph_vertex_eq K (Homeomorph.refl _) x
  obtain ⟨hL, hboundary⟩ := hmanifold n hK
  exact ⟨κ, hκ, L, v, e, hL, hv, hboundary⟩

/-- **Finitely many points of a polyhedron are vertices of a triangulation.** For a complex `K`
on a finite vertex type, a homeomorphism `e : |K| ≃ₜ X` and a finite set `S` of points of `X`,
there are a complex `L` on a finite vertex type and a homeomorphism `f : |L| ≃ₜ X` under which
every point of `S` is the image of a vertex of `L`. The images under `e` of the vertices of `K` are
images under `f` of vertices of `L`, and `L` is a combinatorial `n`-manifold whenever `K` is one.
Taking `e` to be the identity of `|K|` gives the statement for points of `|K|` itself. -/
theorem exists_homeomorph_subset_range_vertex [Finite ι] {X : Type*} [TopologicalSpace X]
    (K : AbstractSimplicialComplex ι) (e : Realization K ≃ₜ X) {S : Set X} (hS : S.Finite) :
    ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ) (f : Realization L ≃ₜ X),
      S ⊆ range (f ∘ L.vertex) ∧ range (e ∘ K.vertex) ⊆ range (f ∘ L.vertex) ∧
      ∀ n, K.toPreAbstractSimplicialComplex.IsCombinatorialManifold n →
        L.toPreAbstractSimplicialComplex.IsCombinatorialManifold n := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨ι, inferInstance, K, e, empty_subset _, subset_rfl, fun _ hn => hn⟩
  | @insert a S _ _ ih =>
    obtain ⟨κ, _, L, f, hS, hK, hmfd⟩ := ih
    obtain ⟨κ', hκ', L', v, g, ha, hL, hmfd'⟩ := exists_homeomorph_vertex_eq L f a
    exact ⟨κ', hκ', L', g, insert_subset ⟨v, ha⟩ (hS.trans hL), hK.trans hL,
      fun n hn => (hmfd' n (hmfd n hn)).1⟩

end AbstractSimplicialComplex
