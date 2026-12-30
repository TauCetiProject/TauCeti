/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.Geometry.Manifold.HasGroupoid
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary.Vertex
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.OneDimensional.Classification
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pseudomanifold
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyCompact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyFinite
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart.Subset
import TauCeti.Topology.Algebra.Module.ExtendByZero

/-!
# Triangulated surfaces are combinatorial manifolds

Let `K` be an abstract simplicial complex whose geometric realization is a topological surface,
possibly with boundary: it is charted on a model with corners over a two-dimensional real normed
space. Then `K` is a combinatorial `2`-manifold. Every simplex lies in a triangle, every edge lies
in one or two triangles, and the link of every vertex is a subdivided circle or a subdivided arc.
If the surface has no boundary, then every edge lies in exactly two triangles and all links are
circles. So these properties hold for every triangulation of a surface, however it was obtained.
The complex may be infinite.

In dimension two, a topological triangulation is thus automatically a combinatorial one. This fails
in high dimensions.

The proof uses invariance of domain. If there were a simplex with four vertices, or three triangles
with a common edge, the realization would contain a disc that is not a neighbourhood of its centre.
If a maximal simplex had at most two vertices, an open subset of the surface would embed in a line.
Finally, small neighbourhoods of a vertex stay connected without the vertex, so its link is
connected, and a finite connected combinatorial `1`-manifold is a circle or an arc.

## Main results

* `AbstractSimplicialComplex.isCombinatorialManifold_two_of_chartedSpace`: a triangulation of a
  surface, possibly with boundary, is a combinatorial `2`-manifold.
* `AbstractSimplicialComplex.ncard_setOf_subset_card_eq_three_of_chartedSpace`: in a triangulated
  surface, possibly with boundary, every edge lies in one or two triangles.
* `AbstractSimplicialComplex.manifoldBoundary_eq_bot_of_chartedSpace`: the combinatorial boundary of
  a triangulated surface without boundary is void.
* `AbstractSimplicialComplex.isCombinatorialSphere_link_singleton_of_chartedSpace`: in a
  triangulated surface without boundary, the link of every vertex is a combinatorial circle.
* `AbstractSimplicialComplex.isPseudomanifoldOfDim_two_of_chartedSpace`: in a triangulated surface
  without boundary, every edge lies in exactly two triangles.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer (2013),
  Appendix E, Theorem E.3.
-/

public section

open Filter Module Set Topology PreAbstractSimplicialComplex
open scoped Manifold

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-! ### Points and discs in barycentric coordinates -/

/-- The vector `z` consists of the barycentric coordinates of a point of the realization. -/
private abbrev IsPoint (K : AbstractSimplicialComplex ι) (z : ι → ℝ) : Prop :=
  ∃ x : Realization K, (x.val : ι → ℝ) = z

/-- Coordinates `r` at the distinct vertices `v 0, ..., v (n - 1)` are those of a point of the
realization if they are nonnegative with sum one, and vanish off a set of indices whose vertices
form a face. -/
private theorem isPoint_extend {n : ℕ} {v : Fin n → ι} (hv : v.Injective)
    {s : Finset (Fin n)} (hs : s.map ⟨v, hv⟩ ∈ K) {r : Fin n → ℝ} (h0 : ∀ i, 0 ≤ r i)
    (hr : ∀ i ∉ s, r i = 0) (h1 : ∑ i, r i = 1) :
    IsPoint K (Function.extend v r (0 : ι → ℝ)) := by
  refine (exists_support_subset_coe_eq_of_sum_eq_one hs (fun w ↦ ?_) (fun w hw ↦ ?_) ?_).imp
    fun _ ↦ And.right
  · by_cases hw : ∃ i, v i = w
    · obtain ⟨i, rfl⟩ := hw
      exact (hv.extend_apply r 0 i).symm ▸ h0 i
    · exact (Function.extend_apply' r (0 : ι → ℝ) w hw).symm ▸ le_rfl
  · by_cases hw' : ∃ i, v i = w
    · obtain ⟨i, rfl⟩ := hw'
      rw [hv.extend_apply]
      exact hr i fun hi ↦ hw (Finset.mem_map_of_mem ⟨v, hv⟩ hi)
    · exact Function.extend_apply' r (0 : ι → ℝ) w hw'
  · rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hv.extend_apply]
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hr i hi

/-- In a locally compact realization, the points near `x` are those with coordinates near the
coordinates of `x`. -/
private theorem eventually_mem [LocallyCompactSpace (Realization K)] {x : Realization K}
    {V : Set (Realization K)} (hV : V ∈ 𝓝 x) {p : ℝ → ι → ℝ} (hp : ContinuousAt p 0)
    (h0 : p 0 = x.val) : ∀ᶠ t in 𝓝 0, ∀ y : Realization K, (y.val : ι → ℝ) = p t → y ∈ V := by
  classical
  have hemb := K.isEmbedding_realization_coe_of_finite_vertex_stars
    (locallyCompactSpace_realization_iff.1 inferInstance)
  rw [hemb.nhds_eq_comap, mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  rw [← h0] at hW
  filter_upwards [hp hW] with t ht y hy
  exact hWV (by rwa [mem_preimage, hy])

/-- Every neighbourhood of a vertex `v` contains points different from `v` on each edge `{v, w}`. -/
private theorem exists_mem_ne_vertex [LocallyCompactSpace (Realization K)] {v w : ι} (hwv : w ≠ v)
    {s : Finset ι} (hs : s ∈ K) (hvs : v ∈ s) (hws : w ∈ s) {V : Set (Realization K)}
    (hV : V ∈ 𝓝 (vertex K v)) : ∃ x ∈ V, x ≠ vertex K v ∧ w ∈ x.val.support := by
  have hv : (![v, w] : Fin 2 → ι).Injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hp : Continuous fun t : ℝ ↦ (![1 - t, t] : Fin 2 → ℝ) :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  have hev := eventually_mem (x := vertex K v) hV
    ((Function.ExtendByZero.continuous_linearMap ℝ _).comp hp).continuousAt
    (by
      have h (i : Fin 2) := hv.extend_apply ![1 - (0 : ℝ), 0] (0 : ι → ℝ) i
      ext u
      by_cases hu : ∃ i, (![v, w] : Fin 2 → ι) i = u
      · obtain ⟨i, rfl⟩ := hu
        fin_cases i
        · exact (h 0).trans (by simp)
        · exact (h 1).trans (by simp [hwv])
      · have huv : v ≠ u := fun h ↦ hu ⟨0, h⟩
        simp [Function.extend_apply' _ _ _ hu, huv])
  obtain ⟨t, ht, ht0, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨x, hx⟩ := isPoint_extend (K := K) hv (s := Finset.univ) (r := ![1 - t, t])
    ((K.isRelLowerSet_faces hs).2 (fun x hx ↦ by
      obtain rfl | rfl : v = x ∨ w = x := by simpa using hx
      exacts [hvs, hws]) Finset.univ_nonempty.map)
    (fun i ↦ by fin_cases i <;> dsimp <;> linarith) (by simp) (by simp [Fin.sum_univ_two])
  have hxw : x.val w = t := (congrFun hx w).trans (hv.extend_apply _ _ 1)
  refine ⟨x, ht x hx, fun h ↦ ?_, ?_⟩
  · rw [h, vertex_val, Finsupp.single_eq_of_ne hwv] at hxw
    exact ht0.ne hxw
  · rw [Finsupp.mem_support_iff, hxw]
    exact ht0.ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

section Charted

variable [ChartedSpace H (Realization K)] (I : ModelWithCorners ℝ E H) (hE : finrank ℝ E = 2)

include I hE

/-- A disc in a triangulated surface is a neighbourhood of each of its points. Let the disc be given
by coordinates `r z` at finitely many distinct vertices, for `z` in an open set `U` of the plane.
Then a path in the realization that starts at a point of the disc, with coordinates `p t` at the
same vertices, returns to the disc at some positive time. -/
private theorem exists_pos_eq [LocallyCompactSpace (Realization K)] {n : ℕ} {v : Fin n → ι}
    (hv : v.Injective) {r : ℝ × ℝ → Fin n → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hr : Continuous r) (hinj : InjOn r U)
    (hrK : ∀ z ∈ U, IsPoint K (Function.extend v (r z) (0 : ι → ℝ)))
    {z : ℝ × ℝ} (hz : z ∈ U) {p : ℝ → Fin n → ℝ} (hp : Continuous p) (h0 : p 0 = r z)
    (hpK : ∀ᶠ t in 𝓝[>] 0, IsPoint K (Function.extend v (p t) (0 : ι → ℝ))) :
    ∃ t > 0, ∃ w ∈ U, p t = r w := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hemb := K.isEmbedding_realization_coe_of_finite_vertex_stars
    (locallyCompactSpace_realization_iff.1 inferInstance)
  obtain ⟨x₀, -⟩ := hrK z hz
  have : Nonempty (Realization K) := ⟨x₀⟩
  choose! f hf using hrK
  have hfc : ContinuousOn f U := hemb.continuousOn_iff.2
    (((Function.ExtendByZero.continuous_linearMap ℝ _).comp hr).continuousOn.congr hf)
  have hfi : InjOn f U := fun x hx y hy h ↦ hinj hx hy
    (Function.extend_injective hv (0 : ι → ℝ) ((hf x hx).symm.trans
      ((congrArg (fun q : Realization K ↦ (q.val : ι → ℝ)) h).trans (hf y hy))))
  have hev := eventually_mem (hfc.image_mem_nhds_of_injOn (I := 𝓘(ℝ, ℝ × ℝ)) I (by simp [hE])
      (hU.mem_nhds hz) hfi BoundarylessManifold.isInteriorPoint)
    ((Function.ExtendByZero.continuous_linearMap ℝ _).comp hp).continuousAt
    ((congrArg (Function.extend v · (0 : ι → ℝ)) h0).trans (hf z hz).symm)
  obtain ⟨t, ⟨ht, y, hy⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and hpK |>.and self_mem_nhdsWithin).exists
  obtain ⟨w, hw, hwy⟩ := ht y hy
  exact ⟨t, ht0, w, hw, Function.extend_injective hv (0 : ι → ℝ) (hy.symm.trans (hwy ▸ hf w hw))⟩

/-- A triangulated surface contains no simplex with four vertices: such a simplex contains a disc
that is not a neighbourhood of its centre. -/
private theorem card_le_three [LocallyCompactSpace (Realization K)] {s : Finset ι} (hs : s ∈ K) :
    s.card ≤ 3 := by
  by_contra! h
  obtain ⟨u⟩ : Nonempty (Fin 4 ↪ s) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hv : (fun i ↦ (u i : ι)).Injective := Subtype.val_injective.comp u.injective
  have hK {r : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1) :
      IsPoint K (Function.extend (fun i ↦ (u i : ι)) r (0 : ι → ℝ)) :=
    isPoint_extend hv (s := Finset.univ) ((K.isRelLowerSet_faces hs).2
      (fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
        exact (u i).property) (Finset.univ_nonempty.map)) h0 (by simp) h1
  -- The disc of points whose first two coordinates have sum `1 / 2`.
  obtain ⟨t, ht, w, -, hw⟩ := exists_pos_eq (K := K) I hE hv (z := 0)
    (r := fun z ↦ ![1 / 4 + z.1, 1 / 4 - z.1, 1 / 4 + z.2, 1 / 4 - z.2])
    (p := fun t ↦ ![1 / 4 + t, 1 / 4, 1 / 4 - t, 1 / 4])
    (U := Ioo (-(1 / 4)) (1 / 4) ×ˢ Ioo (-(1 / 4)) (1 / 4)) (isOpen_Ioo.prod isOpen_Ioo)
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    (fun z _ w _ hzw ↦ Prod.ext (by simpa using congrFun hzw 0) (by simpa using congrFun hzw 2))
    (fun z ⟨⟨h1, h1'⟩, h2, h2'⟩ ↦ by
      refine hK (fun i ↦ ?_) (by simp [Fin.sum_univ_four]; ring)
      fin_cases i <;> dsimp <;> linarith)
    (by simp) (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop) (by simp) (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ⟨h1, h2⟩
      refine hK (fun i ↦ ?_) (by simp [Fin.sum_univ_four]; ring)
      fin_cases i <;> dsimp <;> linarith)
  have h1 := congrFun hw 0
  have h2 := congrFun hw 1
  dsimp at h1 h2
  linarith

/-- In a triangulated surface at most two triangles have a common edge: three of them contain a disc
in the union of two that is not a neighbourhood of its centre. -/
private theorem eq_or_eq_of_mem [DecidableEq ι] [LocallyCompactSpace (Realization K)]
    {a b c d e : ι} (hab : a ≠ b) (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b) (he : e ≠ a ∧ e ≠ b)
    (hcd : c ≠ d) (hcK : {a, b, c} ∈ K) (hdK : {a, b, d} ∈ K) (heK : {a, b, e} ∈ K) :
    e = c ∨ e = d := by
  by_contra! hne
  have hv : (![a, b, c, d, e] : Fin 5 → ι).Injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hmap (k : Fin 5) : Finset.map ⟨_, hv⟩ {0, 1, k} = {a, b, ![a, b, c, d, e] k} := by
    simp [Finset.map_insert]
  -- The disc consists of the points of the first two triangles near the midpoint of the edge.
  obtain ⟨t, ht, w, -, hw⟩ := exists_pos_eq (K := K) I hE hv (z := 0)
    (r := fun z ↦ ![(1 - |z.1|) / 2 + z.2, (1 - |z.1|) / 2 - z.2, max z.1 0, max (-z.1) 0, 0])
    (p := fun t ↦ ![(1 - t) / 2, (1 - t) / 2, 0, 0, t])
    (U := Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-(1 / 4)) (1 / 4)) (isOpen_Ioo.prod isOpen_Ioo)
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    (fun z _ w _ hzw ↦ by
      have h (k : Fin 5) := congrFun hzw k
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      dsimp at h0 h1 h2 h3
      refine Prod.ext ?_ (by linarith)
      rw [← max_zero_sub_max_neg_zero_eq_self z.1, h2, h3, max_zero_sub_max_neg_zero_eq_self])
    (fun z ⟨⟨h1, h1'⟩, h2, h2'⟩ ↦ by
      rcases le_total 0 z.1 with h | h
      · refine isPoint_extend hv (s := {0, 1, 2}) (by rw [hmap]; exact hcK) (fun i ↦ ?_)
          (fun i hi ↦ ?_) (by simp [Fin.sum_univ_five, abs_of_nonneg h, h])
        · fin_cases i <;> simp [abs_of_nonneg h, h] <;> linarith
        · fin_cases i <;> simp_all
      · refine isPoint_extend hv (s := {0, 1, 3}) (by rw [hmap]; exact hdK) (fun i ↦ ?_)
          (fun i hi ↦ ?_) (by simp [Fin.sum_univ_five, abs_of_nonpos h, h])
        · fin_cases i <;> simp [abs_of_nonpos h, h] <;> linarith
        · fin_cases i <;> simp_all)
    (by simp) (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop) (by simp) (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨h1, h2⟩
      refine isPoint_extend hv (s := {0, 1, 4}) (by rw [hmap]; exact heK) (fun i ↦ ?_)
        (fun i hi ↦ ?_) (by simp [Fin.sum_univ_five])
      · fin_cases i <;> simp <;> linarith
      · fin_cases i <;> simp_all)
  exact ht.ne' (congrFun hw 4)

/-- A maximal simplex of a triangulated surface has more than two vertices: otherwise the points of
its open simplex, an open subset of the surface, are determined by one coordinate. -/
private theorem two_lt_card_of_maximal {s : Finset ι} (hs : Maximal (· ∈ K) s) : 2 < s.card := by
  classical
  by_contra! h
  obtain ⟨φ, hφs, hφ⟩ := I.exists_openPartialHomeomorph_source_subset
    (K.isOpen_setOf_support_eq_of_maximal hs) (exists_support_eq hs.prop)
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs.prop).1
  have hopen : IsOpen φ.target := φ.open_target
  -- A point of the open simplex is determined by its coordinate at `a`.
  have hinj : InjOn (fun x : Realization K ↦ x.val a) {x | x.val.support = s} := by
    intro x hx y hy hxy
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    by_cases hv : v ∈ s
    · by_cases hva : v = a
      · exact hva ▸ hxy
      · have hvs : s = {a, v} := (Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, ha, hv])
          (by rw [Finset.card_pair (Ne.symm hva)]; omega)).symm
        have hx1 := Realization.sum_eq_one_of_support_subset K x (s := s) hx.subset
        have hy1 := Realization.sum_eq_one_of_support_subset K y (s := s) hy.subset
        rw [hvs, Finset.sum_pair (Ne.symm hva)] at hx1 hy1
        simp only at hxy
        linarith
    · rw [Finsupp.notMem_support_iff.1 (hx.symm ▸ hv), Finsupp.notMem_support_iff.1 (hy.symm ▸ hv)]
  have hcont : Continuous fun x : Realization K ↦ x.val a :=
    (continuous_apply a).comp (continuous_realization_coe K)
  have := hopen.finrank_le_of_continuousOn_of_injOn
    (by rw [← φ.image_source_eq_target]; exact hφ.image _)
    (hcont.comp_continuousOn φ.continuousOn_symm)
    ((hinj.mono hφs).comp φ.symm.injOn φ.symm.mapsTo)
  rw [hE, finrank_self] at this
  omega

/-- In a triangulated surface every simplex is contained in a triangle. -/
private theorem isPure_two [LocallyCompactSpace (Realization K)] :
    IsPure K.toPreAbstractSimplicialComplex 2 := by
  refine isPure_iff.2 fun s hs ↦ ?_
  obtain ⟨t, hst, ht⟩ := (finite_setOf_subset_of_weaklyLocallyCompactSpace (K := K)
    (K.isRelLowerSet_faces hs).1).exists_le_maximal (a := s) ⟨hs, subset_rfl⟩
  have htmax : Maximal (· ∈ K) t := ⟨ht.prop.1, fun u hu htu ↦ ht.2 ⟨hu, hst.trans htu⟩ htu⟩
  exact ⟨t, ht.prop.1, hst,
    (card_le_three I hE ht.prop.1).antisymm (two_lt_card_of_maximal I hE htmax)⟩

/-- In a triangulated surface any two vertices of the link of a vertex are joined by a walk in the
link: small neighbourhoods of the vertex are connected without it. -/
private theorem reachable_link [DecidableEq ι] [LocallyCompactSpace (Realization K)] {v a b : ι}
    (ha : {a} ∈ link K.toPreAbstractSimplicialComplex {v})
    (hb : {b} ∈ link K.toPreAbstractSimplicialComplex {v}) :
    (link K.toPreAbstractSimplicialComplex {v}).edgeGraph.Reachable a b := by
  set L := link K.toPreAbstractSimplicialComplex {v}
  by_contra hab
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨V, hV, hVv, hVc⟩ := I.exists_mem_nhds_subset_isPreconnected_sdiff_singleton
    (by rw [← finrank_eq_rank, hE]; norm_num)
    ((K.isOpen_openStarRealization v).mem_nhds (x := vertex K v) (by simp))
  -- The points near `v` with a positive coordinate at a vertex joined to `a`, and the others.
  let A (P : ι → Prop) : Set (Realization K) := ⋃ w ∈ {w | w ≠ v ∧ P w}, K.openStarRealization w
  have hA (P : ι → Prop) : IsOpen (A P) :=
    isOpen_biUnion fun w _ ↦ K.isOpen_openStarRealization w
  have hmem {P : ι → Prop} {x : Realization K} :
      x ∈ A P ↔ ∃ w, (w ≠ v ∧ P w) ∧ w ∈ x.val.support := by
    simp only [A, mem_iUnion, exists_prop, mem_ofPred_eq,
      K.mem_openStarRealization_iff_mem_support]
  -- Both sets contain points arbitrarily close to `v`.
  have hne {P : ι → Prop} {w : ι} (hw : {w} ∈ L) (hP : P w) :
      (V \ {vertex K v} ∩ A P).Nonempty := by
    obtain ⟨-, hwv, hwK⟩ := mem_link_nonempty.1 hw
    replace hwv : w ≠ v := by simpa using hwv
    obtain ⟨x, hxV, hxv, hwx⟩ := exists_mem_ne_vertex hwv hwK (by simp) (by simp) hV
    exact ⟨x, ⟨hxV, hxv⟩, hmem.2 ⟨w, ⟨hwv, hP⟩, hwx⟩⟩
  obtain ⟨x, ⟨hxV, -⟩, hx1, hx2⟩ := hVc (A (L.edgeGraph.Reachable a))
    (A fun w ↦ ¬ L.edgeGraph.Reachable a w) (hA _) (hA _) (fun x hx ↦ by
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ x.val.support, w ≠ v := by
        by_contra! h
        exact hx.2 (Realization.eq_vertex_of_support_eq K x (Finset.eq_singleton_iff_unique_mem.2
          ⟨(K.mem_openStarRealization_iff_mem_support).1 (hVv hx.1), h⟩))
      by_cases h : L.edgeGraph.Reachable a w
      exacts [.inl (hmem.2 ⟨w, ⟨hwv, h⟩, hw⟩), .inr (hmem.2 ⟨w, ⟨hwv, h⟩, hw⟩)])
    (hne ha .rfl) (hne hb hab)
  -- The support of a point in both sets gives an edge of the link between the two sets.
  obtain ⟨w, ⟨hwv, hw⟩, hwx⟩ := hmem.1 hx1
  obtain ⟨u, ⟨huv, hu⟩, hux⟩ := hmem.1 hx2
  have hvx := (K.mem_openStarRealization_iff_mem_support).1 (hVv hxV)
  refine hu (hw.trans (SimpleGraph.Adj.reachable ((edgeGraph_adj L w u).2 ⟨fun h ↦ hu (h ▸ hw),
    mem_link_nonempty.2 ⟨Finset.insert_nonempty _ _, by simp [hwv.symm, huv.symm], ?_⟩⟩)))
  exact (K.isRelLowerSet_faces (support_mem K x)).2 (by
    simp [Finset.insert_subset_iff, hwx, hux, hvx])
    ((Finset.insert_nonempty _ _).mono Finset.subset_union_left)

variable [DecidableEq ι]

/-- In a triangulated surface every edge `{v, w}` lies in one or two triangles: the vertex `w` of
the link of `v` has one or two neighbours there. -/
private theorem ncard_neighbors_link [LocallyCompactSpace (Realization K)] {v w : ι}
    (hw : {w} ∈ link K.toPreAbstractSimplicialComplex {v}) :
    {c | c ≠ w ∧ ({w, c} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v}}.ncard = 1 ∨
      {c | c ≠ w ∧ ({w, c} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v}}.ncard = 2 := by
  have hpair {u : ι} : ({w, u} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v} ↔
      w ≠ v ∧ u ≠ v ∧ {v, w, u} ∈ K := by
    rw [mem_link_nonempty, Finset.union_comm, ← Finset.insert_eq]
    simp [and_assoc, eq_comm]
  obtain ⟨-, hwv, hwK⟩ := mem_link_nonempty.1 hw
  have hwv : w ≠ v := by simpa using hwv
  obtain ⟨t, ht, hwt, htc⟩ := (isPure_two (K := K) I hE).exists_coface hwK
  obtain ⟨c, hct, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {w} ∪ {v}) (t := t) (by rw [htc]; exact (Finset.card_union_le _ _).trans_lt (by simp))
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hc
  have hcN : c ≠ w ∧ ({w, c} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v} :=
    ⟨hc.1, hpair.2 ⟨hwv, hc.2, (K.isRelLowerSet_faces ht).2 (by
      rw [Finset.union_subset_iff] at hwt
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hwt ⊢
      exact ⟨hwt.2, hwt.1, hct⟩) (Finset.insert_nonempty _ _)⟩⟩
  by_cases hd : ∃ d, d ≠ c ∧ d ≠ w ∧
      ({w, d} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v}
  · obtain ⟨d, hdc, hdw, hd⟩ := hd
    refine .inr (ncard_eq_two.2 ⟨c, d, hdc.symm, Subset.antisymm (fun e he ↦ ?_)
      (pair_subset hcN ⟨hdw, hd⟩)⟩)
    exact eq_or_eq_of_mem I hE hwv.symm hc.symm ⟨(hpair.1 hd).2.1, hdw⟩
      ⟨(hpair.1 he.2).2.1, he.1⟩ hdc.symm (hpair.1 hcN.2).2.2 (hpair.1 hd).2.2 (hpair.1 he.2).2.2
  · push Not at hd
    refine .inl (ncard_eq_one.2 ⟨c, Subset.antisymm (fun e he ↦ ?_) (singleton_subset_iff.2 hcN)⟩)
    exact by_contra fun h ↦ hd e h he.1 he.2

/-- **A triangulation of a surface is a combinatorial manifold.** If the realization of `K` is
charted on a model with corners over a two-dimensional real normed space, for instance on the
Euclidean plane or the Euclidean half-plane, then the link of every vertex of `K` is a combinatorial
circle or arc. -/
theorem isCombinatorialManifold_two_of_chartedSpace :
    IsCombinatorialManifold K.toPreAbstractSimplicialComplex 2 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : LocallyCompactSpace (Realization K) := Manifold.locallyCompact_of_finiteDimensional I
  have hpure := isPure_two (K := K) I hE
  refine isCombinatorialManifold_succ_iff.2 fun v hv ↦ ?_
  refine IsCombinatorialManifold.isCombinatorialSphere_or_isCombinatorialBall
    (isCombinatorialManifold_one_iff.2 ⟨?_, fun w hw ↦ ncard_neighbors_link I hE hw⟩)
    ((finite_faces_closedStar_of_weaklyLocallyCompactSpace v).subset fun _ h ↦
      link_le_closedStar h) ?_ fun a b ha hb ↦ reachable_link I hE ha hb
  · simpa using dimension_link_le (σ := {v}) (n := 2) hpure.dimension_le
  · -- The vertex `v` lies in a triangle, so its link is not void.
    exact fun h ↦ ((hpure.link_eq_bot_iff hv).1 h).not_lt (by simp)

omit [DecidableEq ι] in
/-- **In a triangulated surface, possibly with boundary, every edge lies in one or two triangles.**
Here the edge is a face `s` of `K` with two vertices, and the triangles are the faces with three
vertices that contain it. -/
theorem ncard_setOf_subset_card_eq_three_of_chartedSpace {s : Finset ι} (hs : s ∈ K)
    (hs2 : s.card = 2) :
    {t | t ∈ K ∧ s ⊆ t ∧ t.card = 3}.ncard = 1 ∨ {t | t ∈ K ∧ s ⊆ t ∧ t.card = 3}.ncard = 2 := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : LocallyCompactSpace (Realization K) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hs2
  have hw : {w} ∈ link K.toPreAbstractSimplicialComplex {v} :=
    mem_link_nonempty.2 ⟨Finset.singleton_nonempty w, by simpa using hvw.symm, by
      rwa [Finset.union_comm, ← Finset.insert_eq]⟩
  -- The triangles are the faces `{c, v, w}`, for the neighbours `c` of `w` in the link of `v`.
  have himage : {t | t ∈ K ∧ {v, w} ⊆ t ∧ t.card = 3} = (fun c ↦ insert c {v, w}) ''
      {c | c ≠ w ∧ ({w, c} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v}} := by
    have hmem (c : ι) : c ≠ w ∧ ({w, c} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v} ↔
        c ∉ ({v, w} : Finset ι) ∧ insert c {v, w} ∈ K := by
      have hc : ({w, c} ∪ {v} : Finset ι) = insert c {v, w} := by grind
      rw [mem_link_nonempty, hc]
      simp [hvw, eq_comm, and_assoc, and_left_comm]
    ext t
    simp only [mem_image, mem_ofPred_eq, hmem]
    constructor
    · rintro ⟨ht, hvwt, htc⟩
      obtain ⟨c, hc, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hvwt, by rw [hs2, htc]⟩
      exact ⟨c, ⟨hc, ht⟩, rfl⟩
    · rintro ⟨c, ⟨hc, ht⟩, rfl⟩
      exact ⟨ht, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hc, hs2]⟩
  have hinj : InjOn (fun c ↦ insert c ({v, w} : Finset ι))
      {c | c ≠ w ∧ ({w, c} : Finset ι) ∈ link K.toPreAbstractSimplicialComplex {v}} := by
    rintro c ⟨hcw, hcL⟩ d - hcd
    have hcv : c ≠ v := by
      rintro rfl
      simpa using (mem_link_nonempty.1 hcL).2.1
    have hc : c ∈ insert d ({v, w} : Finset ι) := by simp [← show insert c _ = insert d _ from hcd]
    simpa [hcv, hcw] using hc
  rw [himage, hinj.ncard_image]
  exact ncard_neighbors_link I hE hw

section Boundaryless

variable [BoundarylessManifold I (Realization K)]

/-- The combinatorial boundary of a triangulated surface without boundary is void. -/
theorem manifoldBoundary_eq_bot_of_chartedSpace :
    manifoldBoundary K.toPreAbstractSimplicialComplex = ⊥ := by
  have hK := isCombinatorialManifold_two_of_chartedSpace (K := K) I hE
  refine eq_bot_iff.2 fun s hs ↦ ?_
  obtain ⟨v, hv⟩ := ((manifoldBoundary K.toPreAbstractSimplicialComplex).isRelLowerSet_faces hs).1
  have hvb := (hK.isBoundaryPoint_vertex_iff I v).2 (singleton_mem_of_mem hs hv)
  exact absurd hvb
    ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 BoundarylessManifold.isInteriorPoint)

/-- **In a triangulated surface without boundary the link of every vertex is a combinatorial
circle.** The surface need not be compact. -/
theorem isCombinatorialSphere_link_singleton_of_chartedSpace (v : ι) :
    IsCombinatorialSphere (link K.toPreAbstractSimplicialComplex {v}) 1 :=
  (isCombinatorialManifold_two_of_chartedSpace I hE).manifoldBoundary_eq_bot_iff.1
    (manifoldBoundary_eq_bot_of_chartedSpace I hE) (K.singleton_mem v)

omit [DecidableEq ι] in
/-- **In a triangulated surface without boundary every edge lies in exactly two triangles.** -/
theorem isPseudomanifoldOfDim_two_of_chartedSpace :
    IsPseudomanifoldOfDim K.toPreAbstractSimplicialComplex 2 := by
  classical
  exact (isCombinatorialManifold_two_of_chartedSpace I hE).isPseudomanifoldOfDim
    (manifoldBoundary_eq_bot_of_chartedSpace I hE)

end Boundaryless

end Charted

end AbstractSimplicialComplex
