/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Order.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.ModelTheory.OMinimal.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.Geometry.RealAlgebraic.Stack.Fiber
import TauCeti.ModelTheory.OMinimal.OrderedGroup
import TauCeti.Topology.LocallyClosed

/-!
# Cells of an o-minimal structure

Let `S` be an o-minimal structure on `R`. The *cells* of `Rⁿ` are built one coordinate at a time.
The space `R⁰` is a cell of dimension `0`. If `D ⊆ Rⁿ` is a cell of dimension `d`, then the graph
of a continuous definable function on `D` is a cell of `Rⁿ⁺¹` of dimension `d`, and the band
strictly between two continuous definable functions `l < u` on `D` is a cell of dimension `d + 1`.
Either bound of a band may be absent, so that the band is unbounded on that side. The new coordinate
is coordinate `0`: the point at height `t` over `x` is `Fin.cons t x`.

Cells are the pieces into which definable sets are cut by the cell decomposition theorem, and the
dimension of a nonempty definable set is the largest dimension of a cell that it contains. This file
shows that a cell is definable, nonempty and locally closed, that it determines its dimension, and
that it projects onto a cell by an open map, under the assumptions on `R` stated below.

Graphs and bands over a set are the sections and sectors of the stacks used for cylindrical
algebraic decompositions (`TauCeti.sectionSet`, `TauCeti.sectorSet`), whose geometry is available
over any linear order.

The topology of `R` is arbitrary in the definition. The topological results (cells are locally
closed, cells of dimension `n` in `Rⁿ` are open, and the projection of a cell onto its image is an
open map) assume that the topology is order-closed (`OrderClosedTopology R`). That cells of
dimension less than `n` in `Rⁿ` have empty interior and are nowhere dense is proved for the order
topology of a nontrivial dense linear order. For nonemptiness, for the uniqueness of the dimension
and for the projection of a cell being a cell, `R` is a nonempty dense linear order without
endpoints, so that every fibre of a band is infinite.

## Main definitions

* `TauCeti.OMinimalStructure.IsCell`: `S.IsCell n d C` says that `C ⊆ Rⁿ` is a cell of dimension
  `d`.

## Main results

* `TauCeti.OMinimalStructure.isCell_succ_iff`: a cell of `Rⁿ⁺¹` is a graph or a band over a cell of
  `Rⁿ`. Such a graph or band projects onto its base (`Set.image_tail_graph`,
  `Set.image_tail_band`).
* `TauCeti.OMinimalStructure.IsCell.definable`, `TauCeti.OMinimalStructure.IsCell.nonempty`,
  `TauCeti.OMinimalStructure.IsCell.isLocallyClosed`: cells are definable, nonempty and locally
  closed.
* `TauCeti.OMinimalStructure.IsCell.exists_image_tail`: forgetting coordinate `0` maps a cell onto a
  cell, of the same dimension if the projection is injective on the cell and of dimension one less
  otherwise.
* `TauCeti.OMinimalStructure.IsCell.dim_unique`: a set is a cell of at most one dimension.
* `TauCeti.OMinimalStructure.IsCell.isOpen`: a cell of dimension `n` in `Rⁿ` is open.
* `TauCeti.OMinimalStructure.IsCell.isNowhereDense`: a cell of dimension less than `n` in `Rⁿ` is
  nowhere dense.
* `TauCeti.OMinimalStructure.IsCell.exists_eq_graph_or_exists_isOpen`: a cell is a graph over its
  projection or open in the cylinder over its projection.
* `TauCeti.OMinimalStructure.IsCell.map_tail_nhdsWithin`,
  `TauCeti.OMinimalStructure.IsCell.isOpenMap_imageFactorization_tail`: the projection of a cell
  onto its image is an open map.
* `TauCeti.OMinimalStructure.isCell_univ`, `TauCeti.OMinimalStructure.isCell_singleton`: the whole
  space is a cell of dimension `n`, and a point is a cell of dimension `0`.
* `TauCeti.OMinimalStructure.exists_band_section`: over a nontrivial ordered abelian group with the
  order topology and definable `+`, every band over a definable base admits a continuous definable
  section.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] {S : OMinimalStructure R} {n d e : ℕ}

/-- `S.IsCell n d C` says that `C ⊆ Rⁿ` is a **cell** of dimension `d` (van den Dries, Chapter 3,
§2). A cell of `Rⁿ⁺¹` lies over a cell `D` of `Rⁿ`, and is either the graph of a continuous
definable function on `D` or the band between two such functions `l < u` on `D`, each of which may
be absent (the bound `−∞`, resp. `+∞`). Continuity is read in the given topology of `R`. -/
inductive IsCell (S : OMinimalStructure R) : (n : ℕ) → ℕ → Set (Fin n → R) → Prop
  /-- The whole of `R⁰`, a single point, is a cell of dimension `0`. -/
  | zero : IsCell S 0 0 univ
  /-- The graph of a continuous definable function on a `d`-cell `D ⊆ Rⁿ` is a `d`-cell. -/
  | graph {n d : ℕ} {D : Set (Fin n → R)} (f : (Fin n → R) → R) :
      IsCell S n d D → S.DefinableFunOn f D → ContinuousOn f D →
      IsCell S (n + 1) d {x | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)}
  /-- The band over a `d`-cell `D ⊆ Rⁿ` strictly between two continuous definable functions `l < u`
  on `D`, either of which may be absent, is a `(d + 1)`-cell. -/
  | band {n d : ℕ} {D : Set (Fin n → R)} (l u : Option ((Fin n → R) → R)) :
      IsCell S n d D →
      (∀ f ∈ l, S.DefinableFunOn f D ∧ ContinuousOn f D) →
      (∀ g ∈ u, S.DefinableFunOn g D ∧ ContinuousOn g D) →
      (∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) →
      IsCell S (n + 1) (d + 1)
        {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧ ∀ g ∈ u, x 0 < g (Fin.tail x)}

/-- The only cell of `R⁰` is the whole space, and it has dimension `0`. -/
@[simp]
theorem isCell_zero_iff {C : Set (Fin 0 → R)} : S.IsCell 0 d C ↔ d = 0 ∧ C = univ := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .zero

/-- A cell of `Rⁿ⁺¹` is the graph of a continuous definable function on a cell `D` of `Rⁿ`, or the
band between two such functions `l < u` on `D`, each of which may be absent. -/
theorem isCell_succ_iff {C : Set (Fin (n + 1) → R)} :
    S.IsCell (n + 1) d C ↔
      (∃ (D : Set (Fin n → R)) (f : (Fin n → R) → R), S.IsCell n d D ∧ S.DefinableFunOn f D ∧
        ContinuousOn f D ∧ C = {x : Fin (n + 1) → R | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)}) ∨
      ∃ (e : ℕ) (D : Set (Fin n → R)) (l u : Option ((Fin n → R) → R)), d = e + 1 ∧
        S.IsCell n e D ∧ (∀ f ∈ l, S.DefinableFunOn f D ∧ ContinuousOn f D) ∧
        (∀ g ∈ u, S.DefinableFunOn g D ∧ ContinuousOn g D) ∧
        (∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) ∧
        C = {x : Fin (n + 1) → R | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
          ∀ g ∈ u, x 0 < g (Fin.tail x)} := by
  constructor
  · rintro (_ | ⟨f, hD, hf, hfc⟩ | ⟨l, u, hD, hl, hu, hlu⟩)
    · exact .inl ⟨_, f, hD, hf, hfc, rfl⟩
    · exact .inr ⟨_, _, l, u, rfl, hD, hl, hu, hlu, rfl⟩
  · rintro (⟨D, f, hD, hf, hfc, rfl⟩ | ⟨e, D, l, u, rfl, hD, hl, hu, hlu, rfl⟩)
    · exact .graph f hD hf hfc
    · exact .band l u hD hl hu hlu

/-- The whole space `Rⁿ` is a cell of dimension `n`. -/
@[simp]
theorem isCell_univ (S : OMinimalStructure R) : ∀ n, S.IsCell n n univ
  | 0 => .zero
  | n + 1 => by simpa using IsCell.band none none (isCell_univ S n) (by simp) (by simp) (by simp)

/-- A point is a cell of dimension `0`. -/
@[simp]
theorem isCell_singleton (S : OMinimalStructure R) : ∀ {n} (a : Fin n → R), S.IsCell n 0 {a}
  | 0, a => by simp [eq_univ_iff_forall, Subsingleton.elim _ a]
  | n + 1, a => by
    convert IsCell.graph (fun _ => a 0) (isCell_singleton S (Fin.tail a))
      (definableFunOn_const (S.definable_singleton _) _) continuousOn_const using 1
    ext x
    refine ⟨by rintro rfl; simp, fun ⟨h, h0⟩ => ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [← Fin.cons_self_tail x, h, h0, Fin.cons_self_tail]

namespace IsCell

/-! ### Definability and fibres -/

section Order

/-- The dimension of a cell of `Rⁿ` is at most `n`. -/
theorem dim_le {C : Set (Fin n → R)} (h : S.IsCell n d C) : d ≤ n := by
  induction h with
  | zero => exact le_rfl
  | graph _ _ _ _ ih => exact ih.trans (Nat.le_succ _)
  | band _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih

/-- A cell is definable. -/
theorem definable {C : Set (Fin n → R)} (h : S.IsCell n d C) : S.Definable n C := by
  induction h with
  | zero => exact S.definable_univ 0
  | graph f _ hf _ ih =>
    exact (definableFunOn_apply ih.setOf_tail_mem 0).definable_inter_setOf_eq hf.comp_tail
  | @band n _ D l u _ hl hu _ ih =>
    have h0 := definableFunOn_apply ih.setOf_tail_mem 0
    have hl' : S.Definable (n + 1) {x | Fin.tail x ∈ D ∧ ∀ f ∈ l, f (Fin.tail x) < x 0} := by
      cases l with
      | none => simpa using ih.setOf_tail_mem
      | some f => simpa [ofPred_and] using (hl f rfl).1.comp_tail.definable_inter_setOf_lt h0
    have hu' : S.Definable (n + 1) {x | Fin.tail x ∈ D ∧ ∀ g ∈ u, x 0 < g (Fin.tail x)} := by
      cases u with
      | none => simpa using ih.setOf_tail_mem
      | some g => simpa [ofPred_and] using h0.definable_inter_setOf_lt (hu g rfl).1.comp_tail
    convert hl'.inter hu' using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    tauto

/-- The fibres of a cell over the points of the base are order-connected. -/
theorem ordConnected_setOf_cons_mem {C : Set (Fin (n + 1) → R)} (h : S.IsCell (n + 1) d C)
    (x : Fin n → R) : {t : R | Fin.cons t x ∈ C}.OrdConnected := by
  cases h with
  | graph f _ _ _ =>
    rw [← image_cylinder_sectionSet_domRestrict _ (fun _ : Fin 1 => f) 0]
    exact ordConnected_setOf_cons_mem_of_mem_stackCells
      (image_cylinder_sectionSet_mem_stackCells 0) x
  | band l u _ _ _ hlu =>
    obtain ⟨k, θ, j, -, -, h⟩ := exists_setOf_band_eq_image_cylinder_sectorSet _ hlu
    rw [h]
    exact ordConnected_setOf_cons_mem_of_mem_stackCells
      (image_cylinder_sectorSet_mem_stackCells j) x

end Order

/-! ### Projections and dimension -/

section Projection

variable [Nonempty R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R]

/-- A cell is nonempty. -/
theorem nonempty {C : Set (Fin n → R)} (h : S.IsCell n d C) : C.Nonempty := by
  induction h with
  | zero => exact univ_nonempty
  | @graph _ _ D f _ _ _ ih =>
    rw [← image_tail_graph D f] at ih
    exact ih.of_image
  | band l u _ _ _ hlu ih =>
    rw [← image_tail_band _ hlu] at ih
    exact ih.of_image

/-- Forgetting coordinate `0` maps a cell `C` onto a cell. The dimension stays the same when the
projection is injective on `C`, which happens when `C` is a graph, and drops by one otherwise, which
happens when `C` is a band. -/
theorem exists_image_tail {C : Set (Fin (n + 1) → R)} (h : S.IsCell (n + 1) d C) :
    ∃ e, S.IsCell n e (Fin.tail '' C) ∧
      (InjOn Fin.tail C ∧ d = e ∨ ¬ InjOn Fin.tail C ∧ d = e + 1) := by
  cases h with
  | graph f hD _ _ =>
    refine ⟨d, by rwa [image_tail_graph], .inl ⟨fun x hx y hy hxy => ?_, rfl⟩⟩
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx.2, hy.2, hxy]
  | @band _ e D l u hD _ _ hlu =>
    refine ⟨e, by rwa [image_tail_band _ hlu], .inr ⟨fun hinj => ?_, rfl⟩⟩
    -- The fibre of the band over a point of `D` is infinite.
    obtain ⟨x, hx⟩ := hD.nonempty
    obtain ⟨k, θ, j, hθ, -, h⟩ := exists_setOf_band_eq_image_cylinder_sectorSet _ hlu
    rw [h] at hinj
    obtain ⟨a, ha, b, hb, hab⟩ :=
      ((infinite_setOf_cons_mem_image_cylinder_sectorSet_iff hθ j x).2 hx).nontrivial
    exact hab (Fin.cons_left_injective _ (hinj ha hb (by simp)))

/-- A set is a cell of at most one dimension. -/
theorem dim_unique {C : Set (Fin n → R)} (hd : S.IsCell n d C) (he : S.IsCell n e C) : d = e := by
  induction n generalizing d e with
  | zero => rw [(isCell_zero_iff.1 hd).1, (isCell_zero_iff.1 he).1]
  | succ n ih =>
    obtain ⟨d', hd', hd⟩ := hd.exists_image_tail
    obtain ⟨e', he', he⟩ := he.exists_image_tail
    obtain rfl := ih hd' he'
    grind

end Projection

/-! ### Topology of cells -/

section Topology

variable [OrderClosedTopology R]

/-- A cell is locally closed. -/
theorem isLocallyClosed {C : Set (Fin n → R)} (h : S.IsCell n d C) : IsLocallyClosed C := by
  induction h with
  | zero => exact isOpen_univ.isLocallyClosed
  | graph f _ _ hf ih =>
    rw [← image_cylinder_sectionSet_domRestrict _ (fun _ : Fin 1 => f) 0]
    exact ih.of_mem_stackCells (fun _ => hf.domRestrict)
      (image_cylinder_sectionSet_mem_stackCells 0)
  | band l u _ hl hu hlu ih =>
    obtain ⟨k, θ, j, hθ, -, h⟩ := exists_continuous_setOf_band_eq_image_cylinder_sectorSet _
      (fun f hf => (hl f hf).2) (fun g hg => (hu g hg).2) hlu
    rw [h]
    exact ih.of_mem_stackCells hθ (image_cylinder_sectorSet_mem_stackCells j)

/-- A cell of dimension `n` in `Rⁿ` is open. -/
theorem isOpen {C : Set (Fin n → R)} (h : S.IsCell n n C) : IsOpen C := by
  suffices ∀ {n d} {C : Set (Fin n → R)}, S.IsCell n d C → d = n → IsOpen C from this h rfl
  intro n d C h hd
  induction h with
  | zero => exact isOpen_univ
  | graph f hD _ _ _ => exact absurd hD.dim_le (by omega)
  | @band n _ D l u _ hl hu hlu ih =>
    obtain ⟨k, θ, j, hθ, -, h⟩ := exists_continuous_setOf_band_eq_image_cylinder_sectorSet _
      (fun f hf => (hl f hf).2) (fun g hg => (hu g hg).2) hlu
    have hrange : IsOpen (range (cylinder D)) := by
      rw [range_cylinder]
      exact (ih (by omega)).preimage (f := fun x : Fin (n + 1) → R => Fin.tail x) (by fun_prop)
    rw [h]
    exact isEmbedding_cylinder.isInducing.isOpenMap hrange _ (isOpen_sectorSet hθ j)

/-- A cell of `Rⁿ⁺¹` is the graph of a continuous definable function on its projection, or the image
of an open subset of the cylinder over its projection. -/
theorem exists_eq_graph_or_exists_isOpen {C : Set (Fin (n + 1) → R)} (h : S.IsCell (n + 1) d C) :
    (∃ f, S.DefinableFunOn f (Fin.tail '' C) ∧ ContinuousOn f (Fin.tail '' C) ∧
      C = {x : Fin (n + 1) → R | Fin.tail x ∈ Fin.tail '' C ∧ x 0 = f (Fin.tail x)}) ∨
      ∃ A : Set (Fin.tail '' C × R), IsOpen A ∧ C = cylinder (Fin.tail '' C) '' A := by
  obtain ⟨D, f, -, hf, hfc, rfl⟩ | ⟨-, D, l, u, -, -, hl, hu, hlu, hC⟩ := isCell_succ_iff.1 h
  · rw [image_tail_graph]
    exact .inl ⟨f, hf, hfc, rfl⟩
  · -- If some fibres are empty, the projection is smaller than `D`, and the bounds restrict to it.
    have hsub : Fin.tail '' C ⊆ D := image_subset_iff.2 fun _ hx => (hC.subset hx).1
    obtain ⟨k, θ, j, hθ, -, h⟩ := exists_continuous_setOf_band_eq_image_cylinder_sectorSet _
      (fun f hf => (hl f hf).2.mono hsub) (fun g hg => (hu g hg).2.mono hsub)
      fun f hf g hg y hy => hlu f hf g hg y (hsub hy)
    refine .inr ⟨_, isOpen_sectorSet hθ j, Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
    · exact h.subset ⟨mem_image_of_mem _ hx, (hC.subset hx).2⟩
    · exact hC.superset ⟨hsub (h.superset hx).1, (h.superset hx).2⟩

/-- The projection of a cell onto its image, forgetting coordinate `0`, is an open map: it carries
the neighbourhoods of a point in the cell to the neighbourhoods of its projection in the image. -/
theorem map_tail_nhdsWithin {C : Set (Fin (n + 1) → R)} (h : S.IsCell (n + 1) d C)
    {z : Fin (n + 1) → R} (hz : z ∈ C) :
    map Fin.tail (𝓝[C] z) = 𝓝[Fin.tail '' C] (Fin.tail z) := by
  refine le_antisymm ?_ ?_
  · have htail : Continuous (Fin.tail : (Fin (n + 1) → R) → Fin n → R) := by fun_prop
    exact htail.continuousWithinAt.tendsto_nhdsWithin_image
  -- It suffices to lift the points near `Fin.tail z` to points of `C` near `z`.
  suffices ∃ s : (Fin n → R) → R, s (Fin.tail z) = z 0 ∧
      ContinuousWithinAt s (Fin.tail '' C) (Fin.tail z) ∧
      ∀ᶠ y in 𝓝[Fin.tail '' C] (Fin.tail z), (Fin.cons (s y) y : Fin (n + 1) → R) ∈ C by
    obtain ⟨s, hsz, hs, hsC⟩ := this
    have hlift : Tendsto (fun y => (Fin.cons (s y) y : Fin (n + 1) → R))
        (𝓝[Fin.tail '' C] (Fin.tail z)) (𝓝[C] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hsC⟩
      have h := ContinuousWithinAt.finCons (π := fun _ => R) hs continuousWithinAt_id
      simpa only [ContinuousWithinAt, hsz, id_eq, Fin.cons_self_tail] using h
    simpa [map_map, Function.comp_def] using map_mono (m := Fin.tail) hlift
  cases h with
  | @graph _ _ D f _ _ hf =>
    rw [image_tail_graph]
    refine ⟨f, hz.2.symm, hf _ hz.1, eventually_nhdsWithin_of_forall fun y hy => ?_⟩
    simpa using hy
  | @band _ _ D l u _ hl hu _ =>
    refine ⟨fun _ => z 0, rfl, continuousWithinAt_const, ?_⟩
    have hsub : Fin.tail '' {x : Fin (n + 1) → R | Fin.tail x ∈ D ∧
        (∀ f ∈ l, f (Fin.tail x) < x 0) ∧ ∀ g ∈ u, x 0 < g (Fin.tail x)} ⊆ D :=
      image_subset_iff.2 fun _ hx => hx.1
    have hl' : ∀ᶠ y in 𝓝[D] (Fin.tail z), ∀ f ∈ l, f y < z 0 := by
      cases l with
      | none => simp
      | some f => simpa using ((hl f rfl).2 _ hz.1).eventually_lt_const (hz.2.1 f rfl)
    have hu' : ∀ᶠ y in 𝓝[D] (Fin.tail z), ∀ g ∈ u, z 0 < g y := by
      cases u with
      | none => simp
      | some g => simpa using ((hu g rfl).2 _ hz.1).eventually_const_lt (hz.2.2 g rfl)
    refine Filter.Eventually.filter_mono (nhdsWithin_mono _ hsub) ?_
    filter_upwards [self_mem_nhdsWithin, hl', hu'] with y hy hly huy
    simpa using ⟨hy, hly, huy⟩

/-- The projection of a cell onto its image, forgetting coordinate `0`, is an open map. -/
theorem isOpenMap_imageFactorization_tail {C : Set (Fin (n + 1) → R)}
    (h : S.IsCell (n + 1) d C) :
    IsOpenMap (C.imageFactorization Fin.tail) := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  refine (Filter.map_le_map_iff Subtype.val_injective).mp ?_
  have hz : (C.imageFactorization Fin.tail z).val = Fin.tail z.val :=
    congrFun imageFactorization_eq z
  rw [map_nhds_subtypeVal, hz, Filter.map_map, imageFactorization_eq, ← Filter.map_map,
    map_nhds_subtypeVal]
  exact (h.map_tail_nhdsWithin z.property).ge

end Topology

section Interior

variable [OrderTopology R] [DenselyOrdered R] [Nontrivial R]

/-- A cell of `Rⁿ` with nonempty interior has dimension `n`. -/
theorem dim_eq_of_nonempty_interior {C : Set (Fin n → R)} (h : S.IsCell n d C)
    (hC : (interior C).Nonempty) : d = n := by
  induction h with
  | zero => rfl
  | @graph n d D f _ _ _ _ =>
    -- The vertical line through an interior point would lie in the graph near that point.
    obtain ⟨z, hz⟩ := hC
    have hcont : Continuous fun t : R => (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) := by fun_prop
    have hmem := hcont.continuousAt.preimage_mem_nhds (x := z 0)
      (by simpa using mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨t, ht, htz⟩ := Filter.nonempty_of_mem
      (inter_mem (nhdsWithin_le_nhds (s := {z 0}ᶜ) hmem) self_mem_nhdsWithin)
    have ht' : t = f (Fin.tail z) := by simpa using ht.2
    exact absurd (ht'.trans (interior_subset hz).2.symm) htz
  | @band n d D l u _ _ _ _ ih =>
    -- The horizontal slice through an interior point is a neighbourhood in the base.
    obtain ⟨z, hz⟩ := hC
    have hcont : Continuous fun y : Fin n → R => (Fin.cons (z 0) y : Fin (n + 1) → R) := by
      fun_prop
    refine congrArg (· + 1) (ih ⟨Fin.tail z, interior_maximal (fun y hy => ?_)
      (isOpen_interior.preimage hcont) (by simpa using hz)⟩)
    simpa using (interior_subset hy).1

/-- A cell of `Rⁿ` of dimension less than `n` is nowhere dense. -/
theorem isNowhereDense {C : Set (Fin n → R)}
    (h : S.IsCell n d C) (hd : d < n) : IsNowhereDense C :=
  h.isLocallyClosed.isNowhereDense_iff.2 <| not_nonempty_iff_eq_empty.1 fun hC =>
    hd.ne (h.dim_eq_of_nonempty_interior hC)

end Interior

end IsCell

/-- Over a nontrivial ordered abelian group with the order topology in which `+` is definable,
any band between optional continuous definable functions `l < u` over a definable base `D` admits
a continuous definable section. -/
theorem exists_band_section {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    [Nontrivial R] [TopologicalSpace R] [OrderTopology R] {S : OMinimalStructure R}
    {n : ℕ} (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) {D : Set (Fin n → R)}
    (hD : S.Definable n D) {l u : Option ((Fin n → R) → R)}
    (hl : ∀ f ∈ l, S.DefinableFunOn f D ∧ ContinuousOn f D)
    (hu : ∀ g ∈ u, S.DefinableFunOn g D ∧ ContinuousOn g D)
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    ∃ s : (Fin n → R) → R, S.DefinableFunOn s D ∧ ContinuousOn s D ∧
      ∀ y ∈ D, (∀ f ∈ l, f y < s y) ∧ ∀ g ∈ u, s y < g y := by
  obtain ⟨a, ha⟩ := exists_zero_lt (α := R)
  cases l with
  | none =>
    cases u with
    | none => exact ⟨fun _ => 0, definableFunOn_const hD 0, continuousOn_const, by simp⟩
    | some g =>
      obtain ⟨hg, hgc⟩ := hu g rfl
      refine ⟨fun y => g y + (-a), hg.add hadd (definableFunOn_const hD (-a)),
        hgc.add continuousOn_const, fun _ _ => by simp [ha]⟩
  | some f =>
    obtain ⟨hf, hfc⟩ := hl f rfl
    cases u with
    | none =>
      refine ⟨fun y => f y + a, hf.add hadd (definableFunOn_const hD a),
        hfc.add continuousOn_const, fun _ _ => by simp [ha]⟩
    | some g =>
      obtain ⟨hg, hgc⟩ := hu g rfl
      let e : R ≃o R := StrictMono.orderIsoOfSurjective (fun x : R => x + x)
        (fun _ _ h => add_lt_add h h) fun y => by
          obtain ⟨x, hx⟩ := exists_nsmul_eq_of_definable_add hadd two_ne_zero y
          exact ⟨x, by simpa [two_nsmul] using hx⟩
      have he (x : R) : e x = x + x := congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) x
      have hdef : S.DefinableFunOn (fun y => e.symm (f y + g y)) D := by
        rw [definableFunOn_iff_tail]
        have h0 := definableFunOn_apply hD.setOf_tail_mem 0
        convert (h0.add hadd h0).definable_inter_setOf_eq (hf.add hadd hg).comp_tail using 1
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
        intro _
        rw [e.eq_symm_apply, he]
      refine ⟨fun y => e.symm (f y + g y), hdef,
        e.symm.continuous.comp_continuousOn (hfc.add hgc), fun y hy => ?_⟩
      have hfg := hlu f rfl g rfl y hy
      simp only [Option.mem_def, Option.some.injEq]
      refine ⟨fun _ h => ?_, fun _ h => ?_⟩
      · exact h ▸ e.lt_symm_apply.2 (by rw [he]; exact add_lt_add_of_le_of_lt le_rfl hfg)
      · exact h ▸ e.symm_apply_lt.2 (by rw [he]; exact add_lt_add_of_lt_of_le hfg le_rfl)

end TauCeti.OMinimalStructure
