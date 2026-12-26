/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircle.Basic
import all TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircle.Basic
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional.Arc
import all TauCeti.Geometry.Manifold.Boundary.OneDimensional.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import TauCeti.Dynamics.PeriodicPts.FinRotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Orbit cover and assembly of a cyclic chart-arc decomposition

For a compact connected boundaryless one-manifold `M` with cut data `D` and a base end `ω₀`, the
orbit of the cyclic successor `D.nextEnd` gives finitely many arcs `orbitArc i` and points
`orbitPoint i`. The orbit API consists of the ends `orb i = (D.nextEnd)^[i] ω₀`, their points
`orbitPoint i`, their arcs `orbitArc i`, the arcs together with their starting points
`orbitPiece i`, and the union `orbitSet` of all pieces. These orbit definitions and lemmas are
private and supply the cover input for a `CycleDecomposition`.

We prove that `orbitSet` is open, closed and nonempty; connectedness of `M` then gives
`orbitSet = univ`. Consequently every cut point and every arc occurs in the orbit, the orbit
points are pairwise distinct and the orbit arcs are pairwise disjoint. Separately, `hbd` and
`CutData.not_subset_and_subset` imply that the cyclic successor has minimal period at least two.

This file also assembles a `CycleDecomposition M` from a cut datum `D`, `hB` (finiteness of the
boundary), `hbd` (the boundary is empty) and a base end `ω0`. The index set, points, arcs, cover,
injectivity, disjointness, closure, neighbourhood and `two_le_n` fields are proved from the orbit
cover above. The closed-arc parametrization `arcHomeo` is built here from an oriented chart of
each orbit arc: when `p i` is the supremum endpoint of the raw chart, the chart is reflected with
`TauCeti.EuclideanHalfSpace.reflectChart` and the interval and coordinate data are transported by
`TauCeti.IsArcIn.reflect` and `TauCeti.IsArcIn.reflect_coord_image`. For each orbit arc,
`exists_oriented_orbitArc` produces the homeomorphism from the closure of the arc to the unit
interval and the two endpoint laws at once.

This gives a cyclic chart-arc decomposition of a compact connected boundaryless one-manifold.
The circle homeomorphism `M ≃ₜ Circle` is not proved here; the file stops at the existence of
a `CycleDecomposition`.
-/

public section

open Set Topology Filter
open scoped Manifold unitInterval
open TauCeti.EuclideanHalfSpace
open OpenPartialHomeomorph

namespace TauCeti

noncomputable section

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] [T2Space M]

/-- The `i`-th end of the orbit of `ω0` under the cyclic successor. -/
private noncomputable def orb (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : D.Ends hB.toFinset :=
  (D.nextEnd hB)^[i.val] ω0

private lemma orb_def (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orb hB ω0 i = (D.nextEnd hB)^[i.val] ω0 := rfl

/-- The point of `P` underlying the `i`-th end of the orbit. -/
private def orbitPoint (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : M :=
  endPoint (D.orb hB ω0 i).val

private lemma orbitPoint_def (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i = endPoint (D.orb hB ω0 i).val := rfl

/-- The arc of the `i`-th end of the orbit. -/
private def orbitArc (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : Set M :=
  D.arcOf (D.orb hB ω0 i).val

private lemma orbitArc_def (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitArc hB ω0 i = D.arcOf (D.orb hB ω0 i).val := rfl

/-- The `i`-th arc together with its starting point. -/
private def orbitPiece (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : Set M :=
  D.orbitArc hB ω0 i ∪ {D.orbitPoint hB ω0 i}

private lemma orbitPiece_def (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPiece hB ω0 i = D.orbitArc hB ω0 i ∪ {D.orbitPoint hB ω0 i} := rfl

/-- The union of the orbit arcs and their endpoints. -/
private def orbitSet (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : Set M :=
  ⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i

private lemma orbitSet_def (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    D.orbitSet hB ω0 =
      ⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i := rfl

@[simp]
private lemma mem_orbitPiece_iff (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) {x : M} :
    x ∈ D.orbitPiece hB ω0 i ↔ x ∈ D.orbitArc hB ω0 i ∨ x = D.orbitPoint hB ω0 i := by
  rw [orbitPiece_def, Set.mem_union, Set.mem_singleton_iff]

@[simp]
private lemma mem_orbitSet_iff (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) {x : M} :
    x ∈ D.orbitSet hB ω0 ↔
      ∃ i, x ∈ D.orbitArc hB ω0 i ∨ x = D.orbitPoint hB ω0 i := by
  rw [orbitSet_def, Set.mem_iUnion]
  exact exists_congr fun i => mem_orbitPiece_iff D hB ω0 i

private lemma orb_injective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : Function.Injective (D.orb hB ω0) := by
  intro i j hij
  have h := Function.iterate_injOn_Iio_minimalPeriod (f := D.nextEnd hB) (x := ω0)
    (show i.val ∈ Iio (Function.minimalPeriod (D.nextEnd hB) ω0) from i.isLt)
    (show j.val ∈ Iio (Function.minimalPeriod (D.nextEnd hB) ω0) from j.isLt) hij
  exact Fin.ext h

@[simp]
private lemma orb_finRotate (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orb hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i) =
      D.nextEnd hB (D.orb hB ω0 i) := by
  simpa only [orb_def] using
    (Function.iterate_finRotate (D.nextEnd hB) ω0 rfl i).symm

@[simp]
private lemma nextEnd_orb_finRotate_symm (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.nextEnd hB (D.orb hB ω0
        ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i)) = D.orb hB ω0 i := by
  simpa only [orb_def, Equiv.apply_symm_apply] using
    Function.iterate_finRotate (D.nextEnd hB) ω0 rfl
      ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i)

private lemma orbitArc_subset_compl_P (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitArc hB ω0 i ⊆ D.Pᶜ := by
  rw [orbitArc_def]
  exact D.arcOf_subset_compl_P (D.orb hB ω0 i).val

/-- The point of the `i`-th end lies in the cut set. -/
private lemma orbitPoint_mem_P (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i ∈ D.P := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  rw [orbitPoint_def]
  exact D.endPoint_mem_P hBempty (D.orb hB ω0 i)

/-- No orbit point lies in any orbit arc. -/
private lemma orbitPoint_notMem_orbitArc (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset)
    (i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i ∉ D.orbitArc hB ω0 j := by
  intro hmem
  exact (D.orbitArc_subset_compl_P hB ω0 j hmem) (D.orbitPoint_mem_P hB hbd ω0 i)

/-- Each orbit arc is open. -/
private lemma isOpen_orbitArc (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    IsOpen (D.orbitArc hB ω0 i) := by
  obtain ⟨e, α, β, h⟩ := D.arc (D.base (D.orb hB ω0 i).val)
    (D.base_notMem (fun y hy => hB.mem_toFinset.1 hy) (D.orb hB ω0 i).property)
  rw [orbitArc_def, CutData.arcOf_def]
  exact h.isOpen

/-- The closure of an orbit arc is contained in the arc and its two endpoints. -/
private lemma closure_orbitArc_subset (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    closure (D.orbitArc hB ω0 i) ⊆
      D.orbitArc hB ω0 i ∪
        {D.orbitPoint hB ω0 i,
          D.orbitPoint hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i)} := by
  have h := D.closure_arcOf_subset hB (D.orb hB ω0 i)
  rw [← D.orb_finRotate hB ω0 i] at h
  rw [orbitArc_def, orbitPoint_def, orbitPoint_def]
  exact h

/-- The flipped end of the `i`-th orbit end is the other end of the predecessor arc. -/
private lemma flipEnds_orb (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.flipEnds (D.orb hB ω0 i) =
      D.otherEnd hB (D.orb hB ω0
        ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i)) := by
  rw [← D.nextEnd_orb_finRotate_symm hB ω0 i]
  exact D.flipEnds_nextEnd hB _

/-- The two arcs adjacent to `orbitPoint i` together with the point itself form a neighbourhood
of `orbitPoint i`. -/
private lemma orbitArc_union_orbitArc_union_singleton_mem_nhds (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    (D.orbitArc hB ω0 ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i) ∪
        D.orbitArc hB ω0 i ∪ {D.orbitPoint hB ω0 i}) ∈ 𝓝 (D.orbitPoint hB ω0 i) := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  set p := D.orbitPoint hB ω0 i with hpdef
  have hp : p ∈ D.P := D.orbitPoint_mem_P hB hbd ω0 i
  have hs := D.sides p hp
  obtain ⟨c, -, hJc, hJflip⟩ := D.exists_side_and_flip_subset_arcOf hBempty (D.orb hB ω0 i)
  have hJc' : D.J p c ⊆ D.orbitArc hB ω0 i := by
    rw [hpdef, orbitPoint_def, orbitArc_def]
    exact hJc
  have hJother : D.J p (!c) ⊆
      D.orbitArc hB ω0 ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i) := by
    rw [D.flipEnds_orb hB ω0 i, D.arcOf_otherEnd hB] at hJflip
    rw [hpdef, orbitPoint_def, orbitArc_def]
    exact hJflip
  have hcover : D.J p true ∪ D.J p false ⊆
      D.orbitArc hB ω0 ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i) ∪
        D.orbitArc hB ω0 i := by
    cases c with
    | false =>
        intro y hy
        rcases hy with h | h
        · exact Or.inl (by simpa using hJother h)
        · exact Or.inr (hJc' h)
    | true =>
        intro y hy
        rcases hy with h | h
        · exact Or.inr (hJc' h)
        · exact Or.inl (by simpa using hJother h)
  have hNsub : D.N p ⊆
      D.orbitArc hB ω0 ((finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i) ∪
        D.orbitArc hB ω0 i ∪ {p} := by
    intro y hy
    by_cases hyp : y = p
    · rw [hyp]
      exact Or.inr rfl
    · have hy' := hs.diff_subset ⟨hy, fun h => hyp (by simpa using h)⟩
      rcases hcover hy' with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
  exact Filter.mem_of_superset (hs.isOpen.mem_nhds hs.mem_nhds) hNsub

/-- The union of the orbit arcs and their endpoints is open. -/
private lemma isOpen_orbitSet (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset) :
    IsOpen (D.orbitSet hB ω0) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [mem_orbitSet_iff] at hx
  obtain ⟨i, hxi | rfl⟩ := hx
  · refine Filter.mem_of_superset ((D.isOpen_orbitArc hB ω0 i).mem_nhds hxi) ?_
    intro y hy
    rw [mem_orbitSet_iff]
    exact ⟨i, Or.inl hy⟩
  · refine Filter.mem_of_superset
      (D.orbitArc_union_orbitArc_union_singleton_mem_nhds hB hbd ω0 i) ?_
    intro y hy
    rw [mem_orbitSet_iff]
    rcases hy with (hy | hy) | hy
    · exact ⟨(finRotate (Function.minimalPeriod (D.nextEnd hB) ω0)).symm i, Or.inl hy⟩
    · exact ⟨i, Or.inl hy⟩
    · exact ⟨i, Or.inr hy⟩

/-- The union of the orbit arcs and their endpoints is closed. -/
private lemma isClosed_orbitSet (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    IsClosed (D.orbitSet hB ω0) := by
  rw [← closure_subset_iff_isClosed, orbitSet_def]
  rw [closure_iUnion_of_finite]
  intro x hx
  rw [Set.mem_iUnion] at hx ⊢
  obtain ⟨i, hxi⟩ := hx
  rw [orbitPiece_def, closure_union, closure_singleton] at hxi
  rcases hxi with hxK | hxpt
  · have hsub := D.closure_orbitArc_subset hB ω0 i hxK
    rcases hsub with h | h
    · exact ⟨i, (D.mem_orbitPiece_iff hB ω0 i).2 (Or.inl h)⟩
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with hx | hx
      · exact ⟨i, (D.mem_orbitPiece_iff hB ω0 i).2 (Or.inr hx)⟩
      · exact ⟨finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i,
          (D.mem_orbitPiece_iff hB ω0 _).2 (Or.inr hx)⟩
  · have hxpt' : x = D.orbitPoint hB ω0 i := by simpa using hxpt
    exact ⟨i, (D.mem_orbitPiece_iff hB ω0 i).2 (Or.inr hxpt')⟩

private lemma orbitSet_nonempty (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : (D.orbitSet hB ω0).Nonempty := by
  have hn : 0 < Function.minimalPeriod (D.nextEnd hB) ω0 := D.minimalPeriod_nextEnd_pos hB ω0
  refine ⟨D.orbitPoint hB ω0 ⟨0, hn⟩, ?_⟩
  rw [mem_orbitSet_iff]
  exact ⟨⟨0, hn⟩, Or.inr rfl⟩

/-- If `D.flipEnds ω0` lies in the same cycle of the cyclic successor as `ω0`, so does
`D.flipEnds ((D.nextEnd hB)^[k] ω0)` for every `k`. -/
private lemma sameCycle_flipEnds_iterate_nextEnd (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (hx : Equiv.Perm.SameCycle
      (Equiv.ofBijective (D.nextEnd hB) (D.nextEnd_bijective hB)) ω0 (D.flipEnds ω0)) :
    ∀ k : ℕ, Equiv.Perm.SameCycle
      (Equiv.ofBijective (D.nextEnd hB) (D.nextEnd_bijective hB)) ω0
      (D.flipEnds ((D.nextEnd hB)^[k] ω0)) := by
  intro k
  apply (Equiv.Perm.sameCycle_pow_right (n := k)).1
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.coe_ofBijective]
  rw [D.iterate_nextEnd_flipEnds_iterate_nextEnd hB k ω0]
  exact hx

/-- The point of the `(finRotate n i)`-th end is the point of the other end of the `i`-th arc. -/
private lemma orbitPoint_finRotate (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i) =
      endPoint (D.otherEnd hB (D.orb hB ω0 i)).val := by
  have h1 : D.orb hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i) =
      D.flipEnds (D.otherEnd hB (D.orb hB ω0 i)) := by
    rw [D.orb_finRotate hB ω0 i, D.nextEnd_def]
  rw [orbitPoint_def, h1, endPoint_flipEnds]

/-- The starting point of an orbit arc lies in the closure of the arc. -/
private lemma orbitPoint_mem_closure_orbitArc (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i ∈ closure (D.orbitArc hB ω0 i) := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  obtain ⟨c, -, hJ⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
  have hp : endPoint (D.orb hB ω0 i).val ∈ D.P := D.endPoint_mem_P hBempty _
  have hcl := closure_mono hJ ((D.sides _ hp).mem_closure c)
  rw [orbitPoint_def, orbitArc_def]
  exact hcl

/-- The ending point of an orbit arc lies in the closure of the arc. -/
private lemma orbitPoint_finRotate_mem_closure_orbitArc (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i) ∈
      closure (D.orbitArc hB ω0 i) := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  rw [D.orbitPoint_finRotate hB ω0 i]
  obtain ⟨c, -, hJ⟩ := D.exists_side_of_end hBempty (D.otherEnd hB (D.orb hB ω0 i))
  have hp : endPoint (D.otherEnd hB (D.orb hB ω0 i)).val ∈ D.P := D.endPoint_mem_P hBempty _
  have hcl := closure_mono hJ ((D.sides _ hp).mem_closure c)
  rw [D.arcOf_otherEnd hB] at hcl
  rw [orbitArc_def]
  exact hcl

/-- The cyclic orbit has at least two arcs. -/
private lemma two_le_minimalPeriod_nextEnd (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset) :
    2 ≤ Function.minimalPeriod (D.nextEnd hB) ω0 := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  let n := Function.minimalPeriod (D.nextEnd hB) ω0
  have hn : 0 < n := D.minimalPeriod_nextEnd_pos hB ω0
  have hne1 : n ≠ 1 := by
    intro h1
    have hfix : D.nextEnd hB ω0 = ω0 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1
    have hother : D.otherEnd hB ω0 = D.flipEnds ω0 := by
      have h := congrArg D.flipEnds hfix
      rwa [D.flipEnds_nextEnd hB ω0] at h
    have harc : D.arcOf (D.otherEnd hB ω0).val = D.arcOf ω0.val :=
      D.arcOf_otherEnd hB ω0
    have hp : endPoint ω0.val ∈ D.P := D.endPoint_mem_P hBempty ω0
    obtain ⟨c, -, hJc, hJflip⟩ := D.exists_side_and_flip_subset_arcOf hBempty ω0
    have hJflip' : D.J (endPoint ω0.val) (!c) ⊆ D.arcOf ω0.val := by
      rw [← hother] at hJflip
      rw [harc] at hJflip
      exact hJflip
    obtain ⟨e0, α0, β0, hArc0⟩ := D.arc (D.base ω0.val)
      (D.base_notMem (fun y hy => hB.mem_toFinset.1 hy) ω0.property)
    have hArc : IsArcIn e0 α0 β0 (D.arcOf ω0.val) := by
      rw [CutData.arcOf_def]
      exact hArc0
    have hpnot : endPoint ω0.val ∉ D.arcOf ω0.val := by
      intro hmem
      exact (D.arcOf_subset_compl_P ω0.val hmem) hp
    cases c with
    | false =>
        exact D.not_subset_and_subset hp hArc hpnot hJflip' hJc
    | true =>
        exact D.not_subset_and_subset hp hArc hpnot hJc hJflip'
  omega

variable [ConnectedSpace M]

/-- The union of the orbit arcs and their endpoints covers `M`. -/
private lemma orbitSet_eq_univ (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset) :
    D.orbitSet hB ω0 = univ :=
  IsClopen.eq_univ ⟨D.isClosed_orbitSet hB ω0, D.isOpen_orbitSet hB hbd ω0⟩
    (D.orbitSet_nonempty hB ω0)

/-- A point of `M` lies in an orbit arc or equals an orbit point. -/
private lemma exists_mem_orbitArc_or_eq_orbitPoint (D : CutData M)
    (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset) (x : M) :
    ∃ i, x ∈ D.orbitArc hB ω0 i ∨ x = D.orbitPoint hB ω0 i := by
  have hx : x ∈ D.orbitSet hB ω0 := by
    rw [D.orbitSet_eq_univ hbd hB ω0]
    exact mem_univ x
  rwa [mem_orbitSet_iff] at hx

/-- Every cut point is an orbit point. -/
private lemma exists_orbitPoint_of_mem_P (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset) {p : M} (hp : p ∈ D.P) :
    ∃ i, D.orbitPoint hB ω0 i = p := by
  obtain ⟨i, hxi | hxi⟩ := D.exists_mem_orbitArc_or_eq_orbitPoint hbd hB ω0 p
  · exact absurd hp (D.orbitArc_subset_compl_P hB ω0 i hxi)
  · exact ⟨i, hxi.symm⟩

/-- If two distinct indices have the same orbit point, the cyclic orbit is all of the ends. -/
private lemma single_orbit_of_orbitPoint_eq (D : CutData M)
    (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset)
    {i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)} (hij : i ≠ j)
    (hp : D.orbitPoint hB ω0 i = D.orbitPoint hB ω0 j) :
    ∀ ω : D.Ends hB.toFinset, ∃ k : ℕ, (D.nextEnd hB)^[k] ω0 = ω := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  have hOrbit_inj := D.orb_injective hB ω0
  have hne_orb : D.orb hB ω0 i ≠ D.orb hB ω0 j := fun h => hij (hOrbit_inj h)
  have hp' : endPoint (D.orb hB ω0 i).val = endPoint (D.orb hB ω0 j).val := by
    simpa only [orbitPoint_def] using hp
  have hflip : D.flipEnds (D.orb hB ω0 i) = D.orb hB ω0 j :=
    D.flipEnds_eq_of_endPoint_eq hBempty hp' hne_orb
  have hτ0 : Equiv.Perm.SameCycle
      (Equiv.ofBijective (D.nextEnd hB) (D.nextEnd_bijective hB)) ω0 (D.flipEnds ω0) := by
    have h2 : (D.nextEnd hB)^[i.val] (D.flipEnds (D.orb hB ω0 i)) = D.flipEnds ω0 := by
      simpa only [orb_def] using D.iterate_nextEnd_flipEnds_iterate_nextEnd hB i.val ω0
    rw [hflip] at h2
    have hiter : (D.nextEnd hB)^[i.val + j.val] ω0 = D.flipEnds ω0 := by
      rw [Function.iterate_add_apply]
      simpa only [orb_def] using h2
    refine ⟨(i.val + j.val : ℕ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, Equiv.coe_ofBijective]
    exact hiter
  -- Each end `ω` is either `orb m` for the orbit point `m` under it, or its flip; in the latter
  -- case `sameCycle_flipEnds_iterate_nextEnd` puts the flip in the orbit.
  intro ω
  obtain ⟨p, c, hωp⟩ := D.exists_inl_of_mem_ends hBempty ω.property
  have hpP : p ∈ D.P := (D.inl_mem_ends_iff (B := hB.toFinset)).1 (hωp ▸ ω.property)
  obtain ⟨m, hm⟩ := D.exists_orbitPoint_of_mem_P hbd hB ω0 hpP
  by_cases hEq : ω = D.orb hB ω0 m
  · exact ⟨m.val, by simpa only [orb_def] using hEq.symm⟩
  · have hp'' : endPoint ω.val = endPoint (D.orb hB ω0 m).val := by
      rw [hωp, endPoint_inl, ← hm, orbitPoint_def]
    have hflipω : D.flipEnds ω = D.orb hB ω0 m :=
      D.flipEnds_eq_of_endPoint_eq hBempty hp'' hEq
    have hωflip : ω = D.flipEnds (D.orb hB ω0 m) := by
      rw [← hflipω]
      exact (D.flipEnds_involutive ω).symm
    have hmem : Equiv.Perm.SameCycle
        (Equiv.ofBijective (D.nextEnd hB) (D.nextEnd_bijective hB)) ω0
        (D.flipEnds (D.orb hB ω0 m)) := by
      rw [orb_def]
      exact D.sameCycle_flipEnds_iterate_nextEnd hB ω0 hτ0 m.val
    obtain ⟨k, hk⟩ := hmem.exists_nat_pow_eq
    refine ⟨k, ?_⟩
    have hk' : (D.nextEnd hB)^[k] ω0 = D.flipEnds (D.orb hB ω0 m) := by
      rw [← Equiv.coe_ofBijective (D.nextEnd hB) (D.nextEnd_bijective hB),
        Equiv.Perm.iterate_eq_pow]
      exact hk
    rw [hk', hωflip]

/-- The orbit points are pairwise distinct. -/
private lemma orbitPoint_injective (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset) :
    Function.Injective (D.orbitPoint hB ω0) := by
  intro i j hij
  by_contra hne
  exact D.not_single_orbit hB hbd ω0
    (D.single_orbit_of_orbitPoint_eq hbd hB ω0 hne hij)

/-- Orbit arcs with distinct indices are distinct. -/
private lemma orbitArc_inj (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset)
    (i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitArc hB ω0 i = D.orbitArc hB ω0 j ↔ i = j := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  constructor
  · intro h
    by_contra hij
    let n := Function.minimalPeriod (D.nextEnd hB) ω0
    have hne : D.orb hB ω0 j ≠ D.orb hB ω0 i :=
      fun he => hij (D.orb_injective hB ω0 he.symm)
    have harc : D.arcOf (D.orb hB ω0 j).val = D.arcOf (D.orb hB ω0 i).val := by
      rw [orbitArc_def, orbitArc_def] at h
      exact h.symm
    have hother : D.orb hB ω0 j = D.otherEnd hB (D.orb hB ω0 i) := by
      apply Subtype.ext
      exact D.eq_otherEnd_of_mem hB (D.orb hB ω0 i) (D.orb hB ω0 j).property harc
        (fun h => hne (Subtype.ext h))
    have hp : D.orbitPoint hB ω0 j = D.orbitPoint hB ω0 (finRotate n i) := by
      rw [orbitPoint_def, hother, ← D.orbitPoint_finRotate hB ω0 i, orbitPoint_def]
    have hj : j = finRotate n i := D.orbitPoint_injective hbd hB ω0 hp
    have h1 : D.orb hB ω0 (finRotate n i) = D.otherEnd hB (D.orb hB ω0 i) := by
      rw [← hj]
      exact hother
    have h2 : D.otherEnd hB (D.orb hB ω0 i) =
        D.flipEnds (D.nextEnd hB (D.orb hB ω0 i)) :=
      (D.flipEnds_nextEnd hB (D.orb hB ω0 i)).symm
    have h3 : D.nextEnd hB (D.orb hB ω0 i) = D.orb hB ω0 (finRotate n i) :=
      (D.orb_finRotate hB ω0 i).symm
    have hfix : D.orb hB ω0 (finRotate n i) =
        D.flipEnds (D.orb hB ω0 (finRotate n i)) := by
      calc D.orb hB ω0 (finRotate n i)
          = D.otherEnd hB (D.orb hB ω0 i) := h1
        _ = D.flipEnds (D.nextEnd hB (D.orb hB ω0 i)) := h2
        _ = D.flipEnds (D.orb hB ω0 (finRotate n i)) := by rw [h3]
    exact D.flipEnds_ne hBempty _ hfix.symm
  · intro h; rw [h]

/-- Distinct orbit arcs are disjoint. -/
private lemma orbitArc_disjoint (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset)
    {i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)} (hij : i ≠ j) :
    Disjoint (D.orbitArc hB ω0 i) (D.orbitArc hB ω0 j) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  have h1 : D.arcOf (D.orb hB ω0 i).val = connectedComponentIn D.Pᶜ y := by
    rw [CutData.arcOf_def]
    apply connectedComponentIn_eq
    rw [orbitArc_def, CutData.arcOf_def] at hyi
    exact hyi
  have h2 : D.arcOf (D.orb hB ω0 j).val = connectedComponentIn D.Pᶜ y := by
    rw [CutData.arcOf_def]
    apply connectedComponentIn_eq
    rw [orbitArc_def, CutData.arcOf_def] at hyj
    exact hyj
  have harc : D.orbitArc hB ω0 i = D.orbitArc hB ω0 j := by
    rw [orbitArc_def, orbitArc_def]
    exact h1.trans h2.symm
  exact hij ((D.orbitArc_inj hbd hB ω0 i j).1 harc)

omit [ConnectedSpace M] in
/-- An end whose arc is `K` has its underlying point in the source of any chart of `K`, at an
endpoint of the coordinate interval. -/
private lemma endPoint_mem_source_end (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω : D.Ends hB.toFinset)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (hArc : IsArcIn e α β K) (hK : D.arcOf ω.val = K) :
    endPoint ω.val ∈ e.source ∧
      ((e (endPoint ω.val)).val 0 = sInf ((fun z => (e z).val 0) '' K) ∨
        (e (endPoint ω.val)).val 0 = sSup ((fun z => (e z).val 0) '' K)) := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  have hKP : Disjoint K D.P := by
    rw [← hK]
    exact subset_compl_iff_disjoint_right.1 (D.arcOf_subset_compl_P ω.val)
  obtain ⟨c, hω, -⟩ := D.exists_side_of_end hBempty ω
  have hK' : D.arcOf (.inl (endPoint ω.val, c)) = K := by
    rw [← hω]
    exact hK
  have h := D.inl_end hArc hKP (D.endPoint_mem_P hBempty ω) hK'
  exact ⟨h.2.1, h.2.2.2⟩

omit [ConnectedSpace M] in
/-- The starting point of an orbit arc lies in the source of any chart of the arc, at an
endpoint of the coordinate interval. -/
private lemma orbitPoint_mem_source_end (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0))
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ}
    (hArc : IsArcIn e α β (D.orbitArc hB ω0 i)) :
    D.orbitPoint hB ω0 i ∈ e.source ∧
      ((e (D.orbitPoint hB ω0 i)).val 0 =
          sInf ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i) ∨
        (e (D.orbitPoint hB ω0 i)).val 0 =
          sSup ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i)) := by
  have h := D.endPoint_mem_source_end hB hbd (D.orb hB ω0 i) hArc (by rw [orbitArc_def])
  simpa only [orbitPoint_def] using h

omit [ConnectedSpace M] in
/-- The endpoint following an orbit arc lies in the source of any chart of the arc, at an
endpoint of the coordinate interval. -/
private lemma orbitPoint_finRotate_mem_source_end (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0))
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ}
    (hArc : IsArcIn e α β (D.orbitArc hB ω0 i)) :
    D.orbitPoint hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i) ∈ e.source ∧
      ((e (D.orbitPoint hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i))).val 0 =
          sInf ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i) ∨
        (e (D.orbitPoint hB ω0
            (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i))).val 0 =
          sSup ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i)) := by
  have h := D.endPoint_mem_source_end hB hbd (D.otherEnd hB (D.orb hB ω0 i)) hArc
    (by rw [D.arcOf_otherEnd hB, orbitArc_def])
  simpa only [← D.orbitPoint_finRotate hB ω0 i] using h

/-- The two endpoints of an orbit arc take the two opposite ends of its coordinate interval. -/
private lemma orbitArc_endpoints_coord (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0))
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ}
    (hArc : IsArcIn e α β (D.orbitArc hB ω0 i)) :
    ((e (D.orbitPoint hB ω0 i)).val 0 =
          sInf ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i) ∧
        (e (D.orbitPoint hB ω0
            (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i))).val 0 =
          sSup ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i)) ∨
      ((e (D.orbitPoint hB ω0 i)).val 0 =
          sSup ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i) ∧
        (e (D.orbitPoint hB ω0
            (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i))).val 0 =
          sInf ((fun z => (e z).val 0) '' D.orbitArc hB ω0 i)) := by
  have hp := D.orbitPoint_mem_source_end hB hbd ω0 i hArc
  have hq := D.orbitPoint_finRotate_mem_source_end hB hbd ω0 i hArc
  have hpq : D.orbitPoint hB ω0 (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i) ≠
      D.orbitPoint hB ω0 i := by
    have hn2 : 2 ≤ Function.minimalPeriod (D.nextEnd hB) ω0 :=
      D.two_le_minimalPeriod_nextEnd hB hbd ω0
    intro h
    exact Fin.finRotate_ne_self (by omega) i (D.orbitPoint_injective hbd hB ω0 h)
  have hcoord_ne : (e (D.orbitPoint hB ω0
        (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i))).val 0 ≠
      (e (D.orbitPoint hB ω0 i)).val 0 :=
    fun hc => hpq (injOn_coord hq.1 hp.1 hc)
  rcases hp.2 with hp | hp <;> rcases hq.2 with hq | hq
  · exact (hcoord_ne (hq.trans hp.symm)).elim
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hq⟩
  · exact (hcoord_ne (hq.trans hp.symm)).elim

/-- For each orbit arc there is a parametrization of its closure by the unit interval, built from
an oriented chart, whose inverse sends `0` to `p i` and `1` to `p (finRotate n i)`. -/
private lemma exists_oriented_orbitArc (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    ∃ h : closure (D.orbitArc hB ω0 i) ≃ₜ unitInterval,
      ((h.symm 0 : M) = D.orbitPoint hB ω0 i) ∧
      ((h.symm 1 : M) = D.orbitPoint hB ω0
        (finRotate (Function.minimalPeriod (D.nextEnd hB) ω0) i)) := by
  classical
  let n := Function.minimalPeriod (D.nextEnd hB) ω0
  let p := D.orbitPoint hB ω0 i
  let q := D.orbitPoint hB ω0 (finRotate n i)
  obtain ⟨e, α, β, hArc0⟩ := D.arc (D.base (D.orb hB ω0 i).val)
    (D.base_notMem (fun y hy => hB.mem_toFinset.1 hy) (D.orb hB ω0 i).property)
  let coordImage : Set ℝ := (fun z => (e z).val 0) '' D.orbitArc hB ω0 i
  let a0 : ℝ := sInf coordImage
  let b0 : ℝ := sSup coordImage
  have hArc : IsArcIn e a0 b0 (D.orbitArc hB ω0 i) := by
    simpa only [orbitArc_def, CutData.arcOf_def, coordImage, a0, b0] using IsArcIn.sInf_sSup hArc0
  have ha0_pos : 0 < a0 := by
    simpa only [coordImage, a0] using IsArcIn.sInf_pos hArc (by simp [hbd])
  have himg : (fun z => (e z).val 0) '' D.orbitArc hB ω0 i = Ioo a0 b0 :=
    hArc.coord_image_eq_Ioo (hArc.coord_pos_of_disjoint_boundary (by simp [hbd]))
  have himg' : Set.range (fun z : D.orbitArc hB ω0 i => (e z).val 0) = Ioo a0 b0 :=
    (Set.image_eq_range (fun z : M => (e z).val 0) (D.orbitArc hB ω0 i)).symm.trans himg
  have hp_mem : p ∈ closure (D.orbitArc hB ω0 i) :=
    D.orbitPoint_mem_closure_orbitArc hB hbd ω0 i
  have hq_mem : q ∈ closure (D.orbitArc hB ω0 i) :=
    D.orbitPoint_finRotate_mem_closure_orbitArc hB hbd ω0 i
  have hclosure_sub : closure (D.orbitArc hB ω0 i) ⊆ D.orbitArc hB ω0 i ∪ {p, q} :=
    D.closure_orbitArc_subset hB ω0 i
  have hends' : ((e p).val 0 = a0 ∧ (e q).val 0 = b0) ∨
      ((e p).val 0 = b0 ∧ (e q).val 0 = a0) := by
    simpa only [p, q, n, a0, b0, coordImage] using D.orbitArc_endpoints_coord hB hbd ω0 i hArc
  rcases hends' with ⟨hp_a, hq_b⟩ | ⟨hp_b, hq_a⟩
  · -- The chart `e` is already oriented: `p` has coordinate `a0` and `q` has coordinate `b0`.
    exact ⟨hArc.homeomorphUnitIntervalOfRange himg' hp_mem hq_mem hp_a hq_b hclosure_sub,
      hArc.homeomorphUnitIntervalOfRange_symm_zero himg' hp_mem hq_mem hp_a hq_b hclosure_sub,
      hArc.homeomorphUnitIntervalOfRange_symm_one himg' hp_mem hq_mem hp_a hq_b hclosure_sub⟩
  · -- Reflect the chart about `(b0 + 1) / 2`: `p` has coordinate `b0` and `q` has coordinate `a0`.
    have hβC : b0 < b0 + 1 := by linarith
    have hab0 : a0 < b0 := hArc.lt_of_range_eq_Ioo himg'
    have hp' : ((e.trans (reflectChart (b0 + 1))) p).val 0 = (b0 + 1) - b0 := by
      rw [trans_apply, reflectChart_coord (show (e p).val 0 ≤ b0 + 1 by linarith), hp_b]
    have hq' : ((e.trans (reflectChart (b0 + 1))) q).val 0 = (b0 + 1) - a0 := by
      rw [trans_apply, reflectChart_coord (show (e q).val 0 ≤ b0 + 1 by linarith), hq_a]
    have hArc' : IsArcIn (e.trans (reflectChart (b0 + 1))) ((b0 + 1) - b0) ((b0 + 1) - a0)
        (D.orbitArc hB ω0 i) := hArc.reflect ha0_pos hβC
    have himg'' : Set.range (fun z : D.orbitArc hB ω0 i =>
        ((e.trans (reflectChart (b0 + 1))) z).val 0) =
        Ioo ((b0 + 1) - b0) ((b0 + 1) - a0) :=
      (Set.image_eq_range (fun z : M => ((e.trans (reflectChart (b0 + 1))) z).val 0)
        (D.orbitArc hB ω0 i)).symm.trans (hArc.reflect_coord_image himg hβC)
    exact ⟨hArc'.homeomorphUnitIntervalOfRange himg'' hp_mem hq_mem hp' hq' hclosure_sub,
      hArc'.homeomorphUnitIntervalOfRange_symm_zero himg'' hp_mem hq_mem hp' hq' hclosure_sub,
      hArc'.homeomorphUnitIntervalOfRange_symm_one himg'' hp_mem hq_mem hp' hq' hclosure_sub⟩

/-- Assembled `CycleDecomposition` from the orbit cover. -/
private def cycleDecompositionOf (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset) : CycleDecomposition M := by
  classical
  let n := Function.minimalPeriod (D.nextEnd hB) ω0
  choose hO hzero hone using
    fun i => D.exists_oriented_orbitArc hB hbd ω0 i
  refine
    { n := n
      two_le_n := D.two_le_minimalPeriod_nextEnd hB hbd ω0
      p := D.orbitPoint hB ω0
      K := D.orbitArc hB ω0
      isOpen := fun i => D.isOpen_orbitArc hB ω0 i
      arcHomeo := hO
      arcHomeo_symm_zero := fun i => hzero i
      arcHomeo_symm_one := fun i => hone i
      p_injective := D.orbitPoint_injective hbd hB ω0
      p_notMem := fun i j => D.orbitPoint_notMem_orbitArc hB hbd ω0 j i
      cover := D.exists_mem_orbitArc_or_eq_orbitPoint hbd hB ω0
      disjoint := fun i j hij => D.orbitArc_disjoint hbd hB ω0 hij
      closure_subset := fun i => D.closure_orbitArc_subset hB ω0 i
      mem_nhds_p := fun i => D.orbitArc_union_orbitArc_union_singleton_mem_nhds hB hbd ω0 i }

end CutData

end

/-- A compact connected boundaryless one-manifold admits a cyclic chart-arc decomposition.
This does not construct a homeomorphism to a circle. -/
theorem nonempty_cycleDecomposition_of_boundary_eq_empty
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M]
    (hbd : (𝓡∂ 1).boundary M = ∅) :
    Nonempty (CycleDecomposition M) := by
  classical
  obtain ⟨D⟩ := nonempty_cutData (M := M)
  have hB : ((𝓡∂ 1).boundary M).Finite :=
    ModelWithCorners.finite_boundary_euclideanHalfSpace_one (M := M)
  obtain ⟨ω0⟩ := D.nonempty_ends hB.toFinset
  exact ⟨D.cycleDecompositionOf hB hbd ω0⟩

end TauCeti

end
