/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyClosed
public import TauCeti.Topology.Connected.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Algebra.Order.Interval.Set.Monoid
import TauCeti.Topology.Homeomorph.IsEmbedding

/-!
# Sections and sectors of a stack

A finite family of continuous real functions `θ₀ < θ₁ < … < θₖ₋₁` on a base `X` cuts the cylinder
`X × ℝ` into a *stack*: the `k` *sections*, which are the graphs of the `θᵢ`, and the `k + 1` open
*sectors* between consecutive graphs, the lowest and highest sectors being unbounded. These are the
cells built over a base cell when a cylindrical algebraic decomposition is lifted by one dimension.

This file develops the stack geometry independently of the polynomials whose roots the functions
will be. The definitions make sense for arbitrary functions with values in a linear order `α`:
sector `j` is the set of points lying strictly above the first `j` sections and strictly below the
others. When the functions are monotone in the index at every point, this is the region above
section `j - 1` (if `0 < j`) and below section `j` (if `j < k`), and the sections and sectors cover
the cylinder; when they are strictly ordered at every point, this cover is pairwise disjoint. It can
have empty members, for example a sector between two constant functions with no value between them;
over a nonempty base, with values in a nonempty densely ordered type without endpoints, all of them
are nonempty, so that they partition the cylinder. For continuous, strictly ordered functions with
values in an ordered field whose operations are continuous, each sector contains the graph of a
continuous function, so every part projects onto the whole base. Over a connected base, every
section and sector of a continuous, strictly ordered real stack is connected. Finally
`TauCeti.cylinder` places the cylinder over a subset `S` of the coordinate space inside the
coordinate space of one more dimension, with the distinguished coordinate first; it is a topological
embedding, so connectedness of stack cells transfers to their ambient images, the cells
`TauCeti.stackCells` of the stack in the ambient space.

## Main declarations

* `TauCeti.sectionSet`, `TauCeti.sectorSet`: the sections and sectors of a stack.
* `TauCeti.mem_sectorSet_iff_of_monotone`: for functions monotone in the index at every point, a
  sector is cut out by the sections adjacent to it: two for a bounded sector, one for the lowest and
  for the highest sector of a stack with at least one section.
* `TauCeti.iUnion_sectionSet_union_iUnion_sectorSet`, `TauCeti.pairwise_disjoint_sectionSet`,
  `TauCeti.pairwise_disjoint_sectorSet`, `TauCeti.disjoint_sectionSet_sectorSet`: for functions
  strictly ordered at every point, the sections and sectors are a pairwise disjoint cover of the
  cylinder, some members of which may be empty. Monotone functions suffice for the covering and
  pointwise distinct ones for the sections to be disjoint; the sectors are always disjoint from each
  other and from the sections.
* `TauCeti.sectionSet_nonempty`, `TauCeti.sectorSet_nonempty`: over a nonempty base, every section
  and every sector of a stack is nonempty. For the sectors the stack is strictly ordered, with
  values in a nonempty densely ordered type without endpoints.
* `StrictMono.sectorSet_succ_nonempty`, `StrictMono.sectorSet_castSucc_nonempty`: if the functions
  are strictly ordered at one point, with values in a densely ordered type, then every sector but
  the lowest is nonempty when that type has no greatest element, and every sector but the highest
  when it has no least element.
* `TauCeti.sectorSet_castSucc_succ_eq_image`, `TauCeti.sectorSet_zero_eq_image`,
  `TauCeti.sectorSet_last_eq_image`: a bounded sector of a strictly ordered stack with values in an
  ordered field is the image of `X × (0, 1)`, and the lowest and highest sectors of a monotone stack
  with at least one section and with values in an ordered additive group are the images of
  `X × (-∞, 0)` and `X × (0, ∞)`, under explicit maps. These maps are continuous whenever the
  functions of the stack are, for a topological ring `α` (continuous addition suffices for the two
  unbounded sectors).
* `TauCeti.exists_continuous_forall_mem_sectorSet`: every sector of a continuous strictly ordered
  stack with values in an ordered semitopological field contains the graph of a continuous function.
* `TauCeti.isConnected_sectionSet`, `TauCeti.isConnected_sectorSet`: over a connected base, the
  section of a continuous function is connected, and so are the sectors of a continuous strictly
  ordered real stack.
* `TauCeti.cylinder`, `TauCeti.isEmbedding_cylinder`: the ambient cylinder embedding.
* `TauCeti.stackCells`: the ambient sections and sectors of a stack over a subset of `α ^ n`.
* `TauCeti.image_cylinder_sectionSet_comp`, `TauCeti.image_cylinder_sectorSet_comp`,
  `TauCeti.stackCells_comp`: ambient stack cells pull back along arbitrary base maps.
* `TauCeti.stackCells_inclusion`: restricting a stack to a subset of its base cuts each ambient
  cell down to the part lying over that subset.
* `TauCeti.sUnion_stackCells`, `TauCeti.pairwiseDisjoint_stackCells`,
  `TauCeti.tail_mem_of_mem_stackCells`, `TauCeti.sUnion_biUnion_stackCells`,
  `TauCeti.pairwiseDisjoint_biUnion_stackCells`, `TauCeti.isConnected_of_mem_stackCells`: the
  ambient cells of a strictly ordered stack (and of a family of such stacks over disjoint bases) are
  a pairwise disjoint cover of the cylinder over their base, in which a sector may be empty;
  monotone functions suffice for the covering and pointwise distinct ones for disjointness. Over a
  connected base the cells of a continuous strictly ordered real stack are connected.
* `StrictMono.ncard_stackCells`, `StrictMono.ncard_stackCells_of_noMinOrder`: a stack of `k`
  functions that are strictly ordered at one point of the base, with values in a densely ordered
  type without a greatest element or without a least element, has `2 * k + 1` cells. So does every
  stack of `k` distinct functions with distinct sectors (`Function.Injective.ncard_stackCells`).
* `TauCeti.isPartition_biUnion_stackCells`: the cells of strictly ordered stacks over the members of
  a partition of `α ^ n` partition `α ^ (n + 1)`, for a nonempty densely ordered type `α`
  without endpoints.
* `IsLocallyClosed.of_mem_stackCells`: over a locally closed base, the ambient cells of a
  continuous stack are locally closed, for values in a linear order with an order-closed topology.
* `TauCeti.isPreconnected_setOf_mem_of_mem_stackCells`: lifting a preconnected family of points of
  the base over a cell of a continuous strictly ordered real stack gives a preconnected set.
* `TauCeti.ordConnected_setOf_cons_mem_of_mem_stackCells`: every ambient cell meets each line
  parallel to the distinguished axis in an order-connected set.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X Y α : Type*} {k : ℕ}

/-! ### Sections and sectors -/

section Order

/-- The `i`-th section of the stack defined by `θ`: the graph `Function.graph (θ i)` of `θ i`
in the cylinder `X × α`. -/
def sectionSet (θ : Fin k → X → α) (i : Fin k) : Set (X × α) :=
  (θ i).graph

@[simp]
theorem mem_sectionSet {θ : Fin k → X → α} {i : Fin k} {z : X × α} :
    z ∈ sectionSet θ i ↔ θ i z.1 = z.2 :=
  Iff.rfl

/-- A section is the graph of its function. -/
theorem sectionSet_eq_graph (θ : Fin k → X → α) (i : Fin k) : sectionSet θ i = (θ i).graph :=
  (rfl)

/-- A section is the range of the graph map of its function. -/
theorem sectionSet_eq_range (θ : Fin k → X → α) (i : Fin k) :
    sectionSet θ i = range fun x ↦ (x, θ i x) := by
  ext ⟨x, t⟩
  simp

/-- Sections pull back along a change of base. -/
theorem sectionSet_comp (θ : Fin k → X → α) (f : Y → X) (i : Fin k) :
    sectionSet (fun i ↦ θ i ∘ f) i = Prod.map f id ⁻¹' sectionSet θ i :=
  (rfl)

/-- Each section lies over the whole base. -/
@[simp]
theorem fst_image_sectionSet (θ : Fin k → X → α) (i : Fin k) :
    Prod.fst '' sectionSet θ i = univ :=
  eq_univ_of_forall fun x ↦ ⟨(x, θ i x), rfl, rfl⟩

/-- Over a nonempty base, every section is nonempty. -/
@[simp]
theorem sectionSet_nonempty [Nonempty X] (θ : Fin k → X → α) (i : Fin k) :
    (sectionSet θ i).Nonempty := by
  rw [← image_nonempty (f := Prod.fst), fst_image_sectionSet]
  exact univ_nonempty

/-- Distinct sections of a stack whose functions are pointwise injective in the index are
disjoint. -/
theorem pairwise_disjoint_sectionSet {θ : Fin k → X → α}
    (hθ : ∀ x, Injective fun i ↦ θ i x) : Pairwise (Disjoint on sectionSet θ) := by
  refine fun i i' hii' ↦ disjoint_left.2 fun z hz hz' ↦ hii' (hθ z.1 ?_)
  simp only [mem_sectionSet] at hz hz'
  exact hz.trans hz'.symm

variable [LinearOrder α] {θ : Fin k → X → α}

/-- The `j`-th sector of the stack defined by `θ`, for `j ≤ k`: the points of `X × α` lying
strictly above the first `j` sections and strictly below the others. When there are no sections
the only sector is the whole cylinder. -/
def sectorSet (θ : Fin k → X → α) (j : Fin (k + 1)) : Set (X × α) :=
  {z | (∀ i : Fin k, i.castSucc < j → θ i z.1 < z.2) ∧
    ∀ i : Fin k, j ≤ i.castSucc → z.2 < θ i z.1}

@[simp]
theorem mem_sectorSet {j : Fin (k + 1)} {z : X × α} :
    z ∈ sectorSet θ j ↔ (∀ i : Fin k, i.castSucc < j → θ i z.1 < z.2) ∧
      ∀ i : Fin k, j ≤ i.castSucc → z.2 < θ i z.1 :=
  Iff.rfl

/-- A stack with no sections has the whole cylinder as its unique sector. -/
@[simp]
theorem sectorSet_fin_zero (θ : Fin 0 → X → α) (j : Fin 1) : sectorSet θ j = univ := by
  ext z
  simp

/-- If the section count is known to be zero, the sole sector fills the cylinder even
when the indexing type is not definitionally `Fin 0`. -/
theorem sectorSet_eq_univ_of_eq_zero (hk : k = 0) (θ : Fin k → X → α) (j : Fin (k + 1)) :
    sectorSet θ j = univ := by
  subst k
  exact sectorSet_fin_zero θ j

/-- Sectors pull back along a change of base. -/
theorem sectorSet_comp (θ : Fin k → X → α) (f : Y → X) (j : Fin (k + 1)) :
    sectorSet (fun i ↦ θ i ∘ f) j = Prod.map f id ⁻¹' sectorSet θ j :=
  (rfl)

/-- Each fibre of a sector is order-connected: it is an open interval of `α`, possibly
unbounded. -/
theorem ordConnected_preimage_mk_sectorSet (θ : Fin k → X → α) (j : Fin (k + 1)) (x : X) :
    (Prod.mk x ⁻¹' sectorSet θ j).OrdConnected :=
  ⟨fun _ ha _ hb _ ht ↦ ⟨fun i hi ↦ (ha.1 i hi).trans_le ht.1,
    fun i hi ↦ ht.2.trans_lt (hb.2 i hi)⟩⟩

/-- For pointwise monotone `θ`, a point lies in sector `j` exactly when it is above section
`j - 1` (if `0 < j`) and below section `j` (if `j < k`). -/
theorem mem_sectorSet_iff_of_monotone (hθ : ∀ x, Monotone fun i ↦ θ i x) {j : Fin (k + 1)}
    {z : X × α} :
    z ∈ sectorSet θ j ↔ (∀ i : Fin k, i.succ = j → θ i z.1 < z.2) ∧
      ∀ i : Fin k, i.castSucc = j → z.2 < θ i z.1 := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h.1 i (hi ▸ Fin.castSucc_lt_succ), fun i hi ↦ h.2 i hi.ge⟩,
    fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · -- The section just below sector `j` lies above section `i`.
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hi)
    exact (hθ z.1 (Fin.castSucc_lt_succ_iff.1 hi)).trans_lt (h.1 j' rfl)
  · -- The section just above sector `j` lies below section `i`.
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_lt (Fin.castSucc_lt_last i)).ne
    exact (h.2 j' rfl).trans_le (hθ z.1 (Fin.castSucc_le_castSucc_iff.1 hi))

/-- For pointwise monotone `θ`, the lowest sector lies below the lowest section. -/
theorem sectorSet_zero {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ 0 = {z | z.2 < θ 0 z.1} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone hθ]
  exact ⟨fun h ↦ h.2 0 rfl, fun h ↦ ⟨fun i hi ↦ absurd hi (Fin.succ_ne_zero i),
    fun i hi ↦ by rwa [Fin.castSucc_eq_zero_iff.1 hi]⟩⟩

/-- For pointwise monotone `θ`, the highest sector lies above the highest section. -/
theorem sectorSet_last {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ (Fin.last (k + 1)) = {z | θ (Fin.last k) z.1 < z.2} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone hθ]
  exact ⟨fun h ↦ h.1 _ (Fin.succ_last k), fun h ↦ ⟨fun i hi ↦ by rwa [Fin.succ_eq_last_succ.1 hi],
    fun i hi ↦ absurd hi (Fin.castSucc_ne_last i)⟩⟩

/-- For pointwise monotone `θ`, a bounded sector lies between two consecutive sections. -/
theorem sectorSet_castSucc_succ {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x)
    (i : Fin k) :
    sectorSet θ i.castSucc.succ = {z | θ i.castSucc z.1 < z.2 ∧ z.2 < θ i.succ z.1} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone hθ]
  refine ⟨fun h ↦ ⟨h.1 _ rfl, h.2 _ (Fin.succ_castSucc i).symm⟩,
    fun h ↦ ⟨fun i' hi ↦ ?_, fun i' hi ↦ ?_⟩⟩
  · rw [Fin.succ_inj.1 hi]
    exact h.1
  · rw [Fin.castSucc_inj.1 (hi.trans (Fin.succ_castSucc i))]
    exact h.2

/-- Distinct sectors of a stack are disjoint. -/
theorem pairwise_disjoint_sectorSet (θ : Fin k → X → α) :
    Pairwise (Disjoint on sectorSet θ) := by
  -- The section with the index of the lower sector separates the two sectors.
  suffices ∀ j j' : Fin (k + 1), j < j' → Disjoint (sectorSet θ j) (sectorSet θ j') from
    fun j j' h ↦ h.lt_or_gt.elim (this j j') fun h' ↦ (this j' j h').symm
  refine fun j j' hjj' ↦ disjoint_left.2 fun z hz hz' ↦ ?_
  let i : Fin k := ⟨j, by omega⟩
  exact (hz.2 i le_rfl).not_gt (hz'.1 i hjj')

/-- A section and a sector of a stack are disjoint. -/
theorem disjoint_sectionSet_sectorSet (θ : Fin k → X → α) (i : Fin k) (j : Fin (k + 1)) :
    Disjoint (sectionSet θ i) (sectorSet θ j) := by
  refine disjoint_left.2 fun z hz hz' ↦ ?_
  rw [mem_sectionSet] at hz
  rcases lt_or_ge i.castSucc j with h | h
  · exact (hz'.1 i h).ne hz
  · exact (hz'.2 i h).ne' hz

/-- For pointwise monotone `θ`, the sections and sectors cover the cylinder. -/
theorem iUnion_sectionSet_union_iUnion_sectorSet (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hsec : ∃ i, θ i z.1 = z.2
  · obtain ⟨i, hi⟩ := hsec
    exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
  simp only [not_exists] at hsec
  refine Or.inr (mem_iUnion.2 ?_)
  by_cases habove : ∃ i, z.2 < θ i z.1
  · -- `z` lies in the sector just below the lowest section above it.
    have hne : (Finset.univ.filter fun i ↦ z.2 < θ i z.1).Nonempty := by
      obtain ⟨i, hi⟩ := habove
      exact ⟨i, by simpa using hi⟩
    let i₀ := (Finset.univ.filter fun i ↦ z.2 < θ i z.1).min' hne
    have hi₀ : z.2 < θ i₀ z.1 := by simpa using Finset.min'_mem _ hne
    refine ⟨i₀.castSucc, fun i hi ↦ ?_, fun i hi ↦ hi₀.trans_le (hθ z.1 (by simpa using hi))⟩
    refine lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) (hsec i)
    exact (Fin.castSucc_lt_castSucc_iff.1 hi).not_ge
      (Finset.min'_le _ _ (by simpa using h))
  · -- `z` lies above every section.
    simp only [not_exists, not_lt] at habove
    exact ⟨Fin.last k, fun i _ ↦ lt_of_le_of_ne (habove i) (hsec i),
      fun i hi ↦ absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩

/-- If the functions of a stack are strictly ordered at `x`, with values in a densely ordered type
without a greatest element, then each sector but the lowest has a point over `x`. -/
theorem _root_.StrictMono.exists_mem_sectorSet_succ [DenselyOrdered α] [NoMaxOrder α] {x : X}
    (hθ : StrictMono fun i ↦ θ i x) (i : Fin k) : ∃ t, (x, t) ∈ sectorSet θ i.succ := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, θ i x < t ∧ ∀ i', i < i' → t < θ i' x := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      cases i using Fin.lastCases with
      | last =>
        exact (exists_gt _).imp fun t ht ↦ ⟨ht, fun i' hi ↦ absurd hi (Fin.le_last i').not_gt⟩
      | cast i =>
        exact (exists_between (hθ i.castSucc_lt_succ)).imp fun t ht ↦
          ⟨ht.1, fun i' hi ↦ ht.2.trans_le (hθ.monotone (Fin.castSucc_lt_iff_succ_le.1 hi))⟩
  exact ⟨t, mem_sectorSet.2 ⟨fun i' hi ↦ (hθ.monotone (Fin.castSucc_lt_succ_iff.1 hi)).trans_lt ht,
    fun i' hi ↦ ht' i' (Fin.succ_le_castSucc_iff.1 hi)⟩⟩

/-- If the functions of a stack are strictly ordered at `x`, with values in a densely ordered type
without a least element, then each sector but the highest has a point over `x`. -/
theorem _root_.StrictMono.exists_mem_sectorSet_castSucc [DenselyOrdered α] [NoMinOrder α] {x : X}
    (hθ : StrictMono fun i ↦ θ i x) (i : Fin k) : ∃ t, (x, t) ∈ sectorSet θ i.castSucc := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, t < θ i x ∧ ∀ i', i' < i → θ i' x < t := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      cases i using Fin.cases with
      | zero =>
        exact (exists_lt _).imp fun t ht ↦ ⟨ht, fun i' hi ↦ absurd hi (Fin.zero_le i').not_gt⟩
      | succ i =>
        exact (exists_between (hθ i.castSucc_lt_succ)).imp fun t ht ↦
          ⟨ht.2, fun i' hi ↦ (hθ.monotone (Fin.le_castSucc_iff.2 hi)).trans_lt ht.1⟩
  exact ⟨t, mem_sectorSet.2 ⟨fun i' hi ↦ ht' i' (Fin.castSucc_lt_castSucc_iff.1 hi),
    fun i' hi ↦ ht.trans_le (hθ.monotone (Fin.castSucc_le_castSucc_iff.1 hi))⟩⟩

/-- For pointwise strictly monotone `θ` with values in a densely ordered type without a greatest
element, each sector but the lowest lies over the whole base. -/
theorem fst_image_sectorSet_succ [DenselyOrdered α] [NoMaxOrder α]
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    Prod.fst '' sectorSet θ i.succ = univ :=
  eq_univ_of_forall fun x ↦
    let ⟨t, ht⟩ := (hθ x).exists_mem_sectorSet_succ i
    ⟨(x, t), ht, rfl⟩

/-- For pointwise strictly monotone `θ` with values in a densely ordered type without a least
element, each sector but the highest lies over the whole base. -/
theorem fst_image_sectorSet_castSucc [DenselyOrdered α] [NoMinOrder α]
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    Prod.fst '' sectorSet θ i.castSucc = univ :=
  eq_univ_of_forall fun x ↦
    let ⟨t, ht⟩ := (hθ x).exists_mem_sectorSet_castSucc i
    ⟨(x, t), ht, rfl⟩

/-- For pointwise strictly monotone `θ` with values in a nonempty densely ordered type without
endpoints, each sector lies over the whole base. -/
theorem fst_image_sectorSet [Nonempty α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    Prod.fst '' sectorSet θ j = univ := by
  cases j using Fin.cases with
  | succ i => exact fst_image_sectorSet_succ hθ i
  | zero =>
    cases k with
    | zero => simp
    | succ k => simpa using fst_image_sectorSet_castSucc hθ 0

/-- Over a nonempty base, every sector of a pointwise strictly monotone stack with values in a
nonempty densely ordered type without endpoints is nonempty. -/
theorem sectorSet_nonempty [Nonempty X] [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    (sectorSet θ j).Nonempty := by
  rw [← image_nonempty (f := Prod.fst), fst_image_sectorSet hθ j]
  exact univ_nonempty

/-- If the functions of a stack are strictly ordered at some point, with values in a densely ordered
type without a greatest element, then every sector but the lowest is nonempty. -/
theorem _root_.StrictMono.sectorSet_succ_nonempty [DenselyOrdered α] [NoMaxOrder α] {x : X}
    (hθ : StrictMono fun i ↦ θ i x) (i : Fin k) : (sectorSet θ i.succ).Nonempty :=
  let ⟨t, ht⟩ := hθ.exists_mem_sectorSet_succ i
  ⟨(x, t), ht⟩

/-- If the functions of a stack are strictly ordered at some point, with values in a densely ordered
type without a least element, then every sector but the highest is nonempty. -/
theorem _root_.StrictMono.sectorSet_castSucc_nonempty [DenselyOrdered α] [NoMinOrder α] {x : X}
    (hθ : StrictMono fun i ↦ θ i x) (i : Fin k) : (sectorSet θ i.castSucc).Nonempty :=
  let ⟨t, ht⟩ := hθ.exists_mem_sectorSet_castSucc i
  ⟨(x, t), ht⟩

/-! ### Parametrizations of the sectors -/

/-- For pointwise strictly monotone `θ` with values in an ordered field, the bounded sector between
sections `i` and `i + 1` is the image of `X × (0, 1)` under the map sending `(x, s)` to the point
`AffineMap.lineMap (θ i x) (θ (i + 1) x) s` of the fibre over `x`. When `α` is a topological ring,
`Continuous.lineMap` shows that this map is continuous whenever the functions of the stack are. -/
theorem sectorSet_castSucc_succ_eq_image [Field α] [IsStrictOrderedRing α]
    {θ : Fin (k + 1) → X → α} (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    sectorSet θ i.castSucc.succ =
      (fun z : X × α ↦ (z.1, AffineMap.lineMap (θ i.castSucc z.1) (θ i.succ z.1) z.2)) ''
        (univ ×ˢ Ioo 0 1) := by
  ext ⟨x, t⟩
  -- Each fibre is an open interval, which is the open segment between its endpoints.
  have h : t ∈ Ioo (θ i.castSucc x) (θ i.succ x) ↔
      t ∈ AffineMap.lineMap (θ i.castSucc x) (θ i.succ x) '' Ioo (0 : α) 1 := by
    rw [← openSegment_eq_image_lineMap, openSegment_eq_Ioo (hθ x i.castSucc_lt_succ)]
  rw [sectorSet_castSucc_succ fun x ↦ (hθ x).monotone, mem_ofPred_eq, ← mem_Ioo, h]
  simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨x, s, hs, rfl, h⟩, fun ⟨_, s, hs, rfl, h⟩ ↦ ⟨s, hs, h⟩⟩

/-- For pointwise monotone `θ` with values in an ordered additive group, the lowest sector is the
image of `X × (-∞, 0)` under the map translating the height `s` by `θ 0 x`. When addition on `α`
is continuous, this map is continuous whenever `θ 0` is. -/
theorem sectorSet_zero_eq_image [AddCommGroup α] [IsOrderedAddMonoid α] {θ : Fin (k + 1) → X → α}
    (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ 0 = (fun z : X × α ↦ (z.1, θ 0 z.1 + z.2)) '' (univ ×ˢ Iio 0) := by
  ext ⟨x, t⟩
  have h : t ∈ Iio (θ 0 x) ↔ t ∈ (θ 0 x + ·) '' Iio 0 := by
    rw [image_const_add_Iio, add_zero]
  rw [sectorSet_zero hθ, mem_ofPred_eq, ← mem_Iio, h]
  simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨x, s, hs, rfl, h⟩, fun ⟨_, s, hs, rfl, h⟩ ↦ ⟨s, hs, h⟩⟩

/-- For pointwise monotone `θ` with values in an ordered additive group, the highest sector is the
image of `X × (0, ∞)` under the map translating the height `s` by `θ k x`. When addition on `α`
is continuous, this map is continuous whenever `θ k` is. -/
theorem sectorSet_last_eq_image [AddCommGroup α] [IsOrderedAddMonoid α] {θ : Fin (k + 1) → X → α}
    (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ (Fin.last (k + 1)) =
      (fun z : X × α ↦ (z.1, θ (Fin.last k) z.1 + z.2)) '' (univ ×ˢ Ioi 0) := by
  ext ⟨x, t⟩
  have h : t ∈ Ioi (θ (Fin.last k) x) ↔ t ∈ (θ (Fin.last k) x + ·) '' Ioi 0 := by
    rw [image_const_add_Ioi, add_zero]
  rw [sectorSet_last hθ, mem_ofPred_eq, ← mem_Ioi, h]
  simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨x, s, hs, rfl, h⟩, fun ⟨_, s, hs, rfl, h⟩ ↦ ⟨s, hs, h⟩⟩

end Order

section Topology

variable [TopologicalSpace X] {θ : Fin k → X → α}

/-- A sector bounded by finitely many continuous functions with values in a linear order with an
order-closed topology is open in the cylinder. The functions need not be ordered. -/
theorem isOpen_sectorSet [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
    (hc : ∀ i, Continuous (θ i)) (j : Fin (k + 1)) : IsOpen (sectorSet θ j) := by
  simp only [sectorSet, ofPred_and, ofPred_forall]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
  · exact isOpen_lt ((hc i).comp continuous_fst) continuous_snd
  · exact isOpen_lt continuous_snd ((hc i).comp continuous_fst)

/-- The section of a continuous function with values in a Hausdorff space is closed in the cylinder.
-/
theorem isClosed_sectionSet [TopologicalSpace α] [T2Space α] {i : Fin k}
    (hθ : Continuous (θ i)) : IsClosed (sectionSet θ i) :=
  hθ.isClosed_graph

/-- Over a preconnected base, the section of a continuous function is preconnected. -/
theorem isPreconnected_sectionSet [TopologicalSpace α] [PreconnectedSpace X] {i : Fin k}
    (hθ : Continuous (θ i)) : IsPreconnected (sectionSet θ i) := by
  rw [sectionSet_eq_range]
  exact isPreconnected_range (by fun_prop)

/-- Over a connected base, the section of a continuous function is connected. -/
theorem isConnected_sectionSet [TopologicalSpace α] [ConnectedSpace X] {i : Fin k}
    (hθ : Continuous (θ i)) : IsConnected (sectionSet θ i) := by
  rw [sectionSet_eq_range]
  exact isConnected_range (by fun_prop)

/-- Every sector of a stack of continuous, pointwise strictly ordered functions with values in
an ordered semitopological field contains the graph of a continuous function. -/
theorem exists_continuous_forall_mem_sectorSet [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [TopologicalSpace α] [IsSemitopologicalRing α] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    ∃ σ : X → α, Continuous σ ∧ ∀ x, (x, σ x) ∈ sectorSet θ j := by
  cases k with
  | zero => exact ⟨fun _ ↦ 0, continuous_const, by simp⟩
  | succ k =>
    have hm : ∀ x, Monotone fun i ↦ θ i x := fun x ↦ (hθ x).monotone
    cases j using Fin.cases with
    | zero =>
      refine ⟨fun x ↦ θ 0 x - 1, by fun_prop, fun x ↦ ?_⟩
      simp [sectorSet_zero hm]
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        refine ⟨fun x ↦ θ (Fin.last k) x + 1, by fun_prop, fun x ↦ ?_⟩
        rw [Fin.succ_last, sectorSet_last hm]
        simp
      | cast i =>
        refine ⟨fun x ↦ (θ i.castSucc x + θ i.succ x) / 2, by fun_prop, fun x ↦ ?_⟩
        have h := hθ x i.castSucc_lt_succ
        rw [sectorSet_castSucc_succ hm, mem_ofPred_eq]
        constructor <;> linarith

variable {θ : Fin k → X → ℝ}

/-- Over a preconnected base, each sector of a stack of continuous, pointwise strictly ordered
real functions is preconnected. -/
theorem isPreconnected_sectorSet [PreconnectedSpace X] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    IsPreconnected (sectorSet θ j) := by
  obtain ⟨σ, hσ, hσj⟩ := exists_continuous_forall_mem_sectorSet hc hθ j
  exact isPreconnected_of_isPreconnected_preimage_prodMk_of_continuous hσ hσj fun x ↦
    (ordConnected_preimage_mk_sectorSet θ j x).isPreconnected

/-- Over a connected base, each sector of a stack of continuous, pointwise strictly ordered real
functions is connected. -/
theorem isConnected_sectorSet [ConnectedSpace X] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    IsConnected (sectorSet θ j) :=
  ⟨sectorSet_nonempty hθ j, isPreconnected_sectorSet hc hθ j⟩

end Topology

/-! ### The ambient cylinder -/

section Cylinder

variable {n : ℕ}

/-- The cylinder `S × α` over a set `S` of points of `α ^ n`, placed in `α ^ (n + 1)` with the
distinguished coordinate first. -/
def cylinder (S : Set (Fin n → α)) (z : S × α) : Fin (n + 1) → α :=
  Fin.cons z.2 z.1.val

variable {S : Set (Fin n → α)}

theorem cylinder_def (z : S × α) : cylinder S z = Fin.cons z.2 z.1.val :=
  (rfl)

@[simp]
theorem cylinder_apply_zero (z : S × α) : cylinder S z 0 = z.2 :=
  (rfl)

@[simp]
theorem cylinder_apply_succ (z : S × α) (i : Fin n) : cylinder S z i.succ = z.1.val i :=
  (rfl)

@[simp]
theorem tail_cylinder (z : S × α) : Fin.tail (cylinder S z) = z.1.val :=
  (rfl)

/-- Distinct points of the cylinder over `S` have distinct ambient images. -/
theorem cylinder_injective : Injective (cylinder S) := by
  intro z z' h
  have h₀ := congr_fun h 0
  have h₁ := congrArg Fin.tail h
  simp only [cylinder_apply_zero, tail_cylinder] at h₀ h₁
  exact Prod.ext (Subtype.ext h₁) h₀

/-- A point lies in the image of a subset `A` of the cylinder over `S` exactly when its last `n`
coordinates lie in `S` and, together with its distinguished coordinate, give a point of `A`. -/
theorem mem_image_cylinder {A : Set (S × α)} {y : Fin (n + 1) → α} :
    y ∈ cylinder S '' A ↔ ∃ h : Fin.tail y ∈ S, (⟨Fin.tail y, h⟩, y 0) ∈ A := by
  refine ⟨?_, fun ⟨h, hA⟩ ↦ ⟨_, hA, Fin.cons_self_tail y⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨z.1.property, hz⟩

/-- Forgetting the distinguished coordinate of the image of a subset `A` of the cylinder over `S`
gives the projection of `A` to `S`, as a subset of `α ^ n`. -/
theorem image_tail_image_cylinder (A : Set (S × α)) :
    Fin.tail '' (cylinder S '' A) = Subtype.val '' (Prod.fst '' A) := by
  simp only [image_image, tail_cylinder]

/-- The cylinder over `S` fills exactly the points whose last `n` coordinates lie in `S`. -/
theorem range_cylinder : range (cylinder S) = {y : Fin (n + 1) → α | Fin.tail y ∈ S} := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(⟨Fin.tail y, hy⟩, y 0), Fin.cons_self_tail y⟩⟩
  rintro ⟨z, rfl⟩
  simp

/-- With no sections, the ambient sector consists of all points whose tail lies in `S`. -/
theorem image_cylinder_sectorSet_eq_setOf_tail_mem_of_eq_zero [LinearOrder α] (hk : k = 0)
    (θ : Fin k → S → α) (j : Fin (k + 1)) :
    cylinder S '' sectorSet θ j = {y : Fin (n + 1) → α | Fin.tail y ∈ S} := by
  rw [sectorSet_eq_univ_of_eq_zero hk, image_univ, range_cylinder]

variable [TopologicalSpace α]

/-- The cylinder map is continuous. -/
@[fun_prop]
theorem continuous_cylinder : Continuous (cylinder S) := by
  unfold cylinder
  fun_prop

/-- The cylinder over `S` is a topological embedding into `α ^ (n + 1)`. -/
theorem isEmbedding_cylinder : IsEmbedding (cylinder S) := by
  refine .of_comp continuous_cylinder (g := fun y ↦ (Fin.tail y, y 0)) (by fun_prop) ?_
  exact IsEmbedding.subtypeVal.prodMap .id

/-- The image in `α ^ (n + 1)` of an open subset of the cylinder over `S` is open relative to every
set lying over `S`. -/
theorem _root_.IsOpen.preimage_val_image_cylinder {A : Set (S × α)} (hA : IsOpen A)
    {E : Set (Fin (n + 1) → α)} (hE : E ⊆ Fin.tail ⁻¹' S) :
    IsOpen (Subtype.val ⁻¹' (cylinder S '' A) : Set E) := by
  obtain ⟨V, hV, hAV⟩ := isEmbedding_cylinder.isInducing.image_eq_isOpen_inter_range hA
  rw [hAV, range_cylinder, preimage_inter,
    preimage_val_eq_univ_of_subset (B := {y : Fin (n + 1) → α | Fin.tail y ∈ S}) hE, inter_univ]
  exact hV.preimage continuous_subtypeVal

/-- Forgetting the height identifies an ambient continuous section with its base by an
open embedding. -/
theorem isOpenEmbedding_tail_image_cylinder_sectionSet {θ : Fin k → S → α} (i : Fin k)
    (hc : Continuous (θ i)) :
    IsOpenEmbedding fun y : cylinder S '' sectionSet θ i ↦
      (⟨Fin.tail y.val, (mem_image_cylinder.mp y.property).1⟩ : S) := by
  let e : S ≃ₜ cylinder S '' sectionSet θ i :=
    (isEmbedding_graph hc).toHomeomorph.trans <|
      (Homeomorph.setCongr (sectionSet_eq_range _ _).symm).trans <|
        isEmbedding_cylinder.homeomorphImage _
  convert e.symm.isOpenEmbedding using 1
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  -- Here `rfl` unfolds the forward maps of `toHomeomorph` and `homeomorphImage`;
  -- `trans` composes them and `setCongr` changes only the membership proof.
  have hx : (e x : Fin (n + 1) → α) = cylinder S (x, θ i x) := rfl
  apply Subtype.ext
  simp [hx]

/-- An open embedding of the base extends over an ambient sector, retaining the height as the
first coordinate. -/
theorem isOpenEmbedding_cons_image_cylinder_sectorSet {S : Set (Fin n → ℝ)} {d : ℕ}
    {θ : Fin k → S → ℝ} {f : S → Fin d → ℝ} (hf : IsOpenEmbedding f)
    (hc : ∀ i, Continuous (θ i)) (j : Fin (k + 1)) :
    IsOpenEmbedding fun y : cylinder S '' sectorSet θ j ↦
      (Fin.cons (y.val 0) (f ⟨Fin.tail y.val, (mem_image_cylinder.mp y.property).1⟩) : Fin
          (d + 1) → ℝ) := by
  let e := isEmbedding_cylinder (S := S).homeomorphImage (sectorSet θ j)
  let g : S × ℝ → Fin (d + 1) → ℝ :=
    (Fin.consEquivL ℝ fun _ ↦ ℝ).toHomeomorph ∘ Prod.swap ∘ Prod.map f id
  have hg : IsOpenEmbedding g :=
    (Fin.consEquivL ℝ fun _ ↦ ℝ).toHomeomorph.isOpenEmbedding.comp <|
      (Homeomorph.prodComm _ _).isOpenEmbedding.comp (hf.prodMap .id)
  convert hg.comp ((isOpen_sectorSet hc j).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) using 1
  funext y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [comp_apply, Homeomorph.symm_apply_apply]
  have hz : (e z : Fin (n + 1) → ℝ) = cylinder S z :=
    isEmbedding_cylinder.homeomorphImage_apply_coe _ z
  funext l
  cases l using Fin.cases <;> simp [hz, g]

end Cylinder

/-! ### Stacks in the ambient space -/

section Ambient

variable {n : ℕ}

section Order

variable [LinearOrder α] {C : Set (Fin n → α)} {θ : Fin k → C → α}

/-- The cells of the stack over `C ⊆ α ^ n` defined by `θ`, as subsets of `α ^ (n + 1)`: the
images under `TauCeti.cylinder` of its `k` sections and its `k + 1` sectors. -/
def stackCells (C : Set (Fin n → α)) (θ : Fin k → C → α) : Set (Set (Fin (n + 1) → α)) :=
  range (fun i ↦ cylinder C '' sectionSet θ i) ∪ range fun j ↦ cylinder C '' sectorSet θ j

@[simp]
theorem mem_stackCells {E : Set (Fin (n + 1) → α)} :
    E ∈ stackCells C θ ↔
      (∃ i, cylinder C '' sectionSet θ i = E) ∨ ∃ j, cylinder C '' sectorSet θ j = E :=
  Iff.rfl

theorem image_cylinder_sectionSet_mem_stackCells (i : Fin k) :
    cylinder C '' sectionSet θ i ∈ stackCells C θ :=
  Or.inl ⟨i, rfl⟩

theorem image_cylinder_sectorSet_mem_stackCells (j : Fin (k + 1)) :
    cylinder C '' sectorSet θ j ∈ stackCells C θ :=
  Or.inr ⟨j, rfl⟩

/-- A stack has finitely many cells. -/
theorem finite_stackCells (C : Set (Fin n → α)) (θ : Fin k → C → α) :
    (stackCells C θ).Finite :=
  (finite_range _).union (finite_range _)

section Map

variable {m : ℕ} (θ : Fin k → C → α) (f : (Fin m → α) → Fin n → α)

omit [LinearOrder α] in
/-- Pullback of an ambient section along a base map. The height coordinate is unchanged. -/
theorem image_cylinder_sectionSet_comp (i : Fin k) :
    cylinder (f ⁻¹' C) '' sectionSet (fun i x ↦ θ i ⟨f x.val, x.property⟩) i =
      (fun y ↦ Fin.cons (y 0) (f (Fin.tail y))) ⁻¹' (cylinder C '' sectionSet θ i) := by
  ext y
  simp only [mem_image_cylinder, mem_sectionSet, mem_preimage, Fin.tail_cons, Fin.cons_zero]

/-- Pullback of an ambient sector along a base map, including either unbounded sector. -/
theorem image_cylinder_sectorSet_comp (j : Fin (k + 1)) :
    cylinder (f ⁻¹' C) '' sectorSet (fun i x ↦ θ i ⟨f x.val, x.property⟩) j =
      (fun y ↦ Fin.cons (y 0) (f (Fin.tail y))) ⁻¹' (cylinder C '' sectorSet θ j) := by
  ext y
  simp only [mem_image_cylinder, mem_sectorSet, mem_preimage, Fin.tail_cons, Fin.cons_zero]

/-- The cells of a pulled-back stack are precisely the inverse images of the original cells.
This holds even when the base map is not injective or surjective. -/
theorem stackCells_comp :
    stackCells (f ⁻¹' C) (fun i x ↦ θ i ⟨f x.val, x.property⟩) =
      (fun E ↦ (fun y ↦ Fin.cons (y 0) (f (Fin.tail y))) ⁻¹' E) '' stackCells C θ := by
  ext E
  simp only [mem_stackCells, mem_image]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, (image_cylinder_sectionSet_comp θ f i).symm⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, (image_cylinder_sectorSet_comp θ f j).symm⟩
  · rintro ⟨E, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, image_cylinder_sectionSet_comp θ f i⟩
    · exact Or.inr ⟨j, image_cylinder_sectorSet_comp θ f j⟩

end Map

section Restrict

variable {D : Set (Fin n → α)} (h : D ⊆ C)

omit [LinearOrder α] in
/-- Restricting the base of the cylinder from `C` to a subset `D` cuts the image of a subset of
the cylinder over `C` down to the points lying over `D`. -/
theorem image_cylinder_preimage_inclusion (A : Set (C × α)) :
    cylinder D '' (Prod.map (inclusion h) id ⁻¹' A) = cylinder C '' A ∩ Fin.tail ⁻¹' D := by
  ext y
  simp only [mem_image_cylinder, mem_inter_iff, mem_preimage, Prod.map_apply, inclusion_mk,
    id_eq]
  exact ⟨fun ⟨hD, hA⟩ ↦ ⟨⟨h hD, hA⟩, hD⟩, fun ⟨⟨_, hA⟩, hD⟩ ↦ ⟨hD, hA⟩⟩

variable (θ : Fin k → C → α)

omit [LinearOrder α] in
/-- A section of a stack restricted to a smaller base `D` is the part of the original section
lying over `D`. -/
theorem image_cylinder_sectionSet_inclusion (i : Fin k) :
    cylinder D '' sectionSet (fun i ↦ θ i ∘ inclusion h) i =
      cylinder C '' sectionSet θ i ∩ Fin.tail ⁻¹' D := by
  rw [sectionSet_comp, image_cylinder_preimage_inclusion]

/-- A sector of a stack restricted to a smaller base `D` is the part of the original sector lying
over `D`, including either unbounded sector. -/
theorem image_cylinder_sectorSet_inclusion (j : Fin (k + 1)) :
    cylinder D '' sectorSet (fun i ↦ θ i ∘ inclusion h) j =
      cylinder C '' sectorSet θ j ∩ Fin.tail ⁻¹' D := by
  rw [sectorSet_comp, image_cylinder_preimage_inclusion]

/-- The cells of a stack restricted to a smaller base `D` are the parts of the original cells
lying over `D`. -/
theorem stackCells_inclusion :
    stackCells D (fun i ↦ θ i ∘ inclusion h) = (· ∩ Fin.tail ⁻¹' D) '' stackCells C θ := by
  ext E
  simp only [mem_stackCells, mem_image]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, (image_cylinder_sectionSet_inclusion h θ i).symm⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, (image_cylinder_sectorSet_inclusion h θ j).symm⟩
  · rintro ⟨E, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, image_cylinder_sectionSet_inclusion h θ i⟩
    · exact Or.inr ⟨j, image_cylinder_sectorSet_inclusion h θ j⟩

end Restrict

/-- For pointwise strictly monotone `θ` with values in a nonempty densely ordered type without
endpoints, every cell of the stack over `C` lies over the whole of `C`. -/
theorem image_tail_of_mem_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] (hθ : ∀ x, StrictMono fun i ↦ θ i x) {E : Set (Fin (n + 1) → α)}
    (hE : E ∈ stackCells C θ) : Fin.tail '' E = C := by
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rw [image_tail_image_cylinder]
  · rw [fst_image_sectionSet, Subtype.coe_image_univ]
  · rw [fst_image_sectorSet hθ, Subtype.coe_image_univ]

/-- If over each set in `𝒟` a pointwise strictly ordered stack is chosen, with values in a nonempty
densely ordered type without endpoints, then the projections of all the cells of these stacks are
exactly the sets in `𝒟`. -/
theorem image_image_tail_iUnion_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] {𝒟 : Set (Set (Fin n → α))} {k : Set (Fin n → α) → ℕ}
    {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α}
    (hθ : ∀ C ∈ 𝒟, ∀ x, StrictMono fun i ↦ θ C i x) :
    image Fin.tail '' ⋃ C ∈ 𝒟, stackCells C (θ C) = 𝒟 := by
  ext D
  simp only [mem_image, mem_iUnion₂]
  constructor
  · rintro ⟨E, ⟨C, hC, hE⟩, rfl⟩
    rwa [image_tail_of_mem_stackCells (hθ C hC) hE]
  · intro hD
    exact ⟨_, ⟨D, hD, image_cylinder_sectorSet_mem_stackCells 0⟩,
      image_tail_of_mem_stackCells (hθ D hD) (image_cylinder_sectorSet_mem_stackCells 0)⟩

/-- For pointwise monotone `θ`, the cells of the stack over `C` cover the cylinder over `C`. -/
theorem sUnion_stackCells (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    ⋃₀ stackCells C θ = Fin.tail ⁻¹' C := by
  ext y
  refine ⟨fun ⟨E, hE, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact (mem_image_cylinder.1 hy).1
  · -- The point of the cylinder over `C` above `y` lies in a section or a sector.
    have hz : ((⟨Fin.tail y, h⟩, y 0) : C × α) ∈ (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j := by
      rw [iUnion_sectionSet_union_iUnion_sectorSet hθ]
      exact mem_univ _
    rcases hz with hz | hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact ⟨_, image_cylinder_sectionSet_mem_stackCells i, mem_image_cylinder.2 ⟨h, hi⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact ⟨_, image_cylinder_sectorSet_mem_stackCells j, mem_image_cylinder.2 ⟨h, hj⟩⟩

/-- For pointwise injective `θ`, distinct cells of the stack over `C` are disjoint. -/
theorem pairwiseDisjoint_stackCells (hθ : ∀ x, Injective fun i ↦ θ i x) :
    (stackCells C θ).PairwiseDisjoint id := by
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) _ (⟨i', rfl⟩ | ⟨j', rfl⟩) hne <;>
    rw [onFun, id, id, disjoint_image_iff cylinder_injective]
  · exact pairwise_disjoint_sectionSet hθ fun h ↦ hne (h ▸ rfl)
  · exact disjoint_sectionSet_sectorSet θ i j'
  · exact (disjoint_sectionSet_sectorSet θ i' j).symm
  · exact pairwise_disjoint_sectorSet θ fun h ↦ hne (h ▸ rfl)

/-- If over each set in `𝒟` a pointwise monotone stack is chosen, the cells of all these stacks
cover the cylinder over `⋃₀ 𝒟`. -/
theorem sUnion_biUnion_stackCells {𝒟 : Set (Set (Fin n → α))} {k : Set (Fin n → α) → ℕ}
    {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α}
    (hθ : ∀ C ∈ 𝒟, ∀ x, Monotone fun i ↦ θ C i x) :
    ⋃₀ (⋃ C ∈ 𝒟, stackCells C (θ C)) = Fin.tail ⁻¹' ⋃₀ 𝒟 := by
  simp_rw [sUnion_iUnion, iUnion₂_congr fun C hC ↦ sUnion_stackCells (hθ C hC),
    ← preimage_iUnion, ← sUnion_eq_biUnion]

/-- Every point of a cell in `stackCells C θ` projects under `Fin.tail` into `C`. -/
theorem tail_mem_of_mem_stackCells {E : Set (Fin (n + 1) → α)} (hE : E ∈ stackCells C θ)
    {v : Fin (n + 1) → α} (hv : v ∈ E) : Fin.tail v ∈ C := by
  rcases mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact (mem_image_cylinder.mp hv).1

/-- A stack of `k` distinct functions whose `k + 1` sectors are distinct has `2 * k + 1` cells. -/
theorem _root_.Function.Injective.ncard_stackCells (hθ : Injective θ)
    (hsector : Injective (sectorSet θ)) : (stackCells C θ).ncard = 2 * k + 1 := by
  have hcyl := cylinder_injective (S := C).image_injective
  have hsection : Injective fun i ↦ cylinder C '' sectionSet θ i := by
    simpa only [sectionSet_eq_graph, comp_def] using hcyl.comp (graph_injective.comp hθ)
  have hsector' : Injective fun j ↦ cylinder C '' sectorSet θ j := hcyl.comp hsector
  have hdisj : Disjoint (range fun i ↦ cylinder C '' sectionSet θ i)
      (range fun j ↦ cylinder C '' sectorSet θ j) := by
    refine disjoint_range_iff.2 fun i j ↦ hcyl.ne ?_
    rcases isEmpty_or_nonempty C with hC | hC
    · -- Over an empty base all sectors are empty, so there is only one, and there are no sections.
      exact absurd (hsector (Subsingleton.elim (sectorSet θ i.succ) (sectorSet θ 0)))
        (Fin.succ_ne_zero i)
    · exact (disjoint_sectionSet_sectorSet θ i j).ne (sectionSet_nonempty θ i).ne_empty
  rw [stackCells, ncard_union_eq hdisj (finite_range _) (finite_range _),
    ncard_range_of_injective hsection, ncard_range_of_injective hsector', Nat.card_fin,
    Nat.card_fin]
  ring

/-- A stack of `k` functions that are strictly ordered at some point of the base has `2 * k + 1`
cells: `k` sections and `k + 1` sectors. The functions take values in a densely ordered type without
a greatest element; if it has a least element, the lowest sector may be empty. -/
theorem _root_.StrictMono.ncard_stackCells [DenselyOrdered α] [NoMaxOrder α] {x : C}
    (hθ : StrictMono fun i ↦ θ i x) : (stackCells C θ).ncard = 2 * k + 1 := by
  refine Injective.ncard_stackCells (fun i i' h ↦ hθ.injective (congrFun h x))
    (Injective.of_lt_imp_ne fun j j' hj ↦ ?_)
  -- The sectors are disjoint, and the higher of the two is nonempty.
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
  exact ((pairwise_disjoint_sectorSet θ hj.ne').ne (hθ.sectorSet_succ_nonempty i).ne_empty).symm

/-- A stack of `k` functions that are strictly ordered at some point of the base has `2 * k + 1`
cells also when the functions take values in a densely ordered type without a least element; if it
has a greatest element, the highest sector may be empty. -/
theorem _root_.StrictMono.ncard_stackCells_of_noMinOrder [DenselyOrdered α] [NoMinOrder α] {x : C}
    (hθ : StrictMono fun i ↦ θ i x) : (stackCells C θ).ncard = 2 * k + 1 := by
  refine Injective.ncard_stackCells (fun i i' h ↦ hθ.injective (congrFun h x))
    (Injective.of_lt_imp_ne fun j j' hj ↦ ?_)
  -- The sectors are disjoint, and the lower of the two is nonempty.
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hj)
  exact (pairwise_disjoint_sectorSet θ hj.ne).ne (hθ.sectorSet_castSucc_nonempty i).ne_empty

/-- If `𝒟` is pairwise disjoint and each stack `θ C` is pointwise injective in its section index,
the cells of all these stacks are pairwise disjoint. -/
theorem pairwiseDisjoint_biUnion_stackCells {𝒟 : Set (Set (Fin n → α))}
    {k : Set (Fin n → α) → ℕ} {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α}
    (hdisj : 𝒟.PairwiseDisjoint id) (hθ : ∀ C ∈ 𝒟, ∀ x, Injective fun i ↦ θ C i x) :
    (⋃ C ∈ 𝒟, stackCells C (θ C)).PairwiseDisjoint id := by
  rintro E₁ hE₁ E₂ hE₂ hne
  obtain ⟨C₁, hC₁, hE₁C⟩ := mem_iUnion₂.mp hE₁
  obtain ⟨C₂, hC₂, hE₂C⟩ := mem_iUnion₂.mp hE₂
  rcases eq_or_ne C₁ C₂ with rfl | hCC
  · exact pairwiseDisjoint_stackCells (hθ C₁ hC₁) hE₁C hE₂C hne
  · exact disjoint_left.mpr fun v hv₁ hv₂ ↦ disjoint_left.mp (hdisj hC₁ hC₂ hCC)
      (tail_mem_of_mem_stackCells hE₁C hv₁) (tail_mem_of_mem_stackCells hE₂C hv₂)

/-- If over each member of a partition of `α ^ n` a pointwise strictly ordered stack is chosen, with
values in a nonempty densely ordered type without endpoints, then the cells of all these stacks
partition `α ^ (n + 1)`. -/
theorem isPartition_biUnion_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] {𝒟 : Set (Set (Fin n → α))} {k : Set (Fin n → α) → ℕ}
    {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α} (h𝒟 : Setoid.IsPartition 𝒟)
    (hθ : ∀ C ∈ 𝒟, ∀ x, StrictMono fun i ↦ θ C i x) :
    Setoid.IsPartition (⋃ C ∈ 𝒟, stackCells C (θ C)) := by
  refine PairwiseDisjoint.isPartition_of_exists_of_ne_empty
    (pairwiseDisjoint_biUnion_stackCells h𝒟.pairwiseDisjoint fun C hC x ↦ (hθ C hC x).injective)
    (fun y ↦ mem_sUnion.1 ?_) fun h₀ ↦ ?_
  · rw [sUnion_biUnion_stackCells fun C hC x ↦ (hθ C hC x).monotone, h𝒟.sUnion_eq_univ]
    exact mem_univ _
  · -- An empty cell would project onto an empty member of `𝒟`.
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 h₀
    exact h𝒟.1 (by rwa [← image_tail_of_mem_stackCells (hθ C hC) hE, image_empty] at hC)

/-- Every cell of a stack meets each line parallel to the distinguished axis in an
order-connected set: a point or nothing for a section, an open interval for a sector. -/
theorem ordConnected_setOf_cons_mem_of_mem_stackCells {E : Set (Fin (n + 1) → α)}
    (hE : E ∈ stackCells C θ) (x : Fin n → α) : {t | Fin.cons t x ∈ E}.OrdConnected := by
  -- Over `x ∈ C` the slice of `cylinder C '' A` is the fibre of `A` over `x`, else it is empty.
  have key {A : Set (C × α)} (hA : ∀ x, (Prod.mk x ⁻¹' A).OrdConnected) :
      {t | Fin.cons t x ∈ cylinder C '' A}.OrdConnected := by
    by_cases hx : x ∈ C
    · convert hA ⟨x, hx⟩ using 1
      ext t
      simp only [mem_ofPred_eq, mem_preimage, mem_image_cylinder, Fin.tail_cons, Fin.cons_zero]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
    · convert ordConnected_empty (α := α) using 1
      ext t
      simp only [mem_ofPred_eq, mem_image_cylinder, Fin.tail_cons, mem_empty_iff_false,
        iff_false]
      exact fun ⟨h, _⟩ ↦ hx h
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine key fun x ↦ ?_
    convert ordConnected_singleton (a := θ i x) using 1
    ext t
    simp [mem_sectionSet, eq_comm]
  · exact key (ordConnected_preimage_mk_sectorSet θ j)

omit [LinearOrder α] in
/-- A set whose projection lies in the base `C` is recovered from its preimage under the cylinder
over `C`. -/
theorem image_cylinder_preimage_eq {E : Set (Fin (n + 1) → α)}
    (hEC : Fin.tail '' E ⊆ C) : cylinder C '' (cylinder C ⁻¹' E) = E := by
  refine image_preimage_eq_of_subset fun y hy ↦ ?_
  rw [range_cylinder, mem_ofPred_eq]
  exact hEC (mem_image_of_mem _ hy)

/-- If the preimages under the cylinder over `C` of the cells of `𝒞` lying over `C` are exactly the
section and sector sets of a stack `θ`, then these cells are the cells of the stack. -/
theorem eq_stackCells_of_image_cylinder_preimage {𝒞 : Set (Set (Fin (n + 1) → α))}
    (hθ𝒜 : (cylinder C ⁻¹' ·) '' {E ∈ 𝒞 | Fin.tail '' E = C} =
      range (sectionSet θ) ∪ range (sectorSet θ)) :
    {E ∈ 𝒞 | Fin.tail '' E = C} = stackCells C θ := by
  ext E
  refine ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩
  · have hA : cylinder C ⁻¹' E ∈ (cylinder C ⁻¹' ·) '' {E ∈ 𝒞 | Fin.tail '' E = C} :=
      mem_image_of_mem _ hE
    rw [hθ𝒜] at hA
    rw [← image_cylinder_preimage_eq hE.2.subset]
    rcases hA with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact hi ▸ image_cylinder_sectionSet_mem_stackCells i
    · exact hj ▸ image_cylinder_sectorSet_mem_stackCells j
  · have hA : ∃ A ∈ (cylinder C ⁻¹' ·) '' {E ∈ 𝒞 | Fin.tail '' E = C}, cylinder C '' A = E := by
      rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨_, hθ𝒜 ▸ Or.inl (mem_range_self i), rfl⟩
      · exact ⟨_, hθ𝒜 ▸ Or.inr (mem_range_self j), rfl⟩
    obtain ⟨_, ⟨E', hE', rfl⟩, rfl⟩ := hA
    rwa [image_cylinder_preimage_eq hE'.2.subset]

end Order

/-- For continuous `θ` over a locally closed base, with values in a linear order with an
order-closed topology, every cell of the stack is locally closed. -/
theorem _root_.IsLocallyClosed.of_mem_stackCells [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {C : Set (Fin n → α)} {θ : Fin k → C → α} (hC : IsLocallyClosed C)
    (hc : ∀ i, Continuous (θ i)) {E : Set (Fin (n + 1) → α)} (hE : E ∈ stackCells C θ) :
    IsLocallyClosed E := by
  -- The cylinder over the locally closed set `C` is an embedding with locally closed range.
  have hrange : IsLocallyClosed (range (cylinder C)) := by
    rw [range_cylinder]
    exact hC.preimage (f := fun x : Fin (n + 1) → α ↦ Fin.tail x) (by fun_prop)
  have hcyl := isEmbedding_cylinder (S := C) |>.isInducing
  rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (isClosed_sectionSet (hc i)).isLocallyClosed.image hcyl hrange
  · exact (isOpen_sectorSet hc j).isLocallyClosed.image hcyl hrange

/-- For continuous, pointwise strictly monotone real `θ` over a connected base, every cell of the
stack is connected. -/
theorem isConnected_of_mem_stackCells {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hC : IsConnected C) (hc : ∀ i, Continuous (θ i)) (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C θ) : IsConnected E := by
  have := isConnected_iff_connectedSpace.1 hC
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (isConnected_sectionSet (hc i)).image _ continuous_cylinder.continuousOn
  · exact (isConnected_sectorSet hc hθ j).image _ continuous_cylinder.continuousOn

/-- **Lifting a preconnected family over a stack.** Let `Y ⊆ X × ℝ ^ n` be a preconnected set whose
points have second coordinate in `C`, and let `θ` be a continuous, pointwise strictly monotone real
stack over `C`. For every cell `E` of the stack, the points `(x, y)` of `X × ℝ ^ (n + 1)` with
`y ∈ E` and `(x, Fin.tail y) ∈ Y` form a preconnected set. -/
theorem isPreconnected_setOf_mem_of_mem_stackCells {X : Type*} [TopologicalSpace X]
    {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ} (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C θ)
    {Y : Set (X × (Fin n → ℝ))} (hY : IsPreconnected Y) (hYC : ∀ q ∈ Y, q.2 ∈ C) :
    IsPreconnected {q : X × (Fin (n + 1) → ℝ) | (q.1, Fin.tail q.2) ∈ Y ∧ q.2 ∈ E} := by
  have : PreconnectedSpace Y := Subtype.preconnectedSpace hY
  let φ : Y → C := fun y ↦ ⟨y.val.2, hYC _ y.property⟩
  have hφ : Continuous φ := by fun_prop
  let g : Y × ℝ → X × (Fin (n + 1) → ℝ) := fun z ↦ (z.1.val.1, Fin.cons z.2 z.1.val.2)
  have hg : Continuous g := by fun_prop
  -- The set is the image under `g` of the pullback of the cell along `φ`.
  have key (A : Set (C × ℝ)) : {q : X × (Fin (n + 1) → ℝ) | (q.1, Fin.tail q.2) ∈ Y ∧
      q.2 ∈ cylinder C '' A} = g '' (Prod.map φ id ⁻¹' A) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hxy, hyA⟩
      obtain ⟨_, hyA'⟩ := mem_image_cylinder.1 hyA
      exact ⟨(⟨(x, Fin.tail y), hxy⟩, y 0), hyA', Prod.ext rfl (Fin.cons_self_tail y)⟩
    · rintro ⟨⟨⟨⟨x', y'⟩, hxy'⟩, t⟩, hA, hxy⟩
      simp only [g, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      -- `Fin.tail (Fin.cons t y') = y'` and `Fin.cons t y' 0 = t` hold by definition.
      exact ⟨hxy', mem_image_cylinder.2 ⟨hYC _ hxy', hA⟩⟩
  rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [key, ← sectionSet_comp]
    exact (isPreconnected_sectionSet ((hc i).comp hφ)).image _ hg.continuousOn
  · rw [key, ← sectorSet_comp]
    exact (isPreconnected_sectorSet (fun i ↦ (hc i).comp hφ) (fun y ↦ hθ (φ y)) j).image _
      hg.continuousOn

end Ambient

end TauCeti
