/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.KnotTheory.Grid.Mirror
public import TauCeti.KnotTheory.Grid.Rotation

/-!
# Link components of a grid diagram

The `O`- and `X`-markings of a grid diagram determine an oriented link combinatorially. Starting
at the `O`-marking in column `c`, follow its horizontal segment to the `X`-marking in the same
row, then follow the vertical segment to the `O`-marking in that column. On column labels this is
the permutation

`c ↦ X⁻¹(O(c))`.

Its cycles are exactly the link components. This file packages that permutation, its cycle
decomposition and component count, and the predicate that the represented link is a knot. The
grid-diagram disjointness condition makes the component permutation fixed-point-free, so
Mathlib's cycle decomposition accounts for every marking, and the component count is also the
number of orbits `TauCeti.orbitCount` of the component permutation. The quotient
`GridDiagram.Components` indexes these components, and `componentOfColumn` identifies exactly
the columns on the same component. A component has its columns `componentColumns` and its `X`-
and `O`-marked squares `componentXSet` and `componentOSet`; the two markings of a row lie on the
same component (`componentOfColumn_X_transpose`), so the `X`- and the `O`-markings of a component
occupy the same rows (`sum_componentColumns_O_eq_sum_componentColumns_X`).

On a knot grid the component permutation is a single cycle through all columns, so it leads from
any base column to any other column; the least number of steps is the traversal index
`TauCeti.GridDiagram.IsKnot.traversalIndex`, which is less than the grid number and injective in
the target column.

Row relabeling leaves the component permutation unchanged, while column relabeling conjugates it.
Both relabelings induce equivalences of component indices. Diagonal reflection inverts the
component permutation up to conjugation by the `O`-marking permutation, so it also induces an
equivalence of component indices, sending the component of a column `c` to that of the column
`G.O c` of the reflected diagram.
Consequently the cycle type, component count, and knot predicate are preserved by both
relabelings, as well as by diagonal reflection, half-turn rotation, and exchanging `O` with `X`.

## Main definitions

* `TauCeti.GridDiagram.componentPerm`: the permutation obtained by following one horizontal and
  one vertical grid segment.
* `TauCeti.GridDiagram.componentCycles`: the cycle factors representing the link components.
* `TauCeti.GridDiagram.componentCycleType`: the multiset of component sizes.
* `TauCeti.GridDiagram.componentCount`: the number of represented link components.
* `TauCeti.GridDiagram.Components`: the component index type, given by permutation orbits.
* `TauCeti.GridDiagram.componentOfColumn`: the component containing a column.
* `TauCeti.GridDiagram.componentColumns`, `TauCeti.GridDiagram.componentXSet`,
  `TauCeti.GridDiagram.componentOSet`: the columns and the marked squares of one component.
* `TauCeti.GridDiagram.componentsRelabelRowsEquiv`,
  `TauCeti.GridDiagram.componentsRelabelColumnsEquiv`: component equivalences under relabeling.
* `TauCeti.GridDiagram.componentsTransposeEquiv`: the component equivalence under diagonal
  reflection.
* `TauCeti.GridDiagram.IsKnot`: the represented link has exactly one component.
* `TauCeti.GridDiagram.IsKnot.traversalIndex`: on a knot grid, the number of steps of the
  component permutation from a base column to a column.

## Main results

* `TauCeti.GridDiagram.exists_bijOn_componentOfColumn` and
  `TauCeti.GridDiagram.card_eq_componentCount_of_bijOn`: some set of columns contains exactly one
  column of each link component, and every such set has `componentCount` columns.

## References

The knot-versus-link distinction made here is needed by the knot invariant `τ` and by grid homology
of links. The component traversal follows Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Chapter 3.
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The permutation of `O`-marking columns obtained by traversing one horizontal segment from
`O` to `X`, then the vertical segment back to `O`.

Thus `componentPerm G c = G.X.transpose (G.O c)`. Its permutation cycles are the components of
the oriented link represented by `G`. -/
def componentPerm : Equiv.Perm (Fin n) :=
  G.X.toPerm⁻¹ * G.O.toPerm

/-- The component permutation is the `O`-marking permutation followed by the inverse of the
`X`-marking permutation. Downstream modules use this defining formula to read off the component
permutation of a diagram whose two marking permutations are known. -/
theorem componentPerm_def : G.componentPerm = G.X.toPerm⁻¹ * G.O.toPerm :=
  (rfl)

/-- Applying the component permutation follows the `O`-marking's row to its unique
`X`-marking column. -/
@[simp]
theorem componentPerm_apply (c : Fin n) :
    G.componentPerm c = G.X.transpose (G.O c) := by
  rw [componentPerm_def, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, GridState.transpose_apply]

/-- The component permutation sends `c` to `d` exactly when the `X`-marking of column `d` lies in
the row of the `O`-marking of column `c`. -/
theorem componentPerm_apply_eq_iff {c d : Fin n} : G.componentPerm c = d ↔ G.X d = G.O c := by
  rw [componentPerm_apply]
  constructor
  · rintro rfl
    exact G.X.apply_transpose_apply _
  · intro h
    rw [← h, GridState.transpose_apply_apply]

/-- The `X`-marking of column `componentPerm c` lies in the row of the `O`-marking of column
`c`. -/
theorem X_componentPerm_apply (c : Fin n) : G.X (G.componentPerm c) = G.O c :=
  G.componentPerm_apply_eq_iff.mp rfl

/-- The `O`-marking in the row of the `X`-marking of column `componentPerm c` is the `O`-marking
of column `c`: the component permutation walks from `O_c` along its row to that `X`-marking. -/
theorem O_transpose_X_componentPerm (c : Fin n) :
    G.O.transpose (G.X (G.componentPerm c)) = c := by
  rw [X_componentPerm_apply, GridState.transpose_apply_apply]

/-- The component permutation has no fixed columns, because an `O` and an `X` cannot occupy the
same square. -/
theorem componentPerm_apply_ne_self (c : Fin n) : G.componentPerm c ≠ c := by
  intro h
  apply G.disjoint c
  simpa [componentPerm] using congrArg (fun d => G.X d) h

/-- Every column belongs to the support of the component permutation. -/
@[simp]
theorem support_componentPerm : G.componentPerm.supportFinset = Finset.univ := by
  ext c
  simpa only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_univ, iff_true] using
    G.componentPerm_apply_ne_self c

/-- The cycle factors of the component permutation. Each factor is one component of the
represented link, expressed as a cyclic permutation of its `O`-marking columns. -/
def componentCycles : Finset (Equiv.Perm (Fin n)) :=
  G.componentPerm.cycleFactorsFinset

/-- A permutation is a component cycle exactly when it is a cycle agreeing with the component
permutation throughout its support. -/
@[simp]
theorem mem_componentCycles_iff (c : Equiv.Perm (Fin n)) :
    c ∈ G.componentCycles ↔
      c.IsCycle ∧ ∀ a ∈ c.supportFinset, c a = G.componentPerm a := by
  rw [componentCycles, Equiv.Perm.mem_cycleFactorsFinset_iff]

/-- The multiset of component sizes of the link represented by a grid diagram. -/
def componentCycleType : Multiset ℕ :=
  G.componentPerm.cycleType

/-- The component-size multiset is the cycle type of the component permutation. -/
theorem componentCycleType_def :
    G.componentCycleType = G.componentPerm.cycleType :=
  (rfl)

/-- The number of components of the link represented by a grid diagram. -/
def componentCount : ℕ :=
  G.componentCycleType.card

/-- The component count is the cardinality of the component-size multiset. -/
theorem componentCount_def :
    G.componentCount = G.componentCycleType.card :=
  (rfl)

/-- The number of component cycles agrees with `componentCount`. -/
@[simp]
theorem card_componentCycles : G.componentCycles.card = G.componentCount := by
  simp [componentCycles, componentCount, componentCycleType, Equiv.Perm.cycleType_def]

/-- The component sizes sum to the grid size: every marking belongs to exactly one component. -/
@[simp]
theorem sum_componentCycleType : G.componentCycleType.sum = n := by
  rw [componentCycleType, Equiv.Perm.sum_cycleType, support_componentPerm,
    Finset.card_univ, Fintype.card_fin]

/-- The number of components is the number of orbits of the component permutation. Every orbit
is a genuine cycle here, since the component permutation has no fixed column. -/
theorem componentCount_eq_orbitCount : G.componentCount = orbitCount G.componentPerm := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition,
    Equiv.Perm.parts_partition_eq_cycleType G.support_componentPerm,
    componentCount, componentCycleType]

/-- The components of a grid diagram, indexed by the orbits of its component permutation. -/
abbrev Components := Quotient (Equiv.Perm.SameCycle.setoid G.componentPerm)

/-- Equality of components is decided by the cycle structure of the component permutation. -/
instance : DecidableEq G.Components :=
  @Quotient.decidableEq _ _ fun a b => inferInstanceAs (Decidable (G.componentPerm.SameCycle a b))

/-- A grid diagram has finitely many components. -/
instance : Fintype G.Components :=
  @Quotient.fintype _ _ _ fun a b => inferInstanceAs (Decidable (G.componentPerm.SameCycle a b))

/-- The link component containing the `O`-marking in a column. -/
def componentOfColumn (c : Fin n) : G.Components := Quotient.mk _ c

/-- The component of a column is its orbit class under the component permutation. -/
theorem componentOfColumn_def (c : Fin n) : G.componentOfColumn c = Quotient.mk _ c :=
  (rfl)

/-- Two columns index the same component exactly when they lie in the same component cycle. -/
@[simp]
theorem componentOfColumn_eq_iff {c d : Fin n} :
    G.componentOfColumn c = G.componentOfColumn d ↔ G.componentPerm.SameCycle c d :=
  Quotient.eq

/-- Every link component contains an `O`-marking column. -/
theorem componentOfColumn_surjective : Function.Surjective G.componentOfColumn :=
  Quotient.mk_surjective

/-- Projecting the representative of a component recovers that component. -/
@[simp]
theorem componentOfColumn_out (q : G.Components) : G.componentOfColumn q.out = q :=
  Quotient.out_eq q

/-- The cardinality of the component index type is the component count of the diagram. -/
theorem natCard_components : Nat.card G.Components = G.componentCount := by
  rw [componentCount_eq_orbitCount, orbitCount_def]

/-- The number of components of a grid diagram is its component count. -/
@[simp]
theorem card_components : Fintype.card G.Components = G.componentCount := by
  rw [← Nat.card_eq_fintype_card, natCard_components]

/-- The columns whose markings lie on the link component `q`. -/
def componentColumns (q : G.Components) : Finset (Fin n) :=
  Finset.univ.filter fun c => G.componentOfColumn c = q

/-- The columns of a component as the fibre of `componentOfColumn`. -/
theorem componentColumns_def (q : G.Components) :
    G.componentColumns q = Finset.univ.filter fun c => G.componentOfColumn c = q :=
  (rfl)

/-- A column lies on a component exactly when its component is that component. -/
@[simp]
theorem mem_componentColumns {q : G.Components} {c : Fin n} :
    c ∈ G.componentColumns q ↔ G.componentOfColumn c = q := by
  simp [componentColumns]

/-- The `X`-marked squares on the link component `q`. -/
def componentXSet (q : G.Components) : Finset (Fin n × Fin n) :=
  G.XSet.filter fun p => G.componentOfColumn p.1 = q

/-- The `X`-markings of a component as a filter of the `X`-markings. -/
theorem componentXSet_def (q : G.Components) :
    G.componentXSet q = G.XSet.filter fun p => G.componentOfColumn p.1 = q :=
  (rfl)

/-- A square is an `X`-marking of a component exactly when it is an `X`-marking whose column lies
on that component. -/
@[simp]
theorem mem_componentXSet {q : G.Components} {p : Fin n × Fin n} :
    p ∈ G.componentXSet q ↔ G.X p.1 = p.2 ∧ G.componentOfColumn p.1 = q := by
  simp [componentXSet]

/-- The `O`-marked squares on the link component `q`. -/
def componentOSet (q : G.Components) : Finset (Fin n × Fin n) :=
  G.OSet.filter fun p => G.componentOfColumn p.1 = q

/-- The `O`-markings of a component as a filter of the `O`-markings. -/
theorem componentOSet_def (q : G.Components) :
    G.componentOSet q = G.OSet.filter fun p => G.componentOfColumn p.1 = q :=
  (rfl)

/-- A square is an `O`-marking of a component exactly when it is an `O`-marking whose column lies
on that component. -/
@[simp]
theorem mem_componentOSet {q : G.Components} {p : Fin n × Fin n} :
    p ∈ G.componentOSet q ↔ G.O p.1 = p.2 ∧ G.componentOfColumn p.1 = q := by
  simp [componentOSet]

/-- The `X`-marking and the `O`-marking of a row lie on the same component: the component
permutation carries the column of the `O`-marking to the column of the `X`-marking. -/
theorem componentOfColumn_X_transpose (r : Fin n) :
    G.componentOfColumn (G.X.transpose r) = G.componentOfColumn (G.O.transpose r) := by
  have h : G.componentPerm (G.O.transpose r) = G.X.transpose r := by
    rw [componentPerm_apply_eq_iff, GridState.apply_transpose_apply,
      GridState.apply_transpose_apply]
  rw [← h, componentOfColumn_eq_iff]
  exact (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

/-- The component permutation preserves the component of a column. -/
theorem componentOfColumn_componentPerm (c : Fin n) :
    G.componentOfColumn (G.componentPerm c) = G.componentOfColumn c :=
  G.componentOfColumn_eq_iff.mpr (Equiv.Perm.sameCycle_apply_left.mpr (.refl _ _))

/-- A sum over the `X`-markings of a component is a sum over its columns. -/
theorem sum_componentXSet {M : Type*} [AddCommMonoid M] (q : G.Components)
    (f : Fin n × Fin n → M) :
    ∑ p ∈ G.componentXSet q, f p = ∑ c ∈ G.componentColumns q, f (c, G.X c) := by
  rw [componentXSet_def, componentColumns_def, Finset.sum_filter, Finset.sum_filter, XSet_def,
    GridState.sum_pointSet]

/-- A sum over the `O`-markings of a component is a sum over its columns. -/
theorem sum_componentOSet {M : Type*} [AddCommMonoid M] (q : G.Components)
    (f : Fin n × Fin n → M) :
    ∑ p ∈ G.componentOSet q, f p = ∑ c ∈ G.componentColumns q, f (c, G.O c) := by
  rw [componentOSet_def, componentColumns_def, Finset.sum_filter, Finset.sum_filter, OSet_def,
    GridState.sum_pointSet]

/-- **The `O`- and the `X`-markings of a component occupy the same rows.** The component
permutation maps the columns of a component bijectively to themselves, and the `X`-marking of the
column `componentPerm c` lies in the row of the `O`-marking of `c`. -/
theorem sum_componentColumns_O_eq_sum_componentColumns_X {M : Type*} [AddCommMonoid M]
    (q : G.Components) (f : Fin n → M) :
    ∑ c ∈ G.componentColumns q, f (G.O c) = ∑ c ∈ G.componentColumns q, f (G.X c) :=
  Finset.sum_equiv G.componentPerm
    (fun c => by rw [mem_componentColumns, mem_componentColumns, componentOfColumn_componentPerm])
    fun c _ => by rw [X_componentPerm_apply]

/-- A sum over the columns of every component is a sum over all columns. -/
theorem sum_sum_componentColumns {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ q, ∑ c ∈ G.componentColumns q, f c = ∑ c, f c := by
  simp only [componentColumns_def]
  exact Finset.sum_fiberwise _ _ _

/-- The component grid sizes `n_q` add up to the grid size. -/
theorem sum_card_componentColumns : ∑ q, (G.componentColumns q).card = n := by
  simpa using G.sum_sum_componentColumns fun _ => (1 : ℕ)

/-! ### One column on each link component -/

/-- Some set of columns contains exactly one column of each link component. -/
theorem exists_bijOn_componentOfColumn :
    ∃ S : Finset (Fin n), Set.BijOn G.componentOfColumn S Set.univ := by
  classical
  refine ⟨Finset.univ.image fun q : G.Components => q.out, fun _ _ => Set.mem_univ _, ?_,
    fun q _ => ⟨q.out, by simp, G.componentOfColumn_out q⟩⟩
  rintro _ hx _ hy hxy
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hy
  rw [G.componentOfColumn_out, G.componentOfColumn_out] at hxy
  rw [hxy]

/-- A set containing exactly one column of each link component has as many columns as there are
components. -/
theorem card_eq_componentCount_of_bijOn {S : Finset (Fin n)}
    (hS : Set.BijOn G.componentOfColumn S Set.univ) : S.card = G.componentCount := by
  rw [← G.card_components, ← Finset.card_univ]
  exact Set.BijOn.finsetCard_eq _ (by rwa [Finset.coe_univ])

/-- If the columns `S` meet every link component, every column lies on the component of a column
of `S`. -/
theorem exists_mem_sameCycle_of_surjOn {S : Finset (Fin n)}
    (hS : Set.SurjOn G.componentOfColumn S Set.univ) (t : Fin n) :
    ∃ i ∈ S, G.componentPerm.SameCycle t i := by
  obtain ⟨i, hi, hit⟩ := hS (Set.mem_univ (G.componentOfColumn t))
  exact ⟨i, hi, (G.componentOfColumn_eq_iff.mp hit).symm⟩

/-- The set of all columns meets every link component. -/
theorem surjOn_componentOfColumn_univ :
    Set.SurjOn G.componentOfColumn (Finset.univ : Finset (Fin n)) Set.univ := by
  rw [Finset.coe_univ, Set.surjOn_univ]
  exact G.componentOfColumn_surjective

/-! ### Knot grids -/

/-- A grid diagram represents a knot when its component permutation has exactly one cycle. -/
def IsKnot : Prop :=
  G.componentCount = 1

/-- A grid diagram is a knot diagram exactly when its component count is one. -/
theorem isKnot_def : G.IsKnot ↔ G.componentCount = 1 :=
  Iff.rfl

/-- A grid diagram represents a knot exactly when its component permutation is a single
nontrivial cycle. -/
theorem isKnot_iff_componentPerm_isCycle :
    G.IsKnot ↔ G.componentPerm.IsCycle := by
  rw [IsKnot, componentCount, componentCycleType,
    Equiv.Perm.card_cycleType_eq_one]

/-- The sole component of a knot grid contains all `n` markings. -/
theorem IsKnot.componentCycleType_eq (hG : G.IsKnot) :
    G.componentCycleType = {n} := by
  rw [componentCycleType, (G.isKnot_iff_componentPerm_isCycle.mp hG).cycleType,
    support_componentPerm, Finset.card_univ, Fintype.card_fin]

/-- A grid diagram has no link components exactly when its size is zero. -/
@[simp]
theorem componentCount_eq_zero_iff : G.componentCount = 0 ↔ n = 0 := by
  constructor
  · intro h
    rw [componentCount] at h
    have htype : G.componentCycleType = 0 := Multiset.card_eq_zero.mp h
    simpa [htype] using (G.sum_componentCycleType).symm
  · intro h
    subst n
    rw [componentCount, componentCycleType]
    have hperm : G.componentPerm = 1 := Subsingleton.elim _ _
    simp [hperm]

/-- The empty grid has no link components. -/
@[simp]
theorem componentCount_eq_zero_of_zero (G : GridDiagram 0) :
    G.componentCount = 0 :=
  G.componentCount_eq_zero_iff.mpr rfl

/-- An empty grid does not represent a knot. -/
@[simp]
theorem not_isKnot_of_zero (G : GridDiagram 0) : ¬G.IsKnot := by
  rw [IsKnot, componentCount_eq_zero_of_zero]
  exact Nat.zero_ne_one

/-- A knot grid has at least one column. -/
theorem IsKnot.ne_zero {G : GridDiagram n} (hG : G.IsKnot) : n ≠ 0 := by
  rintro rfl
  exact not_isKnot_of_zero G hG

/-- On a knot grid the component permutation, a single cycle through all columns, leads from any
column to any other. -/
theorem IsKnot.exists_pow_componentPerm_apply_eq {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c : Fin n) : ∃ k : ℕ, (G.componentPerm ^ k) c₀ = c :=
  (G.isKnot_iff_componentPerm_isCycle.mp hG).exists_pow_eq (G.componentPerm_apply_ne_self c₀)
    (G.componentPerm_apply_ne_self c)

/-- On a knot grid, any two columns lie in the same cycle of the component permutation. -/
theorem IsKnot.sameCycle_componentPerm {G : GridDiagram n} (hG : G.IsKnot) (c₀ c : Fin n) :
    G.componentPerm.SameCycle c₀ c :=
  (G.isKnot_iff_componentPerm_isCycle.mp hG).sameCycle (G.componentPerm_apply_ne_self c₀)
    (G.componentPerm_apply_ne_self c)

/-- On a knot grid, a single column contains exactly one column of each link component. -/
theorem IsKnot.bijOn_componentOfColumn_singleton {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n) :
    Set.BijOn G.componentOfColumn ({i} : Finset (Fin n)) Set.univ := by
  rw [Finset.coe_singleton]
  refine ⟨Set.mapsTo_univ _ _, Set.injOn_singleton _ _, fun q _ => ?_⟩
  obtain ⟨c, rfl⟩ := G.componentOfColumn_surjective q
  exact ⟨i, rfl, G.componentOfColumn_eq_iff.mpr (hG.sameCycle_componentPerm i c)⟩

/-- The **traversal index** of a column `c` from a base column `c₀` of a knot grid: the least
number of steps of the component permutation leading from `c₀` to `c`. -/
def IsKnot.traversalIndex {G : GridDiagram n} (hG : G.IsKnot) (c₀ c : Fin n) : ℕ :=
  Nat.find (hG.exists_pow_componentPerm_apply_eq c₀ c)

section traversalIndex

variable {G} (hG : G.IsKnot) (c₀ : Fin n)

/-- The component permutation leads from the base column to `c` in `traversalIndex c₀ c` steps. -/
@[simp]
theorem IsKnot.pow_traversalIndex_apply (c : Fin n) :
    (G.componentPerm ^ hG.traversalIndex c₀ c) c₀ = c :=
  Nat.find_spec (hG.exists_pow_componentPerm_apply_eq c₀ c)

/-- The traversal index is at most any number of steps leading from the base column to `c`. -/
theorem IsKnot.traversalIndex_le {c : Fin n} {k : ℕ} (hk : (G.componentPerm ^ k) c₀ = c) :
    hG.traversalIndex c₀ c ≤ k :=
  Nat.find_min' _ hk

/-- The base column has traversal index `0`. -/
@[simp]
theorem IsKnot.traversalIndex_self : hG.traversalIndex c₀ c₀ = 0 :=
  Nat.le_zero.mp (hG.traversalIndex_le c₀ (pow_zero G.componentPerm ▸ rfl))

/-- The traversal index is less than the grid number. -/
theorem IsKnot.traversalIndex_lt (c : Fin n) : hG.traversalIndex c₀ c < n := by
  have hcyc := G.isKnot_iff_componentPerm_isCycle.mp hG
  have horder : orderOf G.componentPerm = n := by
    rw [hcyc.orderOf, support_componentPerm, Finset.card_univ, Fintype.card_fin]
  have hn : 0 < n := Nat.pos_of_ne_zero hG.ne_zero
  have hk := hG.pow_traversalIndex_apply c₀ c
  rw [← pow_mod_orderOf, horder] at hk
  exact (hG.traversalIndex_le c₀ hk).trans_lt (Nat.mod_lt _ hn)

/-- Distinct columns have distinct traversal indices. -/
theorem IsKnot.traversalIndex_injective : Function.Injective (hG.traversalIndex c₀) :=
  fun c c' h => by
    rw [← hG.pow_traversalIndex_apply c₀ c, ← hG.pow_traversalIndex_apply c₀ c', h]

end traversalIndex

/-- Every `2 × 2` grid diagram represents a knot. Its fixed-point-free component permutation is
the transposition of the two columns. -/
@[simp]
theorem isKnot_of_two (G : GridDiagram 2) : G.IsKnot := by
  rw [isKnot_iff_componentPerm_isCycle]
  apply Equiv.Perm.IsSwap.isCycle
  rw [← Equiv.Perm.card_supportFinset_eq_two, support_componentPerm,
    Finset.card_univ, Fintype.card_fin]

/-! ### Traversing a knot -/

/-- The component permutation of a knot grid is a single cycle through all columns. -/
theorem IsKnot.isCycleOn_componentPerm {G : GridDiagram n} (hG : G.IsKnot) :
    G.componentPerm.IsCycleOn Set.univ := by
  have h := (G.isKnot_iff_componentPerm_isCycle.mp hG).isCycleOn
  rwa [Set.eq_univ_of_forall (s := {c | G.componentPerm c ≠ c}) G.componentPerm_apply_ne_self] at h

/-- The **traversal** of a knot grid from the column `c₀`: step `t` reaches the column
`componentPerm ^ t c₀`, after `t` horizontal and `t` vertical segments. The component permutation
of a knot is a single cycle through all `n` columns, so the first `n` steps reach every column
exactly once. -/
noncomputable def IsKnot.traversal {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (fun t ↦ (G.componentPerm ^ (t : ℕ)) c₀) <|
    Finite.injective_iff_bijective.1 fun s t h ↦ Fin.ext <|
      (Finset.coe_univ (α := Fin n) ▸ hG.isCycleOn_componentPerm).injOn_pow_apply
        (Finset.mem_univ c₀) (by simp) (by simp) h

@[simp]
theorem IsKnot.traversal_apply {G : GridDiagram n} (hG : G.IsKnot) (c₀ t : Fin n) :
    hG.traversal c₀ t = (G.componentPerm ^ (t : ℕ)) c₀ :=
  (rfl)

/-- The traversal from `c₀` starts at `c₀`. -/
@[simp]
theorem IsKnot.val_traversal_symm_self {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    ((hG.traversal c₀).symm c₀ : ℕ) = 0 := by
  have h : c₀ = hG.traversal c₀ ⟨0, c₀.pos⟩ := by simp
  rw [(Equiv.symm_apply_eq _).2 h]

/-- Each step of the traversal follows the component permutation: the column after `c` is reached
one step after `c`, unless it is the starting column `c₀`, which the traversal returns to after
`n` steps. -/
theorem IsKnot.val_traversal_symm_componentPerm {G : GridDiagram n} (hG : G.IsKnot)
    {c₀ c : Fin n} (hc : G.componentPerm c ≠ c₀) :
    ((hG.traversal c₀).symm (G.componentPerm c) : ℕ) = (hG.traversal c₀).symm c + 1 := by
  set t := (hG.traversal c₀).symm c
  have ht : (G.componentPerm ^ (t : ℕ)) c₀ = c := (hG.traversal c₀).apply_symm_apply c
  have hstep : (G.componentPerm ^ ((t : ℕ) + 1)) c₀ = G.componentPerm c := by
    rw [pow_succ', Equiv.Perm.mul_apply, ht]
  have hlt : (t : ℕ) + 1 < n := by
    refine (Nat.add_one_le_of_lt t.isLt).lt_of_ne fun h ↦ hc ?_
    rw [← hstep, h]
    have hcyc := Finset.coe_univ (α := Fin n) ▸ hG.isCycleOn_componentPerm
    simpa using hcyc.pow_card_apply (Finset.mem_univ c₀)
  have hnext : G.componentPerm c = hG.traversal c₀ ⟨t + 1, hlt⟩ := by simp [hstep]
  rw [(Equiv.symm_apply_eq _).2 hnext]

/-! ### Naturality under grid symmetries -/

/-- Relabeling rows does not change the component permutation: the common row relabeling cancels
between the `O`- and `X`-marking permutations. -/
@[simp]
theorem componentPerm_relabelRows (ρ : Equiv.Perm (Fin n)) :
    (G.relabelRows ρ).componentPerm = G.componentPerm := by
  ext c
  simp [componentPerm_apply]

/-- Relabeling columns conjugates the component permutation by the column relabeling. -/
theorem componentPerm_relabelColumns (κ : Equiv.Perm (Fin n)) : (G.relabelColumns κ).componentPerm =
      κ * G.componentPerm * κ⁻¹ := by
  ext c
  simp [componentPerm_apply]

/-- Row relabeling preserves the component index of each column. -/
def componentsRelabelRowsEquiv (ρ : Equiv.Perm (Fin n)) :
    G.Components ≃ (G.relabelRows ρ).Components :=
  Equiv.sameCycleQuotientCongr (Equiv.refl _) (by
    rw [componentPerm_relabelRows]
    rfl)

/-- Row relabeling sends the component of a column to the component of that same column. -/
@[simp]
theorem componentsRelabelRowsEquiv_componentOfColumn (ρ : Equiv.Perm (Fin n)) (c : Fin n) :
    G.componentsRelabelRowsEquiv ρ (G.componentOfColumn c) =
      (G.relabelRows ρ).componentOfColumn c := by
  unfold componentsRelabelRowsEquiv componentOfColumn
  exact Equiv.sameCycleQuotientCongr_mk _ _ _

/-- The inverse row relabeling equivalence retains the column labeling of components. -/
@[simp]
theorem componentsRelabelRowsEquiv_symm_componentOfColumn
    (ρ : Equiv.Perm (Fin n)) (c : Fin n) :
    (G.componentsRelabelRowsEquiv ρ).symm ((G.relabelRows ρ).componentOfColumn c) =
      G.componentOfColumn c := by
  rw [Equiv.symm_apply_eq, componentsRelabelRowsEquiv_componentOfColumn]

/-- Column relabeling induces the corresponding relabeling of component indices. -/
def componentsRelabelColumnsEquiv (κ : Equiv.Perm (Fin n)) :
    G.Components ≃ (G.relabelColumns κ).Components :=
  Equiv.sameCycleQuotientCongr κ (by
    rw [componentPerm_relabelColumns]
    rfl)

/-- Column relabeling sends the component of `c` to the component of its relabeled column. -/
@[simp]
theorem componentsRelabelColumnsEquiv_componentOfColumn (κ : Equiv.Perm (Fin n)) (c : Fin n) :
    G.componentsRelabelColumnsEquiv κ (G.componentOfColumn c) =
      (G.relabelColumns κ).componentOfColumn (κ c) := by
  unfold componentsRelabelColumnsEquiv componentOfColumn
  exact Equiv.sameCycleQuotientCongr_mk _ _ _

/-- The inverse column relabeling equivalence restores the original column labels. -/
@[simp]
theorem componentsRelabelColumnsEquiv_symm_componentOfColumn
    (κ : Equiv.Perm (Fin n)) (c : Fin n) :
    (G.componentsRelabelColumnsEquiv κ).symm ((G.relabelColumns κ).componentOfColumn c) =
      G.componentOfColumn (κ.symm c) := by
  rw [Equiv.symm_apply_eq, componentsRelabelColumnsEquiv_componentOfColumn,
    Equiv.apply_symm_apply]

/-- Row relabeling preserves the component cycles. -/
@[simp]
theorem componentCycles_relabelRows (ρ : Equiv.Perm (Fin n)) :
    (G.relabelRows ρ).componentCycles = G.componentCycles := by
  simp [componentCycles]

/-- Column relabeling transports component cycles by conjugation. -/
theorem mem_componentCycles_relabelColumns (κ c : Equiv.Perm (Fin n)) :
    κ * c * κ⁻¹ ∈ (G.relabelColumns κ).componentCycles ↔
      c ∈ G.componentCycles := by
  rw [componentCycles, componentPerm_relabelColumns, componentCycles,
    Equiv.Perm.mem_cycleFactorsFinset_conj]

/-- Row relabeling preserves the component-size multiset. -/
@[simp]
theorem componentCycleType_relabelRows (ρ : Equiv.Perm (Fin n)) :
    (G.relabelRows ρ).componentCycleType = G.componentCycleType := by
  rw [componentCycleType, componentPerm_relabelRows, componentCycleType]

/-- Column relabeling preserves the component-size multiset. -/
@[simp]
theorem componentCycleType_relabelColumns (κ : Equiv.Perm (Fin n)) :
    (G.relabelColumns κ).componentCycleType = G.componentCycleType := by
  rw [componentCycleType, componentPerm_relabelColumns, Equiv.Perm.cycleType_conj,
    componentCycleType]

/-- Exchanging the `O`- and `X`-markings inverts the component permutation. -/
@[simp]
theorem componentPerm_swapMarkings :
    G.swapMarkings.componentPerm = G.componentPerm⁻¹ := by
  simp [componentPerm]

/-- Exchanging the marking types reverses every component cycle. -/
theorem mem_componentCycles_swapMarkings (c : Equiv.Perm (Fin n)) :
    c⁻¹ ∈ G.swapMarkings.componentCycles ↔ c ∈ G.componentCycles := by
  rw [componentCycles, componentPerm_swapMarkings, componentCycles]
  have aux : ∀ {g c : Equiv.Perm (Fin n)}, c ∈ g.cycleFactorsFinset →
      c⁻¹ ∈ g⁻¹.cycleFactorsFinset := by
    intro g c hmem
    have hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmem
    rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
    refine ⟨hc.1.inv, ?_⟩
    intro a ha
    rw [Equiv.Perm.supportFinset_inv] at ha
    have hga : g⁻¹ a ∈ c.supportFinset := by
      rw [← Equiv.Perm.mem_cycleFactorsFinset_supportFinset hmem (g⁻¹ a)]
      simpa using ha
    apply c.injective
    simpa using (hc.2 (g⁻¹ a) hga).symm
  refine ⟨fun h ↦ ?_, aux⟩
  simpa using aux (g := G.componentPerm⁻¹) (c := c⁻¹) h

/-- Exchanging the two marking types preserves the component-size multiset. -/
@[simp]
theorem componentCycleType_swapMarkings :
    G.swapMarkings.componentCycleType = G.componentCycleType := by
  rw [componentCycleType, componentPerm_swapMarkings, Equiv.Perm.cycleType_inv,
    componentCycleType]

/-- Diagonal reflection conjugates the inverse component permutation by the `X`-marking
permutation. -/
theorem componentPerm_transpose :
  G.transpose.componentPerm =
      G.X.toPerm * G.componentPerm⁻¹ * G.X.toPerm⁻¹ := by
  ext c
  simp [componentPerm, GridState.transpose]

/-- Diagonal reflection inverts the component permutation transported along the `O`-marking
permutation, which carries each column to the row of its `O`-marking. -/
theorem componentPerm_transpose_eq_inv_permCongr :
    G.transpose.componentPerm = (G.O.toPerm.permCongr G.componentPerm)⁻¹ := by
  rw [componentPerm_transpose, componentPerm_def]
  ext c
  simp

/-- Diagonal reflection carries the component of a column to the component of the row of its
`O`-marking, which is a column of the reflected diagram. -/
def componentsTransposeEquiv : G.Components ≃ G.transpose.Components :=
  Quotient.congr G.O.toPerm fun a b ↦ by
    have h := Equiv.Perm.sameCycle_permCongr G.componentPerm G.O.toPerm (x := a) (y := b)
    rw [← Equiv.Perm.sameCycle_inv, ← componentPerm_transpose_eq_inv_permCongr] at h
    exact h.symm

/-- Diagonal reflection sends the component of `c` to the component of the column `G.O c` of the
reflected diagram. -/
@[simp]
theorem componentsTransposeEquiv_componentOfColumn (c : Fin n) :
    G.componentsTransposeEquiv (G.componentOfColumn c) = G.transpose.componentOfColumn (G.O c) :=
  (rfl)

/-- The inverse reflection equivalence sends the component of a column of the reflected diagram to
the component of the column whose `O`-marking lies in that row. -/
@[simp]
theorem componentsTransposeEquiv_symm_componentOfColumn (c : Fin n) :
    G.componentsTransposeEquiv.symm (G.transpose.componentOfColumn c) =
      G.componentOfColumn (G.O.toPerm.symm c) := by
  rw [Equiv.symm_apply_eq, componentsTransposeEquiv_componentOfColumn]
  exact congrArg _ (G.O.toPerm.apply_symm_apply c).symm

/-- Diagonal reflection transports component cycles by inversion and conjugation. -/
theorem mem_componentCycles_transpose (c : Equiv.Perm (Fin n)) :
    G.X.toPerm * c⁻¹ * G.X.toPerm⁻¹ ∈ G.transpose.componentCycles ↔
      c ∈ G.componentCycles := by
  rw [componentCycles, componentPerm_transpose,
    Equiv.Perm.mem_cycleFactorsFinset_conj]
  simpa [componentCycles, componentPerm_swapMarkings] using
    G.mem_componentCycles_swapMarkings c

/-- Diagonal reflection preserves the component-size multiset. -/
@[simp]
theorem componentCycleType_transpose :
    G.transpose.componentCycleType = G.componentCycleType := by
  rw [componentCycleType, componentPerm_transpose, Equiv.Perm.cycleType_conj,
    Equiv.Perm.cycleType_inv, componentCycleType]

/-- Half-turn rotation transports component cycles by coordinate-reversal conjugation. -/
theorem mem_componentCycles_rotate (c : Equiv.Perm (Fin n)) :
    Fin.revPerm * c * Fin.revPerm⁻¹ ∈ G.rotate.componentCycles ↔
      c ∈ G.componentCycles := by
  simpa [GridDiagram.rotate] using
    G.mem_componentCycles_relabelColumns Fin.revPerm c

/-- Half-turn rotation preserves the component-size multiset. -/
@[simp]
theorem componentCycleType_rotate :
    G.rotate.componentCycleType = G.componentCycleType := by
  rw [GridDiagram.rotate, componentCycleType_relabelRows, componentCycleType_relabelColumns]

/-- Row relabeling preserves the number of represented link components. -/
@[simp]
theorem componentCount_relabelRows (ρ : Equiv.Perm (Fin n)) :
    (G.relabelRows ρ).componentCount = G.componentCount := by
  simp [componentCount]

/-- Column relabeling preserves the number of represented link components. -/
@[simp]
theorem componentCount_relabelColumns (κ : Equiv.Perm (Fin n)) :
    (G.relabelColumns κ).componentCount = G.componentCount := by
  simp [componentCount]

/-- Exchanging two columns preserves the number of represented link components. -/
@[simp]
theorem componentCount_swapColumns (a b : Fin n) :
    (G.swapColumns a b).componentCount = G.componentCount :=
  G.componentCount_relabelColumns (Equiv.swap a b)

/-- Diagonal reflection preserves the number of represented link components. -/
@[simp]
theorem componentCount_transpose :
    G.transpose.componentCount = G.componentCount := by
  simp [componentCount]

/-- Half-turn rotation preserves the number of represented link components. -/
@[simp]
theorem componentCount_rotate :
    G.rotate.componentCount = G.componentCount := by
  simp [componentCount]

/-- Exchanging the two marking types preserves the number of represented link components. -/
@[simp]
theorem componentCount_swapMarkings :
    G.swapMarkings.componentCount = G.componentCount := by
  simp [componentCount]

/-- Row relabeling preserves whether a grid diagram represents a knot. -/
@[simp]
theorem isKnot_relabelRows (ρ : Equiv.Perm (Fin n)) : (G.relabelRows ρ).IsKnot ↔ G.IsKnot := by
  simp [IsKnot]

/-- Column relabeling preserves whether a grid diagram represents a knot. -/
@[simp]
theorem isKnot_relabelColumns (κ : Equiv.Perm (Fin n)) :
    (G.relabelColumns κ).IsKnot ↔ G.IsKnot := by
  simp [IsKnot]

/-- Exchanging two columns preserves whether a grid diagram represents a knot. -/
@[simp]
theorem isKnot_swapColumns (a b : Fin n) : (G.swapColumns a b).IsKnot ↔ G.IsKnot :=
  G.isKnot_relabelColumns (Equiv.swap a b)

/-- Exchanging two columns of a knot grid gives a knot grid. -/
theorem IsKnot.swapColumns {G : GridDiagram n} (hG : G.IsKnot) (a b : Fin n) :
    (G.swapColumns a b).IsKnot :=
  (G.isKnot_swapColumns a b).mpr hG

/-- Diagonal reflection preserves whether a grid diagram represents a knot. -/
@[simp]
theorem isKnot_transpose : G.transpose.IsKnot ↔ G.IsKnot := by
  simp [IsKnot]

/-- Half-turn rotation preserves whether a grid diagram represents a knot. -/
@[simp]
theorem isKnot_rotate : G.rotate.IsKnot ↔ G.IsKnot := by
  simp [IsKnot]

/-- Exchanging the two marking types preserves whether a grid diagram represents a knot. -/
@[simp]
theorem isKnot_swapMarkings : G.swapMarkings.IsKnot ↔ G.IsKnot := by
  simp [IsKnot]

/-- The reflection preserves the number of link components of a grid diagram. -/
@[simp]
theorem componentCount_mirror : G.mirror.componentCount = G.componentCount := by
  rw [mirror_def, componentCount_relabelColumns]

/-- The reflection of a grid diagram presents a knot exactly when the diagram does. -/
@[simp]
theorem isKnot_mirror : G.mirror.IsKnot ↔ G.IsKnot := by
  rw [isKnot_def, isKnot_def, componentCount_mirror]

end GridDiagram

end TauCeti
