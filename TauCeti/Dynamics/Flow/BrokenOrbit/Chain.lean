/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Topology.Order.LevelSplit
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.Sequences.Basic

/-!
# Records of chains of orbits

Let `φ` be a flow of `ℝ` on a space `X`, `Y` a type of *ends*, and `R a b x` a relation, read as
"the orbit of `x` runs from `a` to `b`". Let `f : X → ℝ` and `A : Y → ℝ` be functions such that the
values of `f` along an orbit from `a` to `b ≠ a` lie strictly between `A b` and `A a`. The two
examples are

* the orbits of a flow between its rest points, where `Y = X`, `A = f` is a strict Lyapunov
  function, and `R a b x` says that `x` lies in the unstable set of `a` and in the stable set of `b`
  (`TauCeti.Dynamics.Flow.BrokenOrbit.Space`);
* the solutions of the Floer equation, where `X` is a space of maps on the cylinder, `φ` the
  translation flow, `Y` the space of loops, and `A` the action functional
  (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification`, and
  `TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification` for free loops).

A *chain of orbits* from `p` to `q` (`Flow.IsOrbitChain`) is a sequence of ends
`p = y 0, y 1, …, y k = q`, consecutive ones distinct, with an orbit from `y j` to `y (j + 1)` for
each `j`. Given *levels* `c i ∈ ℝ`, a chain is recorded by its points on the levels strictly between
`A q` and `A p`. This file proves the properties of the space of these records
(`Flow.brokenRecords`) that depend only on the properties of `R` collected in
`Flow.IsConnectingRelation`, the ends of orbits lying in a set `P`: composition, splitting at the
first intermediate end, compactness, and the description of the boundary.

The hypotheses on the levels vary with the result. Splitting, compactness and the boundary assume
that no level is the value of `A` at an end in `P`. Compactness also assumes that `P` is finite and
that every sequence of records of single orbits (`Flow.unbrokenRecords`) has a subsequence
converging to the record of a chain (`Flow.IsConnectingRelation.isSeqCompact_brokenRecords`); it
is then compact for countably many levels if `X` is Hausdorff and all orbits lie in a compact
first-countable subset of `X` (`Flow.IsConnectingRelation.isCompact_brokenRecords`). The
description of the boundary, and the uniqueness of the chain of a record, assume that the levels
*separate* the values at the ends in `P`: some level lies strictly between any two different ones.

## Main definitions

* `Flow.IsOrbitChain`: chains of orbits.
* `Flow.unbrokenRecords`, `Flow.brokenRecords`, `Flow.brokenRecordsBoundary`: the records of single
  orbits, those of chains, and the records of chains that are not records of single orbits.
* `Flow.brokenRecordsComp`: the composition maps, and `Flow.brokenRecordsConcat`: the
  concatenation at any end, defined on the whole product.
* `Flow.IsConnectingRelation`: the properties of the relation `R` used here.
* `Flow.quotientRecord`: the map from the space of unparametrized orbits to the space of records.

## Main results

* `Flow.brokenRecordsComp_assoc`, `Flow.isClosedEmbedding_brokenRecordsComp`: composition is
  associative, and a closed embedding if `X` is Hausdorff and the spaces of records are compact;
  `Flow.brokenRecordsConcat_assoc`, `Flow.isEmbedding_brokenRecordsConcat`: so is concatenation
  associative, and an embedding.
* `Flow.exists_tendsto_record_of_forall_tendsto`: points on the levels of orbits converge to points
  of a chain if they do on each orbit of the chain.
* `Flow.IsConnectingRelation.mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem`: for levels
  avoiding the values at the ends, the record of a chain is that of a single orbit, or splits at
  the first intermediate end.
* `Flow.IsConnectingRelation.exists_eq_cast_of_forall_exists_flow_eq`: two chains with the same
  first and last end, and with a common point on each orbit of the first, agree;
  `Flow.IsConnectingRelation.exists_eq_cast_of_forall_flow_eq`: so a record determines its chain,
  up to the choice of a point on each orbit, if the levels separate the ends.
* `Flow.IsConnectingRelation.isCompact_brokenRecords`: under the hypotheses above, the space of
  records is compact.
* `Flow.IsConnectingRelation.brokenRecordsBoundary_eq_iUnion`,
  `Flow.IsConnectingRelation.brokenRecordsBoundary_eq_iUnion_range_concat`: for levels avoiding and
  separating the values at the ends, the boundary is the union of the images of the composition
  maps, and of the concatenations.
* `Flow.isOpenEmbedding_quotientRecord`: the unparametrized orbits of an invariant set `S` of all
  points whose orbits run from `p` to `q`, represented on each level strictly between `A q` and
  `A p` by homeomorphisms onto level slices, form an open subspace of the space of records if the
  boundary is closed and there is such a level as soon as there is an orbit from `p` to `q`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 3 and 9 (spaces of broken trajectories in Morse theory and in Floer theory).
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces of every dimension and their
  product faces.
-/

public section

open Filter Function Set Topology TauCeti

namespace Flow

variable {X Y ι : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {f : X → ℝ} {A : Y → ℝ}
  {R : Y → Y → X → Prop} {P : Set Y} {c : ι → ℝ} {p q r : Y}

/-! ### Chains of orbits and their records -/

/-- **Chains of orbits.** The points `z j` form a chain through the ends `y 0, y 1, …, y k`:
consecutive ends are distinct, and `z j` is related to `y j` and `y (j + 1)` by `R`, which is read
as "the orbit of `z j` runs from `y j` to `y (j + 1)`". For `k = 0` the chain is the single end
`y 0`, on which nothing is assumed. -/
structure IsOrbitChain (R : Y → Y → X → Prop) {k : ℕ} (y : Fin (k + 1) → Y) (z : Fin k → X) :
    Prop where
  /-- Consecutive ends are distinct. -/
  ne : ∀ j : Fin k, y j.castSucc ≠ y j.succ
  /-- Each orbit runs between consecutive ends. -/
  rel : ∀ j : Fin k, R (y j.castSucc) (y j.succ) (z j)

/-- **The records of single orbits** from `p` to `q ≠ p`: the families `w` of points, indexed by the
levels of `c` strictly between `A q` and `A p`, for which there is one orbit from `p` to `q` such
that each `w i` is a point of this orbit with `f (w i) = c i`. -/
def unbrokenRecords (φ : _root_.Flow ℝ X) (f : X → ℝ) (A : Y → ℝ) (R : Y → Y → X → Prop)
    (c : ι → ℝ) (p q : Y) : Set (c ⁻¹' Ioo (A q) (A p) → X) :=
  {w | p ≠ q ∧ ∃ x, R p q x ∧ ∀ i, f (w i) = c i ∧ ∃ t, φ t x = w i}

/-- **The records of chains of orbits** from `p` to `q ≠ p`: the families `w` of points, indexed by
the levels of `c` strictly between `A q` and `A p`, for which there is one chain from `p` to `q`
such that each `w i` is a point of an orbit of this chain with `f (w i) = c i`. There are none if
`p = q`. -/
def brokenRecords (φ : _root_.Flow ℝ X) (f : X → ℝ) (A : Y → ℝ) (R : Y → Y → X → Prop)
    (c : ι → ℝ) (p q : Y) : Set (c ⁻¹' Ioo (A q) (A p) → X) :=
  {w | p ≠ q ∧ ∃ (k : ℕ) (y : Fin (k + 1) → Y) (z : Fin k → X),
    IsOrbitChain R y z ∧ y 0 = p ∧ y (Fin.last k) = q ∧
      ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i}

/-- **The boundary of the space of records**: the records of chains that are not records of single
orbits. -/
def brokenRecordsBoundary (φ : _root_.Flow ℝ X) (f : X → ℝ) (A : Y → ℝ) (R : Y → Y → X → Prop)
    (c : ι → ℝ) (p q : Y) : Set (brokenRecords φ f A R c p q) :=
  {w | w.val ∉ unbrokenRecords φ f A R c p q}

/-- Membership in the records of single orbits. -/
theorem mem_unbrokenRecords {w : c ⁻¹' Ioo (A q) (A p) → X} :
    w ∈ unbrokenRecords φ f A R c p q ↔
      p ≠ q ∧ ∃ x, R p q x ∧ ∀ i, f (w i) = c i ∧ ∃ t, φ t x = w i :=
  Iff.rfl

/-- Membership in the records of chains. -/
theorem mem_brokenRecords {w : c ⁻¹' Ioo (A q) (A p) → X} :
    w ∈ brokenRecords φ f A R c p q ↔
      p ≠ q ∧ ∃ (k : ℕ) (y : Fin (k + 1) → Y) (z : Fin k → X),
        IsOrbitChain R y z ∧ y 0 = p ∧ y (Fin.last k) = q ∧
          ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i :=
  Iff.rfl

/-- Membership in the boundary of the space of records. -/
@[simp]
theorem mem_brokenRecordsBoundary {w : brokenRecords φ f A R c p q} :
    w ∈ brokenRecordsBoundary φ f A R c p q ↔ w.val ∉ unbrokenRecords φ f A R c p q :=
  Iff.rfl

/-- There are no records of chains from an end to itself. -/
@[simp]
theorem brokenRecords_self (p : Y) : brokenRecords φ f A R c p p = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ hw.1 rfl

omit [TopologicalSpace X] in
/-- An orbit between different ends is a chain with one orbit. -/
theorem isOrbitChain_one {x : X} (hpq : p ≠ q) (hx : R p q x) : IsOrbitChain R ![p, q] ![x] where
  ne j := by fin_cases j; exact hpq
  rel j := by fin_cases j; exact hx

/-- Records of single orbits are records of chains. -/
theorem unbrokenRecords_subset_brokenRecords :
    unbrokenRecords φ f A R c p q ⊆ brokenRecords φ f A R c p q := by
  rintro w ⟨hpq, x, hx, hw⟩
  exact ⟨hpq, 1, _, _, isOrbitChain_one hpq hx, rfl, rfl, fun i ↦ ⟨(hw i).1, 0, (hw i).2⟩⟩

namespace IsOrbitChain

variable {k k₁ k₂ : ℕ} {y : Fin (k + 1) → Y} {z : Fin k → X}

omit [TopologicalSpace X] in
/-- **Chains of orbits can be put end to end.** -/
theorem append {y₁ : Fin (k₁ + 1) → Y} {z₁ : Fin k₁ → X} {y₂ : Fin (k₂ + 1) → Y}
    {z₂ : Fin k₂ → X} (h₁ : IsOrbitChain R y₁ z₁) (h₂ : IsOrbitChain R y₂ z₂)
    (h : y₁ (Fin.last k₁) = y₂ 0) :
    IsOrbitChain (k := k₁ + k₂) R (Fin.append (Fin.init y₁) y₂ :) (Fin.append z₁ z₂) where
  ne := Fin.forall_append_init_castSucc_succ (z₁ := z₁) (z₂ := z₂) (P := fun a b _ ↦ a ≠ b) h
    h₁.ne h₂.ne
  rel := Fin.forall_append_init_castSucc_succ (P := R) h h₁.rel h₂.rel

omit [TopologicalSpace X] in
/-- The ends of a chain with at least one orbit belong to `P`, if the ends of every orbit do. -/
theorem mem (h : IsOrbitChain R y z) (hP : ∀ {a b x}, R a b x → a ∈ P ∧ b ∈ P) (hk : k ≠ 0)
    (j : Fin (k + 1)) : y j ∈ P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction j using Fin.cases with
  | zero => exact (hP (h.rel 0)).1
  | succ j => exact (hP (h.rel j)).2

omit [TopologicalSpace X] in
/-- A chain without its first orbit is a chain. -/
theorem tail {y : Fin (k + 1 + 1) → Y} {z : Fin (k + 1) → X} (h : IsOrbitChain R y z) :
    IsOrbitChain R (Fin.tail y) (Fin.tail z) where
  ne j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.ne j.succ
  rel j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.rel j.succ

end IsOrbitChain

section Ends

variable (hP : ∀ {a b x}, R a b x → a ∈ P ∧ b ∈ P) {w : c ⁻¹' Ioo (A q) (A p) → X}
  (hw : w ∈ brokenRecords φ f A R c p q)

include hP hw

/-- If there is a record of a chain from `p` to `q`, and the ends of every orbit belong to `P`, then
`p` belongs to `P`. -/
theorem left_mem_of_mem_brokenRecords : p ∈ P := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact h.mem hP (by rintro rfl; exact hpq rfl) _

/-- If there is a record of a chain from `p` to `q`, and the ends of every orbit belong to `P`, then
`q` belongs to `P`. -/
theorem right_mem_of_mem_brokenRecords : q ∈ P := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact h.mem hP (by rintro rfl; exact hpq rfl) _

end Ends

/-! ### Composition maps -/

section Comp

/-- **Putting two records together.** If `A r` lies strictly between `A q` and `A p` and is not a
level, records of chains from `p` to `r` and from `r` to `q` give the record of a chain from `p` to
`q`. -/
theorem concatLevelRecords_mem_brokenRecords (hr : ∀ i, c i ≠ A r) (h : A r ∈ Ioo (A q) (A p))
    {w₁ : c ⁻¹' Ioo (A r) (A p) → X} {w₂ : c ⁻¹' Ioo (A q) (A r) → X}
    (h₁ : w₁ ∈ brokenRecords φ f A R c p r) (h₂ : w₂ ∈ brokenRecords φ f A R c r q) :
    concatLevelRecords c hr w₁ w₂ ∈ brokenRecords φ f A R c p q := by
  obtain ⟨-, k₁, y₁, z₁, hb₁, rfl, hl₁, hw₁⟩ := h₁
  obtain ⟨-, k₂, y₂, z₂, hb₂, h0₂, rfl, hw₂⟩ := h₂
  have h₁₂ := hl₁.trans h0₂.symm
  refine ⟨fun e ↦ (h.1.trans h.2).ne' (congrArg A e), k₁ + k₂, _, _, hb₁.append hb₂ h₁₂,
    Fin.append_init_zero h₁₂, Fin.append_init_last, fun i ↦ ?_⟩
  refine concatLevelRecords_induction hr w₁ w₂
    (P := fun i x ↦ f x = c i ∧ ∃ j t, φ t (Fin.append z₁ z₂ j) = x) (fun i ↦ ?_) (fun i ↦ ?_) i
  · obtain ⟨ha, j, t, ht⟩ := hw₁ i
    exact ⟨ha, Fin.castAdd k₂ j, t, by rwa [Fin.append_left]⟩
  · obtain ⟨ha, j, t, ht⟩ := hw₂ i
    exact ⟨ha, Fin.natAdd k₁ j, t, by rwa [Fin.append_right]⟩

/-- **The composition maps of the spaces of records.** If `A r` lies strictly between `A q` and
`A p` and is not a level, a chain from `p` to `r` followed by one from `r` to `q` is a chain from
`p` to `q`. -/
noncomputable def brokenRecordsComp (φ : _root_.Flow ℝ X) (f : X → ℝ) (R : Y → Y → X → Prop)
    (hr : ∀ i, c i ≠ A r) (h : A r ∈ Ioo (A q) (A p)) :
    C(brokenRecords φ f A R c p r × brokenRecords φ f A R c r q, brokenRecords φ f A R c p q) where
  toFun w := ⟨concatLevelRecords c hr w.1.val w.2.val,
    concatLevelRecords_mem_brokenRecords hr h w.1.property w.2.property⟩
  continuous_toFun := ((continuous_concatLevelRecords hr).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

variable (hr : ∀ i, c i ≠ A r) (h : A r ∈ Ioo (A q) (A p))

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_brokenRecordsComp_apply
    (w : brokenRecords φ f A R c p r × brokenRecords φ f A R c r q) :
    (brokenRecordsComp φ f R hr h w).val = concatLevelRecords c hr w.1.val w.2.val :=
  (rfl)

/-- The composition maps are embeddings. -/
theorem isEmbedding_brokenRecordsComp : IsEmbedding (brokenRecordsComp (c := c) φ f R hr h) :=
  .of_comp (map_continuous _) continuous_subtypeVal
    ((isEmbedding_concatLevelRecords h.1.le h.2.le hr).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal))

/-- **The composition maps are closed embeddings** if `X` is Hausdorff and the spaces of records
are compact. -/
theorem isClosedEmbedding_brokenRecordsComp [T2Space X] [CompactSpace (brokenRecords φ f A R c p r)]
    [CompactSpace (brokenRecords φ f A R c r q)] :
    IsClosedEmbedding (brokenRecordsComp (c := c) φ f R hr h) :=
  (map_continuous _).isClosedEmbedding (isEmbedding_brokenRecordsComp hr h).injective

/-- **The composition maps are associative.** -/
theorem brokenRecordsComp_assoc {r' : Y} (hr' : ∀ i, c i ≠ A r') (h' : A r' ∈ Ioo (A q) (A r))
    (u : brokenRecords φ f A R c p r) (v : brokenRecords φ f A R c r r')
    (w : brokenRecords φ f A R c r' q) :
    brokenRecordsComp φ f R hr' ⟨h'.1, h'.2.trans h.2⟩
        (brokenRecordsComp φ f R hr ⟨h'.2, h.2⟩ (u, v), w) =
      brokenRecordsComp φ f R hr h (u, brokenRecordsComp φ f R hr' h' (v, w)) :=
  Subtype.ext (concatLevelRecords_assoc hr hr' h'.2.le _ _ _)

end Comp

/-! ### Limits of records -/

/-- **Points on levels converge to points of a chain.** Let `c i` be levels strictly between the
values of `A` at the first and the last of the ends `y j`, and different from the values at all of
them, so that each lies strictly between the values at the ends of one step `j`. Suppose that for
every such level `c i` and step `j`, points on the level `c i` of the orbits of the
`φ (τ j a) (v a)` converge to a point of the orbit of `z j` on that level. If `w a i` is a point of
the orbit of `v a` on the level `c i`, then the `w a` converge to a family `w₀` of points of the
orbits of the `z j` on the levels. -/
theorem exists_tendsto_record_of_forall_tendsto {k : ℕ} {y : Fin (k + 1) → Y} {z : Fin k → X}
    (hc : ∀ i, c i ∈ Ioo (A (y (Fin.last k))) (A (y 0))) (hy : ∀ j i, c i ≠ A (y j))
    {α : Type*} {l : Filter α} {v : α → X} {τ : Fin k → α → ℝ}
    (hlim : ∀ j i, c i ∈ Ioo (A (y j.succ)) (A (y j.castSucc)) →
      ∀ u : α → X, (∀ a, f (u a) = c i ∧ ∃ t, φ t (φ (τ j a) (v a)) = u a) →
        ∃ t, f (φ t (z j)) = c i ∧ Tendsto u l (𝓝 (φ t (z j))))
    {w : α → ι → X} (hw : ∀ a i, f (w a i) = c i ∧ ∃ t, φ t (v a) = w a i) :
    ∃ w₀ : ι → X, (∀ i, f (w₀ i) = c i ∧ ∃ j t, φ t (z j) = w₀ i) ∧ Tendsto w l (𝓝 w₀) := by
  -- The points on the level `c i` converge to a point of the orbit of the step crossing it.
  have key (i : ι) : ∃ j t, f (φ t (z j)) = c i ∧
      Tendsto (fun a ↦ w a i) l (𝓝 (φ t (z j))) := by
    obtain ⟨j, hj⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ A (y j)) (c := c i)
      (fun j ↦ (hy j i).symm) (hc i).2 (hc i).1
    refine ⟨j, hlim j i hj _ fun a ↦ ⟨(hw a i).1, ?_⟩⟩
    obtain ⟨t, ht⟩ := (hw a i).2
    exact ⟨t - τ j a, by rw [← φ.map_add, sub_add_cancel, ht]⟩
  choose j t ht hlim using key
  exact ⟨fun i ↦ φ (t i) (z (j i)), fun i ↦ ⟨ht i, j i, t i, rfl⟩, tendsto_pi_nhds.2 hlim⟩

/-- **Records converge to the record of a chain.** Let the levels avoid the values of `A` at the
ends of a chain from `p` to `q ≠ p`. Suppose that for every level `c i` strictly between the values
at the ends of the `j`-th orbit of the chain, points on this level of the orbits of the
`φ (τ j a) (v a)` converge to a point of the `j`-th orbit on this level. Then the records of the
orbits of the `v a` converge to a record of the chain. -/
theorem IsOrbitChain.exists_tendsto_mem_brokenRecords {k : ℕ} {y : Fin (k + 1) → Y}
    {z : Fin k → X} (h : IsOrbitChain R y z) (hpq : p ≠ q) (hy0 : y 0 = p)
    (hyl : y (Fin.last k) = q) (hy : ∀ j i, c i ≠ A (y j)) {α : Type*} {l : Filter α} {v : α → X}
    {τ : Fin k → α → ℝ}
    (hlim : ∀ j (i : c ⁻¹' Ioo (A q) (A p)), c i ∈ Ioo (A (y j.succ)) (A (y j.castSucc)) →
      ∀ u : α → X, (∀ a, f (u a) = c i ∧ ∃ t, φ t (φ (τ j a) (v a)) = u a) →
        ∃ t, f (φ t (z j)) = c i ∧ Tendsto u l (𝓝 (φ t (z j))))
    {w : α → c ⁻¹' Ioo (A q) (A p) → X}
    (hw : ∀ a i, f (w a i) = c i ∧ ∃ t, φ t (v a) = w a i) :
    ∃ w₀ ∈ brokenRecords φ f A R c p q, Tendsto w l (𝓝 w₀) := by
  subst hy0 hyl
  obtain ⟨w₀, hw₀, hlim⟩ := exists_tendsto_record_of_forall_tendsto (A := A) (y := y) (z := z)
    (c := fun i : c ⁻¹' Ioo (A (y (Fin.last k))) (A (y 0)) ↦ c i) (fun i ↦ i.property)
    (fun j i ↦ hy j i) hlim hw
  exact ⟨w₀, ⟨hpq, k, y, z, h, rfl, rfl, hw₀⟩, hlim⟩

/-! ### Values along chains -/

omit [TopologicalSpace X] in
/-- The values of `A` decrease strictly along a chain, if the values of `f` along an orbit between
different ends lie strictly between the values of `A` at the ends. -/
theorem strictAnti_of_isOrbitChain {k : ℕ} {y : Fin (k + 1) → Y} {z : Fin k → X}
    (h : IsOrbitChain R y z) (hA : ∀ {a b x}, a ≠ b → R a b x → f x ∈ Ioo (A b) (A a)) :
    StrictAnti fun j ↦ A (y j) :=
  Fin.strictAnti_iff_succ_lt.2 fun j ↦
    have hj := hA (h.ne j) (h.rel j)
    hj.1.trans hj.2

/-- If there is a record of a chain from `p` to `q`, and the values of `f` along an orbit between
different ends lie strictly between the values of `A` at the ends, then `A q < A p`. -/
theorem lt_of_mem_brokenRecords {w : c ⁻¹' Ioo (A q) (A p) → X}
    (hw : w ∈ brokenRecords φ f A R c p q)
    (hA : ∀ {a b x}, a ≠ b → R a b x → f x ∈ Ioo (A b) (A a)) : A q < A p := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact strictAnti_of_isOrbitChain h hA (Fin.pos_iff_ne_zero.2 fun hk ↦ hpq (congrArg y hk).symm)

/-- There are no records of chains from `p` to `q` if `A p ≤ A q`, when the values of `f` along an
orbit between different ends lie strictly between the values of `A` at the ends. -/
theorem brokenRecords_eq_empty_of_le
    (hA : ∀ {a b x}, a ≠ b → R a b x → f x ∈ Ioo (A b) (A a)) (h : A p ≤ A q) :
    brokenRecords φ f A R c p q = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ (lt_of_mem_brokenRecords hw hA).not_ge h

/-! ### Concatenation at any end -/

section Concat

/-- If there are records of chains from `p` to `r` and from `r` to `q`, and the values of `f` along
an orbit between different ends lie strictly between the values of `A` at the ends, then `A r` lies
strictly between `A q` and `A p`. -/
theorem mem_Ioo_of_mem_brokenRecords {w₁ : c ⁻¹' Ioo (A r) (A p) → X}
    {w₂ : c ⁻¹' Ioo (A q) (A r) → X} (h₁ : w₁ ∈ brokenRecords φ f A R c p r)
    (h₂ : w₂ ∈ brokenRecords φ f A R c r q)
    (hA : ∀ {a b x}, a ≠ b → R a b x → f x ∈ Ioo (A b) (A a)) : A r ∈ Ioo (A q) (A p) :=
  ⟨lt_of_mem_brokenRecords h₂ hA, lt_of_mem_brokenRecords h₁ hA⟩

/-- **The concatenation of records of chains at `r`**, if no level is equal to `A r` and the values
of `f` along an orbit between different ends lie strictly between the values of `A` at the ends: a
chain from `p` to `r` followed by one from `r` to `q` is a chain from `p` to `q`. If `A r` does not
lie strictly between `A q` and `A p`, there are no such pairs, and otherwise this is
`Flow.brokenRecordsComp`. -/
noncomputable def brokenRecordsConcat (φ : _root_.Flow ℝ X) (f : X → ℝ) (R : Y → Y → X → Prop)
    (hA : ∀ {a b x}, a ≠ b → R a b x → f x ∈ Ioo (A b) (A a)) (hr : ∀ i, c i ≠ A r) :
    C(brokenRecords φ f A R c p r × brokenRecords φ f A R c r q, brokenRecords φ f A R c p q) where
  toFun w := ⟨concatLevelRecords c hr w.1.val w.2.val,
    concatLevelRecords_mem_brokenRecords hr
      (mem_Ioo_of_mem_brokenRecords w.1.property w.2.property hA) w.1.property w.2.property⟩
  continuous_toFun := ((continuous_concatLevelRecords hr).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

variable (hA : ∀ {a b x}, a ≠ b → R a b x → f x ∈ Ioo (A b) (A a)) (hr : ∀ i, c i ≠ A r)

/-- The record of a concatenation is the concatenation of the records. -/
@[simp]
theorem coe_brokenRecordsConcat_apply
    (w : brokenRecords φ f A R c p r × brokenRecords φ f A R c r q) :
    (brokenRecordsConcat φ f R hA hr w).val = concatLevelRecords c hr w.1.val w.2.val :=
  (rfl)

/-- If `A r` lies strictly between `A q` and `A p`, the concatenation at `r` is the composition map
at `r`. -/
theorem brokenRecordsConcat_eq_comp (h : A r ∈ Ioo (A q) (A p)) :
    brokenRecordsConcat (c := c) φ f R hA hr = brokenRecordsComp φ f R hr h :=
  ContinuousMap.ext fun w ↦ Subtype.ext (coe_brokenRecordsComp_apply hr h w).symm

/-- Concatenation is an embedding. -/
theorem isEmbedding_brokenRecordsConcat :
    IsEmbedding (brokenRecordsConcat (c := c) (p := p) (q := q) φ f R hA hr) := by
  rcases isEmpty_or_nonempty (brokenRecords φ f A R c p r × brokenRecords φ f A R c r q) with
    _ | ⟨⟨w⟩⟩
  · exact .of_subsingleton _
  · rw [brokenRecordsConcat_eq_comp _ hr
      (mem_Ioo_of_mem_brokenRecords w.1.property w.2.property hA)]
    exact isEmbedding_brokenRecordsComp _ _

/-- **Concatenation is associative.** -/
theorem brokenRecordsConcat_assoc {r' : Y} (hr' : ∀ i, c i ≠ A r')
    (u : brokenRecords φ f A R c p r) (v : brokenRecords φ f A R c r r')
    (w : brokenRecords φ f A R c r' q) :
    brokenRecordsConcat φ f R hA hr' (brokenRecordsConcat φ f R hA hr (u, v), w) =
      brokenRecordsConcat φ f R hA hr (u, brokenRecordsConcat φ f R hA hr' (v, w)) :=
  Subtype.ext (concatLevelRecords_assoc hr hr' (lt_of_mem_brokenRecords v.property hA).le _ _ _)

end Concat

/-! ### Connecting relations -/

/-- **Connecting relations.** The properties of the relation `R a b x`, "the orbit of `x` runs from
`a` to `b`", used to study the records of chains: it is invariant under the flow, the values of `f`
along an orbit between different ends lie strictly between the values of `A` at the ends, the ends
belong to `P`, and they are determined by the orbit. -/
structure IsConnectingRelation (φ : _root_.Flow ℝ X) (f : X → ℝ) (A : Y → ℝ) (P : Set Y)
    (R : Y → Y → X → Prop) : Prop where
  /-- The relation is invariant under the flow. -/
  flow {a b : Y} {x : X} (h : R a b x) (t : ℝ) : R a b (φ t x)
  /-- The values along an orbit lie strictly between those at its ends. -/
  apply_mem_Ioo {a b : Y} {x : X} (hab : a ≠ b) (h : R a b x) : f x ∈ Ioo (A b) (A a)
  /-- Orbits start at an end in `P`. -/
  left_mem {a b : Y} {x : X} (h : R a b x) : a ∈ P
  /-- Orbits arrive at an end in `P`. -/
  right_mem {a b : Y} {x : X} (h : R a b x) : b ∈ P
  /-- The end at which an orbit starts is determined by the orbit. -/
  left_unique {a b a' b' : Y} {x : X} (h : R a b x) (h' : R a' b' x) : a = a'
  /-- The end at which an orbit arrives is determined by the orbit. -/
  right_unique {a b a' b' : Y} {x : X} (h : R a b x) (h' : R a' b' x) : b = b'

namespace IsConnectingRelation

variable (hR : IsConnectingRelation φ f A P R)

include hR

section Chain

variable {k : ℕ} {y : Fin (k + 1) → Y} {z : Fin k → X}

/-- The ends of an orbit belong to `P`. -/
theorem mem {a b : Y} {x : X} (h : R a b x) : a ∈ P ∧ b ∈ P :=
  ⟨hR.left_mem h, hR.right_mem h⟩

/-- The values of `f` along the `j`-th orbit of a chain lie strictly between those of `A` at the
`j`-th and the next end. -/
theorem apply_flow_mem_Ioo (h : IsOrbitChain R y z) (j : Fin k) (t : ℝ) :
    f (φ t (z j)) ∈ Ioo (A (y j.succ)) (A (y j.castSucc)) :=
  hR.apply_mem_Ioo (h.ne j) (hR.flow (h.rel j) t)

/-- A point of a chain with value between the values at the ends `y (j + 1)` and `y j` lies on the
`j`-th orbit. -/
theorem eq_of_apply_flow_mem_Ioo (h : IsOrbitChain R y z) {i j : Fin k} {t : ℝ}
    (hij : f (φ t (z i)) ∈ Ioo (A (y j.succ)) (A (y j.castSucc))) : i = j :=
  (strictAnti_of_isOrbitChain h hR.apply_mem_Ioo).antitone.eq_of_mem_Ioo_of_mem_Icc_fin
    (hR.apply_flow_mem_Ioo h i t) (Ioo_subset_Icc_self hij)

end Chain

/-! ### A record determines its chain -/

/-- **Chains with a common point on each orbit agree.** If two chains have the same first and last
end, and each orbit of the first has a point on an orbit of the second, they have the same length
and the same ends, and their orbits agree. -/
theorem exists_eq_cast_of_forall_exists_flow_eq {k k' : ℕ} {y : Fin (k + 1) → Y}
    {z : Fin k → X} {y' : Fin (k' + 1) → Y} {z' : Fin k' → X} (h : IsOrbitChain R y z)
    (h' : IsOrbitChain R y' z') (h0 : y 0 = y' 0) (hl : y (Fin.last k) = y' (Fin.last k'))
    (H : ∀ j, ∃ j' t t', φ t' (z' j') = φ t (z j)) :
    ∃ e : k = k', (∀ j, y j = y' (Fin.cast (congrArg (· + 1) e) j)) ∧
      ∀ j, ∃ t, φ t (z j) = z' (Fin.cast e j) := by
  have hA := strictAnti_of_isOrbitChain h hR.apply_mem_Ioo
  have hA' := strictAnti_of_isOrbitChain h' hR.apply_mem_Ioo
  induction k generalizing k' with
  | zero =>
    obtain _ | k' := k'
    · exact ⟨rfl, fun j ↦ by rwa [Fin.fin_one_eq_zero j], fun j ↦ j.elim0⟩
    · exact absurd (congrArg A (h0.symm.trans hl)) (hA' (Fin.last_pos)).ne'
  | succ k ih =>
    obtain _ | k' := k'
    · exact absurd (congrArg A (h0.trans hl.symm)) (hA (Fin.last_pos)).ne'
    -- The first orbits of both chains have a common point, so they run between the same ends.
    obtain ⟨j', t, t', ht⟩ := H 0
    have h₁ := hR.flow (h.rel 0) t
    have h₂ := hR.flow (h'.rel j') t'
    rw [ht] at h₂
    obtain rfl : j' = 0 := Fin.castSucc_injective _
      (hA'.injective (congrArg A ((hR.left_unique h₁ h₂).symm.trans h0)))
    have h1 : y (Fin.succ 0) = y' (Fin.succ 0) := hR.right_unique h₁ h₂
    -- A later orbit of the first chain meets a later orbit of the second, since it does not start
    -- at the first end.
    have H' (j : Fin k) : ∃ j' t t', φ t' (z' (Fin.succ j')) = φ t (z j.succ) := by
      obtain ⟨j', s, s', hs⟩ := H j.succ
      induction j' using Fin.cases with
      | zero =>
        have h₃ := hR.flow (h'.rel 0) s'
        rw [hs] at h₃
        refine absurd (hA.injective (congrArg A
          ((hR.left_unique (hR.flow (h.rel j.succ) s) h₃).trans h0.symm))) ?_
        exact (Fin.castSucc_pos (Fin.succ_pos j)).ne'
      | succ j' => exact ⟨j', s, s', hs⟩
    obtain ⟨rfl, hy, hz⟩ := ih h.tail h'.tail h1 hl H'
      (strictAnti_of_isOrbitChain h.tail hR.apply_mem_Ioo)
      (strictAnti_of_isOrbitChain h'.tail hR.apply_mem_Ioo)
    refine ⟨rfl, Fin.cases h0 hy, Fin.cases ⟨-t' + t, ?_⟩ hz⟩
    rw [φ.map_add, ← ht, ← φ.map_add, neg_add_cancel, φ.map_zero_apply, Fin.cast_refl, id]

section Unique

variable (hsep : ∀ a ∈ P, ∀ b ∈ P, A a < A b → ∃ i, c i ∈ Ioo (A a) (A b))

include hsep

/-- **A record determines its chain.** Let the levels separate the values of `A` at the ends in `P`.
If two chains with the same first and last end have a common record, they have the same length and
the same ends, and their orbits agree. -/
theorem exists_eq_cast_of_forall_flow_eq {k k' : ℕ} {y : Fin (k + 1) → Y} {z : Fin k → X}
    {y' : Fin (k' + 1) → Y} {z' : Fin k' → X} (h : IsOrbitChain R y z) (h' : IsOrbitChain R y' z')
    (hy0 : y 0 = p) (hyl : y (Fin.last k) = q) (hy0' : y' 0 = p) (hyl' : y' (Fin.last k') = q)
    {w : c ⁻¹' Ioo (A q) (A p) → X} (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
    (hw' : ∀ i, ∃ j t, φ t (z' j) = w i) :
    ∃ e : k = k', (∀ j, y j = y' (Fin.cast (congrArg (· + 1) e) j)) ∧
      ∀ j, ∃ t, φ t (z j) = z' (Fin.cast e j) := by
  subst hy0 hyl
  have hA := strictAnti_of_isOrbitChain h hR.apply_mem_Ioo
  refine hR.exists_eq_cast_of_forall_exists_flow_eq h h' hy0'.symm hyl'.symm fun j ↦ ?_
  -- On a level between the ends of the `j`-th orbit of the first chain, the record is a point of
  -- this orbit and of an orbit of the second chain.
  obtain ⟨i, hi⟩ := hsep _ (hR.right_mem (h.rel j)) _ (hR.left_mem (h.rel j))
    (hA j.castSucc_lt_succ)
  have hi' : c i ∈ Ioo (A (y (Fin.last k))) (A (y 0)) :=
    ⟨(hA.antitone (Fin.le_last _)).trans_lt hi.1, hi.2.trans_le (hA.antitone (Fin.zero_le _))⟩
  obtain ⟨hwi, j₀, t, ht⟩ := hw ⟨i, hi'⟩
  obtain ⟨j', t', ht'⟩ := hw' ⟨i, hi'⟩
  obtain rfl := hR.eq_of_apply_flow_mem_Ioo h (j := j) (by rwa [ht, hwi])
  exact ⟨j', t, t', ht'.trans ht.symm⟩

end Unique

/-! ### Splitting at the first intermediate end -/

/-- **Composites are not records of single orbits**, if some level lies between `A r` and `A p`. -/
theorem brokenRecordsComp_mem_brokenRecordsBoundary (hr : ∀ i, c i ≠ A r)
    (h : A r ∈ Ioo (A q) (A p)) (hne : (c ⁻¹' Ioo (A r) (A p)).Nonempty)
    (w : brokenRecords φ f A R c p r × brokenRecords φ f A R c r q) :
    brokenRecordsComp φ f R hr h w ∈ brokenRecordsBoundary φ f A R c p q := by
  rintro ⟨-, x, hx, hw⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨-, k, y, z, hb, -, rfl, hp⟩ := w.1.property
  obtain ⟨-, t, ht⟩ := hw ⟨i, h.1.trans hi.1, hi.2⟩
  obtain ⟨-, j, t', ht'⟩ := hp ⟨i, hi⟩
  rw [coe_brokenRecordsComp_apply, concatLevelRecords_of_lt _ _ _ hi.1] at ht
  -- On the level `c i` the composite is a point of an orbit of its first factor, which arrives at
  -- an end of value at least `A r`.
  have h₁ := hR.flow hx t
  rw [ht, ← ht'] at h₁
  have hle := (strictAnti_of_isOrbitChain hb hR.apply_mem_Ioo).antitone (Fin.le_last j.succ)
  exact (h.1.trans_le hle).ne (congrArg A (hR.right_unique h₁ (hR.flow (hb.rel j) t')))

/-- **Concatenations are not records of single orbits**, if some level lies between `A r` and
`A p`. -/
theorem brokenRecordsConcat_mem_brokenRecordsBoundary (hr : ∀ i, c i ≠ A r)
    (hne : (c ⁻¹' Ioo (A r) (A p)).Nonempty)
    (w : brokenRecords φ f A R c p r × brokenRecords φ f A R c r q) :
    brokenRecordsConcat φ f R hR.apply_mem_Ioo hr w ∈ brokenRecordsBoundary φ f A R c p q := by
  rw [brokenRecordsConcat_eq_comp _ hr
    (mem_Ioo_of_mem_brokenRecords w.1.property w.2.property hR.apply_mem_Ioo)]
  exact hR.brokenRecordsComp_mem_brokenRecordsBoundary hr _ hne w

section Levels

variable (hc : ∀ a ∈ P, ∀ i, c i ≠ A a)

/-- **Splitting a chain at its first intermediate end.** Let no level be the value at an end in `P`.
The record of a chain from `p` to `q` is that of a single orbit, or it consists of the record of an
orbit from `p` to an end `r` and that of a chain from `r` to `q`. -/
theorem mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem
    {w : c ⁻¹' Ioo (A q) (A p) → X} (hw : w ∈ brokenRecords φ f A R c p q) :
    w ∈ unbrokenRecords φ f A R c p q ∨ ∃ (r : Y) (hr : r ∈ P) (h : A r ∈ Ioo (A q) (A p)),
      (levelSplitHomeomorph h.1.le h.2.le (hc r hr) w).1 ∈ unbrokenRecords φ f A R c p r ∧
        (levelSplitHomeomorph h.1.le h.2.le (hc r hr) w).2 ∈ brokenRecords φ f A R c r q := by
  obtain ⟨hpq, k, y, z, hb, rfl, rfl, hw⟩ := hw
  obtain _ | _ | k := k
  · exact absurd rfl hpq
  · refine .inl ⟨hpq, z 0, hb.rel 0, fun i ↦ ⟨(hw i).1, ?_⟩⟩
    obtain ⟨-, j, t, ht⟩ := hw i
    exact ⟨t, by rwa [Fin.fin_one_eq_zero j] at ht⟩
  · have hanti := strictAnti_of_isOrbitChain hb hR.apply_mem_Ioo
    have h : A (y 1) ∈ Ioo (A (y (Fin.last (k + 2)))) (A (y 0)) :=
      ⟨hanti (by simp [Fin.lt_def]), hanti Fin.zero_lt_one⟩
    -- The orbit through a level is the first one exactly above the value at `y 1`.
    have hcomp (i) {j : Fin (k + 2)} {t : ℝ} (ht : φ t (z j) = w i) :
        c i ∈ Ioo (A (y j.succ)) (A (y j.castSucc)) := by
      rw [← (hw i).1, ← ht]
      exact hR.apply_flow_mem_Ioo hb j t
    refine .inr ⟨y 1, hb.mem hR.mem (by simp) _, h,
      ⟨hb.ne 0, z 0, hb.rel 0, fun i ↦ ?_⟩,
      ⟨fun e ↦ h.1.ne' (congrArg A e), k + 1, _, _, hb.tail, rfl, rfl, fun i ↦ ?_⟩⟩
    · obtain ⟨ha, j, t, ht⟩ := hw ⟨i, h.1.trans i.property.1, i.property.2⟩
      rw [levelSplitHomeomorph_apply_fst]
      refine ⟨ha, t, ?_⟩
      induction j using Fin.cases with
      | zero => exact ht
      | succ j =>
        exact absurd (((hcomp _ ht).2.trans_le (hanti.antitone (by simp [Fin.le_def]))).trans
          i.property.1) (lt_irrefl _)
    · obtain ⟨ha, j, t, ht⟩ := hw ⟨i, i.property.1, i.property.2.trans h.2⟩
      rw [levelSplitHomeomorph_apply_snd]
      induction j using Fin.cases with
      | zero => exact absurd ((hcomp _ ht).1.trans i.property.2) (lt_irrefl _)
      | succ j => exact ⟨ha, j, t, ht⟩

/-! ### Compactness -/

section Compact

variable (hP : P.Finite)
  (hconv : ∀ (p q : Y) (w : ℕ → c ⁻¹' Ioo (A q) (A p) → X),
    (∀ n, w n ∈ unbrokenRecords φ f A R c p q) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w₀ ∈ brokenRecords φ f A R c p q,
        Tendsto (w ∘ ψ) atTop (𝓝 w₀))

include hc hP hconv

/-- **The space of records is sequentially compact**, if there are finitely many ends, no level is
the value at one of them, and every sequence of records of single orbits has a subsequence
converging to the record of a chain. -/
theorem isSeqCompact_brokenRecords : IsSeqCompact (brokenRecords φ f A R c p q) := by
  -- Induct on the value at `p` over the finitely many ends.
  suffices key : ∀ x ∈ P, IsSeqCompact (brokenRecords φ f A R c x q) by
    intro w hw
    exact key p (left_mem_of_mem_brokenRecords hR.mem (hw 0)) hw
  intro x hx
  have hwf := hP.wellFoundedOn (r := InvImage (· < ·) A)
  refine hwf.induction (P := fun x ↦ IsSeqCompact (brokenRecords φ f A R c x q)) hx
    fun x _ ih w hw ↦ ?_
  by_cases hU : ∃ᶠ n in atTop, w n ∈ unbrokenRecords φ f A R c x q
  · obtain ⟨ψ, hψ, hwψ⟩ := extraction_of_frequently_atTop hU
    obtain ⟨θ, hθ, w₀, hw₀, hlim⟩ := hconv _ _ _ hwψ
    exact ⟨w₀, hw₀, ψ ∘ θ, hψ.comp hθ, hlim⟩
  -- Infinitely many terms split first at the same end `r`.
  have : Finite P := hP
  obtain ⟨⟨r, hr⟩, hfr⟩ : ∃ r : P, ∃ᶠ n in atTop, ∃ h : A r ∈ Ioo (A q) (A x),
      (levelSplitHomeomorph h.1.le h.2.le (hc r r.property) (w n)).1 ∈
        unbrokenRecords φ f A R c x r ∧
      (levelSplitHomeomorph h.1.le h.2.le (hc r r.property) (w n)).2 ∈
        brokenRecords φ f A R c r q :=
    frequently_exists.1 ((not_frequently.1 hU).mono fun n hn ↦
      let ⟨r, hr, h⟩ :=
        (hR.mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem hc (hw n)).resolve_left hn
      ⟨⟨r, hr⟩, h⟩).frequently
  obtain ⟨ψ, hψ, hwψ⟩ := extraction_of_frequently_atTop hfr
  have h := (hwψ 0).choose
  have hw₁ n := (hwψ n).choose_spec.1
  have hw₂ n := (hwψ n).choose_spec.2
  obtain ⟨θ, hθ, a, ha, hlima⟩ := hconv _ _ _ hw₁
  obtain ⟨b, hb, η, hη, hlimb⟩ := ih r hr h.2 fun n ↦ hw₂ (θ n)
  refine ⟨_, concatLevelRecords_mem_brokenRecords (hc r hr) h ha hb, ψ ∘ θ ∘ η,
    hψ.comp (hθ.comp hη), ?_⟩
  exact (((continuous_concatLevelRecords (hc r hr)).tendsto (a, b)).comp
    ((hlima.comp hη.tendsto_atTop).prodMk_nhds hlimb)).congr fun n ↦
      concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc r hr) _

/-- **The space of records is compact**, for a Hausdorff space `X` and countably many levels, none
of them the value at an end in the finite set `P`, if all orbits lie in a compact first-countable
subset `K` and every sequence of records of single orbits has a subsequence converging to the
record of a chain. -/
theorem isCompact_brokenRecords [T2Space X] [Countable ι] {K : Set X} [FirstCountableTopology K]
    (hK : IsCompact K) (hRK : ∀ a b x, R a b x → x ∈ K) :
    IsCompact (brokenRecords φ f A R c p q) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- The records are families of points of `K`.
  let g : (c ⁻¹' Ioo (A q) (A p) → K) → c ⁻¹' Ioo (A q) (A p) → X := fun w i ↦ w i
  have hg : Continuous g := by fun_prop
  have hsub : brokenRecords φ f A R c p q ⊆ range g := by
    rintro w ⟨-, k, y, z, hb, -, -, hw⟩
    refine ⟨fun i ↦ ⟨w i, ?_⟩, rfl⟩
    obtain ⟨-, j, t, ht⟩ := hw i
    exact hRK _ _ _ (ht ▸ hR.flow (hb.rel j) t)
  rw [← image_preimage_eq_of_subset hsub]
  -- In the compact first-countable space of all such families they form a closed set.
  exact ((hR.isSeqCompact_brokenRecords hc hP hconv).isSeqClosed.preimage
    hg.seqContinuous).isClosed.isCompact.image hg

end Compact

/-! ### The boundary -/

variable (hsep : ∀ a ∈ P, ∀ b ∈ P, A a < A b → ∃ i, c i ∈ Ioo (A a) (A b))

include hsep

/-- **The boundary is the union of the images of the composition maps**, if the levels avoid and
separate the values at the ends in `P`. -/
theorem brokenRecordsBoundary_eq_iUnion :
    brokenRecordsBoundary φ f A R c p q =
      ⋃ (r : P) (h : A r ∈ Ioo (A q) (A p)),
        range (brokenRecordsComp φ f R (hc r r.property) h) := by
  refine Subset.antisymm (fun w hw ↦ ?_) (iUnion₂_subset fun r h ↦ range_subset_iff.2 fun w ↦ ?_)
  · obtain ⟨r, hr, h, h₁, h₂⟩ :=
      (hR.mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem hc w.property).resolve_left hw
    exact mem_iUnion₂.2 ⟨⟨r, hr⟩, h, ⟨⟨_, unbrokenRecords_subset_brokenRecords h₁⟩, ⟨_, h₂⟩⟩,
      Subtype.ext (concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc r hr) w.val)⟩
  · exact hR.brokenRecordsComp_mem_brokenRecordsBoundary _ h
      (hsep r r.property p (left_mem_of_mem_brokenRecords hR.mem w.1.property) h.2) w

/-- **The boundary is the union of the images of the concatenations** at the ends in `P`, if the
levels avoid and separate the values at the ends in `P`. -/
theorem brokenRecordsBoundary_eq_iUnion_range_concat :
    brokenRecordsBoundary φ f A R c p q =
      ⋃ r : P, range (brokenRecordsConcat φ f R hR.apply_mem_Ioo (hc r r.property)) := by
  refine subset_antisymm ?_ (iUnion_subset fun r ↦ range_subset_iff.2 fun w ↦
    hR.brokenRecordsConcat_mem_brokenRecordsBoundary _ (hsep r r.property p
      (left_mem_of_mem_brokenRecords hR.mem w.1.property)
      (mem_Ioo_of_mem_brokenRecords w.1.property w.2.property hR.apply_mem_Ioo).2) w)
  rw [hR.brokenRecordsBoundary_eq_iUnion hc hsep]
  refine iUnion_mono fun r ↦ iUnion_subset fun h ↦ ?_
  rw [brokenRecordsConcat_eq_comp _ _ h]

include hc in
/-- **The boundary is closed** in the space of records, if `P` is finite, the levels avoid and
separate the values at the ends in `P`, and the spaces of records are compact. -/
theorem isClosed_brokenRecordsBoundary [T2Space X] (hP : P.Finite)
    (hK : ∀ p q : Y, IsCompact (brokenRecords φ f A R c p q)) :
    IsClosed (brokenRecordsBoundary φ f A R c p q) := by
  have : Finite P := hP
  have (p q : Y) := isCompact_iff_compactSpace.1 (hK p q)
  rw [hR.brokenRecordsBoundary_eq_iUnion hc hsep]
  exact isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun h ↦
    (isClosedEmbedding_brokenRecordsComp _ h).isClosed_range

end Levels

end IsConnectingRelation

/-! ### Unparametrized orbits -/

section Quotient

variable {S : Set X} (hS : ∀ x ∈ S, R p q x) (hpq : p ≠ q)
  (e : ∀ b ∈ Ioo (A q) (A p), Quotient (orbitRelOn φ S) ≃ₜ ↥(S ∩ {x | f x = b}))
  (he : ∀ b hb x, (e b hb).symm x = Quotient.mk _ ⟨x.val, x.property.1⟩)

include hS hpq he in
/-- The points of an orbit on the levels form the record of a single orbit. -/
private theorem coe_levelSlice_mem_unbrokenRecords (m : Quotient (orbitRelOn φ S)) :
    (fun i : c ⁻¹' Ioo (A q) (A p) ↦ (e (c i) i.property m : X)) ∈
      unbrokenRecords φ f A R c p q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep m
  refine ⟨hpq, x.val, hS _ x.property, fun i ↦ ⟨(e (c i) i.property _).property.2, ?_⟩⟩
  have h := he (c i) i.property (e (c i) i.property (Quotient.mk _ x))
  rw [Homeomorph.symm_apply_apply] at h
  obtain ⟨t, ht⟩ := (orbitRelOn_apply _ _).1 (Quotient.exact h.symm)
  exact ⟨t, ht⟩

/-- **The space of unparametrized orbits inside the space of records.** Let `S` be a set of points
whose orbits run from `p` to `q ≠ p`, and let the space of its orbits be represented by the points
of `S` on each level strictly between `A q` and `A p`, by homeomorphisms `e`. An orbit is sent to
its record, the family of its points on the levels of `c`. -/
def quotientRecord (c : ι → ℝ) :
    C(Quotient (orbitRelOn φ S), brokenRecords φ f A R c p q) where
  toFun m := ⟨fun i ↦ e (c i) i.property m, unbrokenRecords_subset_brokenRecords
    (coe_levelSlice_mem_unbrokenRecords hS hpq e he m)⟩
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal.comp
    (Homeomorph.continuous _)).subtype_mk _

/-- The record of an orbit consists of its points on the levels. -/
@[simp]
theorem coe_quotientRecord_apply (m : Quotient (orbitRelOn φ S)) (i : c ⁻¹' Ioo (A q) (A p)) :
    (quotientRecord hS hpq e he c m).val i = e (c i) i.property m :=
  (rfl)

/-- **The records of unparametrized orbits are records of single orbits.** -/
theorem coe_quotientRecord_mem_unbrokenRecords (m : Quotient (orbitRelOn φ S)) :
    (quotientRecord hS hpq e he c m).val ∈ unbrokenRecords φ f A R c p q := by
  simpa only [← coe_quotientRecord_apply hS hpq e he] using
    coe_levelSlice_mem_unbrokenRecords hS hpq e he m

/-- The records of the unparametrized orbits form the complement of the boundary, if `S` is
invariant and consists of all points whose orbits run from `p` to `q`. -/
theorem range_quotientRecord (hS' : ∀ x, R p q x → x ∈ S) (hinv : IsInvariant φ S) :
    range (quotientRecord hS hpq e he c) = (brokenRecordsBoundary φ f A R c p q)ᶜ := by
  ext w
  rw [mem_compl_iff, mem_brokenRecordsBoundary, not_not]
  constructor
  · rintro ⟨m, rfl⟩
    exact coe_quotientRecord_mem_unbrokenRecords hS hpq e he m
  · rintro ⟨-, x, hx, hw⟩
    refine ⟨Quotient.mk _ ⟨x, hS' x hx⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    obtain ⟨ha, t, ht⟩ := hw i
    -- The point `w i` of the orbit of `x` lies on the level, so it represents this orbit.
    have hwi : w.val i ∈ S := ht ▸ hinv t (hS' x hx)
    have hq : (Quotient.mk _ ⟨x, hS' x hx⟩ : Quotient (orbitRelOn φ S)) =
        (e (c i) i.property).symm ⟨w.val i, hwi, ha⟩ := by
      rw [he]
      have hback : φ (-t) (w.val i) = x := by
        rw [← ht, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      exact Quotient.sound ((orbitRelOn_apply _ _).2 ⟨-t, hback⟩)
    rw [coe_quotientRecord_apply, hq, Homeomorph.apply_symm_apply]

/-- The space of unparametrized orbits embeds in the space of records, as soon as there is a level
strictly between `A q` and `A p`. -/
theorem isEmbedding_quotientRecord (hlev : (c ⁻¹' Ioo (A q) (A p)).Nonempty) :
    IsEmbedding (quotientRecord hS hpq e he c) := by
  obtain ⟨i, hi⟩ := hlev
  -- Reading a record on one level is an embedding of the space of unparametrized orbits.
  refine .of_comp (map_continuous _)
    ((continuous_apply (⟨i, hi⟩ : c ⁻¹' Ioo (A q) (A p))).comp continuous_subtypeVal) ?_
  have h : (fun w : c ⁻¹' Ioo (A q) (A p) → X ↦ w ⟨i, hi⟩) ∘ Subtype.val ∘
      quotientRecord hS hpq e he c = Subtype.val ∘ e (c i) hi :=
    funext fun m ↦ coe_quotientRecord_apply hS hpq e he m ⟨i, hi⟩
  exact h ▸ IsEmbedding.subtypeVal.comp (e (c i) hi).isEmbedding

/-- **The space of unparametrized orbits is an open subspace of the space of records**, if `S` is
invariant and consists of all points whose orbits run from `p` to `q`, the boundary is closed, and
there is a level strictly between `A q` and `A p` as soon as there is an orbit from `p` to `q`. -/
theorem isOpenEmbedding_quotientRecord (hS' : ∀ x, R p q x → x ∈ S) (hinv : IsInvariant φ S)
    (hlev : S.Nonempty → (c ⁻¹' Ioo (A q) (A p)).Nonempty)
    (hcl : IsClosed (brokenRecordsBoundary φ f A R c p q)) :
    IsOpenEmbedding (quotientRecord hS hpq e he c) := by
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty (Quotient (orbitRelOn φ S)) with hE | ⟨⟨m⟩⟩
    · exact .of_subsingleton _
    · obtain ⟨x, -⟩ := Quotient.exists_rep m
      exact isEmbedding_quotientRecord hS hpq e he (hlev ⟨x, x.property⟩)
  · rw [range_quotientRecord hS hpq e he hS' hinv]
    exact hcl.isOpen_compl

end Quotient

end Flow
