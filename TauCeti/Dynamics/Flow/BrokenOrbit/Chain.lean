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
  (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification`).

A *chain of orbits* from `p` to `q` (`Flow.IsOrbitChain`) is a sequence of ends
`p = y 0, y 1, …, y k = q`, consecutive ones distinct, with an orbit from `y j` to `y (j + 1)` for
each `j`. Given *levels* `c i ∈ ℝ`, a chain is recorded by its points on the levels strictly between
`A q` and `A p`. This file proves the properties of the space of these records
(`Flow.brokenRecords`) that depend only on the properties of `R` collected in
`Flow.IsConnectingRelation`: composition, splitting at the first intermediate end, compactness, and
the description of the boundary. Compactness is reduced to the records of single orbits
(`Flow.unbrokenRecords`): it holds if every sequence of these has a subsequence converging to the
record of a chain.

## Main definitions

* `Flow.IsOrbitChain`: chains of orbits.
* `Flow.unbrokenRecords`, `Flow.brokenRecords`, `Flow.brokenRecordsBoundary`: the records of single
  orbits, those of chains, and the records of chains that are not records of single orbits.
* `Flow.brokenRecordsComp`: the composition maps.
* `Flow.IsConnectingRelation`: the properties of the relation `R` used here.
* `Flow.quotientRecord`: the map from the space of unparametrized orbits to the space of records.

## Main results

* `Flow.brokenRecordsComp_assoc`, `Flow.isClosedEmbedding_brokenRecordsComp`: composition is
  associative, and a closed embedding if the spaces of records are compact.
* `Flow.IsConnectingRelation.mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem`: the record of
  a chain is that of a single orbit, or splits at the first intermediate end.
* `Flow.IsConnectingRelation.exists_eq_cast_of_forall_flow_eq`: a record determines its chain, up to
  the choice of a point on each orbit, if the levels separate the ends.
* `Flow.IsConnectingRelation.isCompact_brokenRecords`: the space of records is compact.
* `Flow.IsConnectingRelation.brokenRecordsBoundary_eq_iUnion`: the boundary is the union of the
  images of the composition maps.
* `Flow.isOpenEmbedding_quotientRecord`: the unparametrized orbits form an open subspace.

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

variable {k k₁ k₂ : ℕ}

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
/-- A chain without its first orbit is a chain. -/
theorem tail {y : Fin (k + 1 + 1) → Y} {z : Fin (k + 1) → X} (h : IsOrbitChain R y z) :
    IsOrbitChain R (Fin.tail y) (Fin.tail z) where
  ne j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.ne j.succ
  rel j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.rel j.succ

end IsOrbitChain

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

/-- **The composition maps are closed embeddings** if the spaces of records are compact. -/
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

/-- **Records converge to the record of a chain.** Let the points `φ (τ j a) (v a)` of the orbits of
`v a` be such that for every level crossed by the `j`-th orbit of a chain, the points of the orbits
of `φ (τ j a) (v a)` on this level converge to a point of the `j`-th orbit. Then the records of the
orbits of `v a` converge to a record of the chain. -/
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
  -- The points on the level `c i` converge to a point of the orbit of the chain crossing it.
  have key (i : c ⁻¹' Ioo (A q) (A p)) : ∃ j t, f (φ t (z j)) = c i ∧
      Tendsto (fun a ↦ w a i) l (𝓝 (φ t (z j))) := by
    obtain ⟨j, hj⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ A (y j)) (c := c i)
      (fun j ↦ (hy j i).symm) (by simpa only [hy0] using i.property.2)
      (by simpa only [hyl] using i.property.1)
    refine ⟨j, hlim j i hj _ fun a ↦ ⟨(hw a i).1, ?_⟩⟩
    obtain ⟨t, ht⟩ := (hw a i).2
    exact ⟨t - τ j a, by rw [← φ.map_add, sub_add_cancel, ht]⟩
  choose j t ht hlim using key
  exact ⟨fun i ↦ φ (t i) (z (j i)),
    ⟨hpq, k, y, z, h, hy0, hyl, fun i ↦ ⟨ht i, j i, t i, rfl⟩⟩, tendsto_pi_nhds.2 hlim⟩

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

/-- The ends of a chain with at least one orbit belong to `P`. -/
theorem mem_of_isOrbitChain (h : IsOrbitChain R y z) (hk : k ≠ 0) (j : Fin (k + 1)) : y j ∈ P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction j using Fin.cases with
  | zero => exact hR.left_mem (h.rel 0)
  | succ j => exact hR.right_mem (h.rel j)

/-- The values of `A` decrease strictly along a chain. -/
theorem strictAnti_of_isOrbitChain (h : IsOrbitChain R y z) : StrictAnti fun j ↦ A (y j) :=
  Fin.strictAnti_iff_succ_lt.2 fun j ↦
    have hj := hR.apply_mem_Ioo (h.ne j) (h.rel j)
    hj.1.trans hj.2

/-- The values of `f` along the `j`-th orbit of a chain lie strictly between those of `A` at the
`j`-th and the next end. -/
theorem apply_flow_mem_Ioo (h : IsOrbitChain R y z) (j : Fin k) (t : ℝ) :
    f (φ t (z j)) ∈ Ioo (A (y j.succ)) (A (y j.castSucc)) :=
  hR.apply_mem_Ioo (h.ne j) (hR.flow (h.rel j) t)

/-- A point of a chain with value between the values at the ends `y (j + 1)` and `y j` lies on the
`j`-th orbit. -/
theorem eq_of_apply_flow_mem_Ioo (h : IsOrbitChain R y z) {i j : Fin k} {t : ℝ}
    (hij : f (φ t (z i)) ∈ Ioo (A (y j.succ)) (A (y j.castSucc))) : i = j :=
  (hR.strictAnti_of_isOrbitChain h).antitone.eq_of_mem_Ioo_of_mem_Icc_fin
    (hR.apply_flow_mem_Ioo h i t) (Ioo_subset_Icc_self hij)

end Chain

section Mem

variable {w : c ⁻¹' Ioo (A q) (A p) → X} (hw : w ∈ brokenRecords φ f A R c p q)

include hw

/-- If there is a record of a chain from `p` to `q`, then `p` belongs to `P`. -/
theorem left_mem_of_mem_brokenRecords : p ∈ P := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact hR.mem_of_isOrbitChain h (by rintro rfl; exact hpq rfl) _

/-- If there is a record of a chain from `p` to `q`, then `q` belongs to `P`. -/
theorem right_mem_of_mem_brokenRecords : q ∈ P := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact hR.mem_of_isOrbitChain h (by rintro rfl; exact hpq rfl) _

/-- If there is a record of a chain from `p` to `q`, then `A q < A p`. -/
theorem lt_of_mem_brokenRecords : A q < A p := by
  obtain ⟨hpq, k, y, z, h, rfl, rfl, -⟩ := hw
  exact hR.strictAnti_of_isOrbitChain h
    (Fin.pos_iff_ne_zero.2 fun hk ↦ hpq (congrArg y hk).symm)

end Mem

/-- There are no records of chains from `p` to `q` if `A p ≤ A q`. -/
theorem brokenRecords_eq_empty_of_le (h : A p ≤ A q) : brokenRecords φ f A R c p q = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ (hR.lt_of_mem_brokenRecords hw).not_ge h

/-! ### A record determines its chain -/

section Unique

variable (hsep : ∀ a ∈ P, ∀ b ∈ P, A a < A b → ∃ i, c i ∈ Ioo (A a) (A b))

include hsep

/-- Uniqueness of the chain, for two chains having a common point on each level. -/
private theorem exists_eq_cast_of_forall_exists_flow_eq {k k' : ℕ} {y : Fin (k + 1) → Y}
    {z : Fin k → X} {y' : Fin (k' + 1) → Y} {z' : Fin k' → X} (h : IsOrbitChain R y z)
    (h' : IsOrbitChain R y' z') (h0 : y 0 = y' 0) (hl : y (Fin.last k) = y' (Fin.last k'))
    (H : ∀ i, c i ∈ Ioo (A (y (Fin.last k))) (A (y 0)) →
      ∃ x, f x = c i ∧ (∃ j t, φ t (z j) = x) ∧ ∃ j t, φ t (z' j) = x) :
    ∃ e : k = k', (∀ j, y j = y' (Fin.cast (congrArg (· + 1) e) j)) ∧
      ∀ j, ∃ t, φ t (z j) = z' (Fin.cast e j) := by
  have hA := hR.strictAnti_of_isOrbitChain h
  have hA' := hR.strictAnti_of_isOrbitChain h'
  induction k generalizing k' with
  | zero =>
    obtain _ | k' := k'
    · exact ⟨rfl, fun j ↦ by rwa [Fin.fin_one_eq_zero j], fun j ↦ j.elim0⟩
    · exact absurd (congrArg A (h0.symm.trans hl)) (hA' (Fin.last_pos)).ne'
  | succ k ih =>
    obtain _ | k' := k'
    · exact absurd (congrArg A (h0.trans hl.symm)) (hA (Fin.last_pos)).ne'
    -- On a level between the first two ends of `y`, both chains are on their first orbit.
    obtain ⟨i, hi⟩ := hsep _ (hR.right_mem (h.rel 0)) _ (hR.left_mem (h.rel 0))
      (hA (Fin.castSucc_lt_succ (i := 0)))
    obtain ⟨_, hx, ⟨j, t, rfl⟩, j', t', ht⟩ :=
      H i ⟨(hA.antitone (Fin.le_last _)).trans_lt hi.1, hi.2⟩
    obtain rfl := hR.eq_of_apply_flow_mem_Ioo h (hx ▸ hi)
    have h₁ := hR.flow (h.rel 0) t
    have h₂ := hR.flow (h'.rel j') t'
    rw [ht] at h₂
    obtain rfl : j' = 0 := Fin.castSucc_injective _
      (hA'.injective (congrArg A ((hR.left_unique h₁ h₂).symm.trans h0)))
    -- Hence the second ends agree, and the remaining chains satisfy the same hypotheses.
    have h1 : y (Fin.succ 0) = y' (Fin.succ 0) := hR.right_unique h₁ h₂
    obtain ⟨rfl, hy, hz⟩ := ih h.tail h'.tail h1 hl (fun i hi ↦ by
      obtain ⟨x, hx, ⟨j, t, ht⟩, j', t', ht'⟩ := H i ⟨hi.1, hi.2.trans (hA (Fin.succ_pos 0))⟩
      refine ⟨x, hx, ?_, ?_⟩
      · induction j using Fin.cases with
        | zero =>
          exact absurd hi.2 (hx ▸ ht ▸ (hR.apply_flow_mem_Ioo h 0 t).1).not_gt
        | succ j => exact ⟨j, t, ht⟩
      · induction j' using Fin.cases with
        | zero =>
          exact absurd (h1 ▸ hi.2) (hx ▸ ht' ▸ (hR.apply_flow_mem_Ioo h' 0 t').1).not_gt
        | succ j => exact ⟨j, t', ht'⟩) (hR.strictAnti_of_isOrbitChain h.tail)
      (hR.strictAnti_of_isOrbitChain h'.tail)
    refine ⟨rfl, Fin.cases h0 hy, Fin.cases ⟨-t' + t, ?_⟩ hz⟩
    rw [φ.map_add, ← ht, ← φ.map_add, neg_add_cancel, φ.map_zero_apply, Fin.cast_refl, id]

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
  exact hR.exists_eq_cast_of_forall_exists_flow_eq hsep h h' hy0'.symm hyl'.symm fun i hi ↦
    ⟨w ⟨i, hi⟩, (hw ⟨i, hi⟩).1, (hw ⟨i, hi⟩).2, hw' ⟨i, hi⟩⟩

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
  have hle := (hR.strictAnti_of_isOrbitChain hb).antitone (Fin.le_last j.succ)
  exact (h.1.trans_le hle).ne (congrArg A (hR.right_unique h₁ (hR.flow (hb.rel j) t')))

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
  · have hanti := hR.strictAnti_of_isOrbitChain hb
    have h : A (y 1) ∈ Ioo (A (y (Fin.last (k + 2)))) (A (y 0)) :=
      ⟨hanti (by simp [Fin.lt_def]), hanti Fin.zero_lt_one⟩
    -- The orbit through a level is the first one exactly above the value at `y 1`.
    have hcomp (i) {j : Fin (k + 2)} {t : ℝ} (ht : φ t (z j) = w i) :
        c i ∈ Ioo (A (y j.succ)) (A (y j.castSucc)) := by
      rw [← (hw i).1, ← ht]
      exact hR.apply_flow_mem_Ioo hb j t
    refine .inr ⟨y 1, hR.mem_of_isOrbitChain hb (by simp) _, h,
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
    exact key p (hR.left_mem_of_mem_brokenRecords (hw 0)) hw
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
        brokenRecords φ f A R c r q := by
    by_contra hcon
    obtain ⟨n, hn, hn'⟩ := ((not_frequently.1 hU).and
      (eventually_all.2 fun r ↦ not_frequently.1 (not_exists.1 hcon r))).exists
    obtain ⟨r, hr, h⟩ :=
      (hR.mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem hc (hw n)).resolve_left hn
    exact hn' ⟨r, hr⟩ h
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

variable [T2Space X] [FirstCountableTopology X] [Countable ι]

/-- **The space of records is compact**, for countably many levels, none of them the value at an end
in the finite set `P`, if every sequence of records of single orbits has a subsequence converging to
the record of a chain. -/
theorem isCompact_brokenRecords [CompactSpace X] : IsCompact (brokenRecords φ f A R c p q) :=
  (hR.isSeqCompact_brokenRecords hc hP hconv).isSeqClosed.isClosed.isCompact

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
      (hsep r r.property p (hR.left_mem_of_mem_brokenRecords w.1.property) h.2) w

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

/-- The records of the unparametrized orbits form the complement of the boundary, if `S` consists of
all points whose orbits run from `p` to `q`. -/
theorem range_quotientRecord (hS' : ∀ x, R p q x → x ∈ S) (hinv : IsInvariant φ S) :
    range (quotientRecord hS hpq e he c) = (brokenRecordsBoundary φ f A R c p q)ᶜ := by
  ext w
  rw [mem_compl_iff, mem_brokenRecordsBoundary, not_not]
  constructor
  · rintro ⟨m, rfl⟩
    simpa only [← coe_quotientRecord_apply hS hpq e he] using
      coe_levelSlice_mem_unbrokenRecords hS hpq e he m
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

/-- **The space of unparametrized orbits is an open subspace of the space of records**, if the
boundary is closed and there is a level strictly between `A q` and `A p` as soon as there is an
orbit from `p` to `q`. -/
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
