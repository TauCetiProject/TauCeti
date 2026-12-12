/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.KnotTheory.Foam.ClosedWeb.Labeled
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Basic

/-!
# Zero-label erasure of labelled closed webs

For labels in an additive monoid in which a sum vanishes only when both summands do (such as
`ℕ`; formally, a Dedekind-finite monoid without nontrivial additive units), the ordered vertex
rule `a + b = c` leaves three possibilities at every vertex of a labelled closed web: all three
labels are nonzero, exactly one input label is zero and the other two ends carry one common
label (an `(a, 0, a)` vertex), or all three labels are zero.

Zero-label erasure deletes every zero-labelled edge and circle, deletes the all-zero vertices,
and smooths every `(a, 0, a)` vertex by joining its two surviving ends into one edge. A maximal
chain of nonzero edges through smoothed vertices becomes a single edge when it starts and ends at
retained vertices, and a single vertex-free circle when it closes up. The retained vertices keep
their cyclic orders and merge/split roles, and every surviving edge or circle keeps its label.

## Main definitions

* `TauCeti.LabeledClosedWeb.IsNonzeroVertex`: a vertex whose three ends carry nonzero labels.
* `TauCeti.LabeledClosedWeb.chainEquiv`: following chains through smoothed vertices matches
  edges with retained source to edges with retained target.
* `TauCeti.LabeledClosedWeb.ClosedChain`: the closed chains of nonzero edges through smoothed
  vertices only, as cycles of the forward chain successor.
* `TauCeti.LabeledClosedWeb.eraseZero`: the zero-label erasure of a labelled closed web.

## Main results

* `TauCeti.LabeledClosedWeb.eraseZero_source_coe`, `TauCeti.LabeledClosedWeb.eraseZero_target_coe`:
  an erased edge runs from the source of the first edge of its chain to the target of the last.
* `TauCeti.LabeledClosedWeb.Iso.eraseZero`: erasure respects isomorphisms of labelled webs.
* `TauCeti.LabeledClosedWeb.eraseZeroIso`: a web without zero labels is its own erasure.
* `TauCeti.LabeledClosedWeb.eraseZeroEraseZeroIso`: erasure is idempotent up to isomorphism.
* `TauCeti.LabeledClosedWeb.eraseZeroIsoEmpty`: an all-zero web erases to the empty web.
* `TauCeti.LabeledClosedWeb.eraseZeroThetaIso`: erasing the two `(a, 0, a)` vertices of the
  theta web labelled `a` and `0` joins its two `a`-labelled edges into one `a`-labelled circle.

The erasure rule for webs is that of L.-H. Robert and E. Wagner, *A closed formula for the
evaluation of foams*, arXiv:1702.04140v3, Remark 2.13, for the natural-label instance of
H. Goertz, L. Marino and P. Wedrich, *Monoidal 2-categories from foam evaluation*,
arXiv:2602.11120v1, Examples 2.10–2.11.
-/

public section

noncomputable section

namespace TauCeti.LabeledClosedWeb

open ClosedWeb Equiv

universe u w

variable {Λ : Type w}

section Erasure

variable [AddMonoid Λ] (W : LabeledClosedWeb.{u} Λ)

/-- A vertex is retained by zero-label erasure when all three of its ends carry nonzero
labels. -/
def IsNonzeroVertex (v : W.Vertex) : Prop :=
  ∀ i, W.edgeLabel (W.ends (v, i)).1 ≠ 0

theorem isNonzeroVertex_def (v : W.Vertex) :
    W.IsNonzeroVertex v ↔ ∀ i, W.edgeLabel (W.ends (v, i)).1 ≠ 0 := Iff.rfl

variable {W} in
/-- Without zero edge labels every vertex is retained. -/
theorem isNonzeroVertex_of_forall_edgeLabel_ne_zero (h : ∀ e, W.edgeLabel e ≠ 0)
    (v : W.Vertex) : W.IsNonzeroVertex v :=
  fun _ ↦ h _

variable {W} in
/-- Every edge ending at a retained vertex has a nonzero label. -/
theorem IsNonzeroVertex.edgeLabel_ne_zero {d : W.End} (h : W.IsNonzeroVertex (W.incident d)) :
    W.edgeLabel d.1 ≠ 0 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := W.ends.surjective d
  simp only [incident_ends] at h
  exact h i

open scoped Classical in
/-- The exchange of local slots used to smooth a vertex: slot zero is exchanged with slot two
when slot one carries the zero label, and with slot one otherwise. -/
def smoothingSwap (v : W.Vertex) : Perm (Fin 3) :=
  if W.edgeLabel (W.ends (v, 1)).1 = 0 then swap 0 2 else swap 0 1

theorem smoothingSwap_of_edgeLabel_eq_zero {v : W.Vertex} (h : W.edgeLabel (W.ends (v, 1)).1 = 0) :
    W.smoothingSwap v = swap 0 2 := by
  simp [smoothingSwap, h]

theorem smoothingSwap_of_edgeLabel_ne_zero {v : W.Vertex} (h : W.edgeLabel (W.ends (v, 1)).1 ≠ 0) :
    W.smoothingSwap v = swap 0 1 := by
  simp [smoothingSwap, h]

theorem smoothingSwap_smoothingSwap (v : W.Vertex) (i : Fin 3) :
    W.smoothingSwap v (W.smoothingSwap v i) = i := by
  by_cases h : W.edgeLabel (W.ends (v, 1)).1 = 0
  · rw [W.smoothingSwap_of_edgeLabel_eq_zero h, swap_apply_self]
  · rw [W.smoothingSwap_of_edgeLabel_ne_zero h, swap_apply_self]

/-- Passing through a vertex: each end goes to the end in the exchanged slot at its vertex.
At a smoothed vertex this joins the two nonzero ends and fixes the zero end. -/
def smoothEnd : Perm W.End :=
  W.ends.symm.trans ((prodShear (Equiv.refl _) W.smoothingSwap).trans W.ends)

@[simp] theorem smoothEnd_ends (v : W.Vertex) (i : Fin 3) :
    W.smoothEnd (W.ends (v, i)) = W.ends (v, W.smoothingSwap v i) := by
  simp [smoothEnd, prodShear]

@[simp] theorem incident_smoothEnd (d : W.End) : W.incident (W.smoothEnd d) = W.incident d := by
  obtain ⟨⟨v, i⟩, rfl⟩ := W.ends.surjective d
  simp

@[simp] theorem smoothEnd_smoothEnd (d : W.End) : W.smoothEnd (W.smoothEnd d) = d := by
  obtain ⟨⟨v, i⟩, rfl⟩ := W.ends.surjective d
  simp [smoothingSwap_smoothingSwap]

/-- The ends at retained vertices, indexed by the retained vertices and their local slots. -/
def retainedSlotEquiv : {v // W.IsNonzeroVertex v} × Fin 3 ≃
    {d : W.End // W.IsNonzeroVertex (W.incident d)} :=
  prodSubtypeFstEquivSubtypeProd.symm.trans
    (W.ends.subtypeEquiv fun x ↦ by rw [incident_ends])

@[simp] theorem retainedSlotEquiv_apply_coe (x : {v // W.IsNonzeroVertex v} × Fin 3) :
    (W.retainedSlotEquiv x).val = W.ends (x.1.val, x.2) := (rfl)

@[simp] theorem retainedSlotEquiv_symm_apply_fst_coe
    (d : {d : W.End // W.IsNonzeroVertex (W.incident d)}) :
    (W.retainedSlotEquiv.symm d).1.val = W.incident d.val :=
  (W.incident_def d.val).symm

@[simp] theorem retainedSlotEquiv_symm_apply_snd
    (d : {d : W.End // W.IsNonzeroVertex (W.incident d)}) :
    (W.retainedSlotEquiv.symm d).2 = (W.ends.symm d.val).2 := (rfl)

/-- The edge reached from `e` by passing through the vertex at its end of direction `b`. -/
def stepEdge (b : Bool) (e : W.Edge) : W.Edge :=
  (W.smoothEnd (e, b)).1

theorem stepEdge_def (b : Bool) (e : W.Edge) : W.stepEdge b e = (W.smoothEnd (e, b)).1 := (rfl)

variable [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)]

/-- At a vertex that is not retained, a nonzero end is joined to an end of the opposite
direction carrying the same label. -/
theorem smoothEnd_snd_and_edgeLabel {d : W.End} (hd : W.edgeLabel d.1 ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.incident d)) :
    (W.smoothEnd d).2 = !d.2 ∧ W.edgeLabel (W.smoothEnd d).1 = W.edgeLabel d.1 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := W.ends.surjective d
  simp only [incident_ends, isNonzeroVertex_def, not_forall, not_not] at hv
  obtain ⟨j, hj⟩ := hv
  have hrule := W.isLabeling.add_eq v
  have h1 := W.orientation_one v
  have h2 := W.orientation_two v
  rw [smoothEnd_ends]
  by_cases ha : W.edgeLabel (W.ends (v, 1)).1 = 0
  · rw [W.smoothingSwap_of_edgeLabel_eq_zero ha]
    rw [ha, zero_add] at hrule
    fin_cases i
    · simp [h2, hrule]
    · exact absurd ha hd
    · simp [h2, hrule]
  · have hb : W.edgeLabel (W.ends (v, 2)).1 = 0 := by
      fin_cases j
      · exact absurd (eq_zero_of_add_right (hrule.trans hj)) ha
      · exact absurd hj ha
      · exact hj
    rw [hb, add_zero] at hrule
    rw [W.smoothingSwap_of_edgeLabel_ne_zero ha]
    fin_cases i
    · simp [h1, hrule]
    · simp [h1, hrule]
    · exact absurd hb hd

variable {W}

/-- At a vertex that is not retained, a nonzero end passes to the end of the next edge with
the opposite direction. -/
theorem smoothEnd_eq_stepEdge {b : Bool} {e : W.Edge} (he : W.edgeLabel e ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.incident (e, b))) :
    W.smoothEnd (e, b) = (W.stepEdge b e, !b) :=
  Prod.ext rfl (W.smoothEnd_snd_and_edgeLabel he hv).1

/-- Passing through a vertex that is not retained preserves a nonzero label. -/
theorem edgeLabel_stepEdge {b : Bool} {e : W.Edge} (he : W.edgeLabel e ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.incident (e, b))) :
    W.edgeLabel (W.stepEdge b e) = W.edgeLabel e :=
  (W.smoothEnd_snd_and_edgeLabel he hv).2

/-- The next edge starts, in the opposite direction, at the vertex just passed. -/
theorem incident_stepEdge {b : Bool} {e : W.Edge} (he : W.edgeLabel e ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.incident (e, b))) :
    W.incident (W.stepEdge b e, !b) = W.incident (e, b) := by
  rw [← smoothEnd_eq_stepEdge he hv, incident_smoothEnd]

/-- Passing back through the same vertex returns to the original edge. -/
theorem stepEdge_not_stepEdge {b : Bool} {e : W.Edge} (he : W.edgeLabel e ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.incident (e, b))) :
    W.stepEdge (!b) (W.stepEdge b e) = e := by
  rw [stepEdge_def, ← smoothEnd_eq_stepEdge he hv, smoothEnd_smoothEnd]

/-! ### Chains through smoothed vertices

A chain starts with an edge `e` whose end of direction `b` lies at a retained vertex, and
repeatedly passes through the vertex at the end of direction `!b`. -/

/-- Labels are constant along a chain as long as it meets no retained vertex. -/
theorem edgeLabel_iterate_stepEdge {b : Bool} {e : W.Edge} (he : W.edgeLabel e ≠ 0) {n : ℕ}
    (h : ∀ m < n, ¬W.IsNonzeroVertex (W.incident ((W.stepEdge b)^[m] e, b))) :
    W.edgeLabel ((W.stepEdge b)^[n] e) = W.edgeLabel e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm)
    rw [Function.iterate_succ_apply', edgeLabel_stepEdge (ih ▸ he) (h n n.lt_succ_self), ih]

/-- Walking back along a chain that meets no retained vertex undoes the forward steps. -/
theorem iterate_stepEdge_not_iterate_stepEdge {b : Bool} {e : W.Edge}
    (he : W.edgeLabel e ≠ 0) {n : ℕ}
    (h : ∀ m < n, ¬W.IsNonzeroVertex (W.incident ((W.stepEdge b)^[m] e, b))) {i : ℕ}
    (hi : i ≤ n) :
    (W.stepEdge (!b))^[i] ((W.stepEdge b)^[n] e) = (W.stepEdge b)^[n - i] e := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
    obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    have hkn : k < n := by omega
    rw [hk, Function.iterate_succ_apply',
      stepEdge_not_stepEdge
        ((edgeLabel_iterate_stepEdge he fun m hm ↦ h m (by omega)).trans_ne he) (h k hkn)]
    congr 1
    omega

/-- After a step through a vertex that is not retained, the next edge starts, in the opposite
direction, at the vertex just passed. -/
theorem incident_iterate_succ_stepEdge {b : Bool} {e : W.Edge} (he : W.edgeLabel e ≠ 0) {k : ℕ}
    (h : ∀ m ≤ k, ¬W.IsNonzeroVertex (W.incident ((W.stepEdge b)^[m] e, b))) :
    W.incident ((W.stepEdge b)^[k + 1] e, !b) = W.incident ((W.stepEdge b)^[k] e, b) := by
  rw [Function.iterate_succ_apply']
  exact incident_stepEdge ((edgeLabel_iterate_stepEdge he fun m hm ↦ h m hm.le).trans_ne he)
    (h k le_rfl)

/-- A chain starting at a retained vertex reaches a retained vertex again. -/
theorem exists_isNonzeroVertex_iterate_stepEdge (b : Bool) {e : W.Edge}
    (he : W.IsNonzeroVertex (W.incident (e, b))) :
    ∃ k, W.IsNonzeroVertex (W.incident ((W.stepEdge (!b))^[k] e, !b)) := by
  by_contra h
  push Not at h
  have hl : W.edgeLabel e ≠ 0 := he.edgeLabel_ne_zero
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ (W.stepEdge (!b))^[k] e
  -- Walking back reduces a repetition of the chain to a return to its first edge, whose
  -- `b`-end lies at a retained vertex, while every later edge enters a smoothed vertex.
  have key : ∀ {i j : ℕ}, i < j →
      (W.stepEdge (!b))^[i] e = (W.stepEdge (!b))^[j] e → False := by
    intro i j hlt heq
    have hback := congrArg ((W.stepEdge (!(!b)))^[i]) heq
    rw [iterate_stepEdge_not_iterate_stepEdge hl (fun m _ ↦ h m) le_rfl,
      iterate_stepEdge_not_iterate_stepEdge hl (fun m _ ↦ h m) hlt.le, Nat.sub_self,
      Function.iterate_zero_apply] at hback
    obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
    rw [hk] at hback
    have hinc := incident_iterate_succ_stepEdge (k := k) hl fun m _ ↦ h m
    rw [Bool.not_not, ← hback] at hinc
    exact h k (hinc ▸ he)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key hlt heq
  · exact key hlt heq.symm

open scoped Classical in
/-- The last edge of the chain that starts with `e` at its retained `b`-end and passes
through smoothed vertices until it reaches a retained vertex at an end of direction `!b`. -/
def chainEnd (b : Bool) (e : {e : W.Edge // W.IsNonzeroVertex (W.incident (e, b))}) :
    {e : W.Edge // W.IsNonzeroVertex (W.incident (e, !b))} :=
  ⟨(W.stepEdge (!b))^[Nat.find (exists_isNonzeroVertex_iterate_stepEdge b e.property)] e.val,
    Nat.find_spec (exists_isNonzeroVertex_iterate_stepEdge b e.property)⟩

open scoped Classical in
theorem chainEnd_coe (b : Bool) (e : {e : W.Edge // W.IsNonzeroVertex (W.incident (e, b))}) :
    (W.chainEnd b e).val =
      (W.stepEdge (!b))^[Nat.find (exists_isNonzeroVertex_iterate_stepEdge b e.property)] e.val :=
  (rfl)

/-- A chain whose first edge also ends at a retained vertex consists of that edge alone. -/
theorem chainEnd_of_isNonzeroVertex {b : Bool}
    {e : {e : W.Edge // W.IsNonzeroVertex (W.incident (e, b))}}
    (h : W.IsNonzeroVertex (W.incident (e.val, !b))) : W.chainEnd b e = ⟨e.val, h⟩ := by
  classical
  apply Subtype.ext
  rw [chainEnd_coe, (Nat.find_eq_zero _).mpr h, Function.iterate_zero_apply]

/-- The two ends of a chain carry the same label. -/
theorem edgeLabel_chainEnd (b : Bool)
    (e : {e : W.Edge // W.IsNonzeroVertex (W.incident (e, b))}) :
    W.edgeLabel (W.chainEnd b e).val = W.edgeLabel e.val := by
  classical
  rw [chainEnd_coe]
  exact edgeLabel_iterate_stepEdge e.property.edgeLabel_ne_zero fun m hm ↦ Nat.find_min _ hm

/-- Following a chain backwards from its last edge returns to its first edge. -/
theorem chainEnd_chainEnd (b : Bool)
    (e : {e : W.Edge // W.IsNonzeroVertex (W.incident (e, b))}) :
    (W.chainEnd (!b) ⟨(W.chainEnd b e).val, (W.chainEnd b e).property⟩).val = e.val := by
  classical
  have hl : W.edgeLabel e.val ≠ 0 := e.property.edgeLabel_ne_zero
  have hmin : ∀ m < Nat.find (exists_isNonzeroVertex_iterate_stepEdge b e.property),
      ¬W.IsNonzeroVertex (W.incident ((W.stepEdge (!b))^[m] e.val, !b)) :=
    fun m hm ↦ Nat.find_min _ hm
  set k := Nat.find (exists_isNonzeroVertex_iterate_stepEdge b e.property) with hk
  have hback : ∀ i ≤ k, (W.stepEdge (!(!b)))^[i] (W.chainEnd b e).val =
      (W.stepEdge (!b))^[k - i] e.val := fun i hi ↦ by
    rw [chainEnd_coe, ← hk]
    exact iterate_stepEdge_not_iterate_stepEdge hl hmin hi
  have hfind :
      Nat.find (exists_isNonzeroVertex_iterate_stepEdge (!b) (W.chainEnd b e).property) = k := by
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hback k le_rfl, Nat.sub_self, Function.iterate_zero_apply, Bool.not_not]
      exact e.property
    · obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
      rw [hback m hm.le, hj, incident_iterate_succ_stepEdge hl fun m' hm' ↦ hmin m' (by omega)]
      exact hmin j (by omega)
  rw [chainEnd_coe, hfind, hback k le_rfl, Nat.sub_self, Function.iterate_zero_apply]

variable (W)

/-- Following chains through smoothed vertices matches the edges whose source is retained with
the edges whose target is retained. -/
def chainEquiv : {e : W.Edge // W.IsNonzeroVertex (W.source e)} ≃
    {e : W.Edge // W.IsNonzeroVertex (W.target e)} where
  toFun e := ⟨(W.chainEnd false ⟨e.val, by simpa only [source_def] using e.property⟩).val,
    by simpa only [target_def, Bool.not_false] using (W.chainEnd false _).property⟩
  invFun e := ⟨(W.chainEnd true ⟨e.val, by simpa only [target_def] using e.property⟩).val,
    by simpa only [source_def, Bool.not_true] using (W.chainEnd true _).property⟩
  left_inv e := Subtype.ext (W.chainEnd_chainEnd false _)
  right_inv e := Subtype.ext (W.chainEnd_chainEnd true _)

@[simp] theorem edgeLabel_chainEquiv (e : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    W.edgeLabel (W.chainEquiv e).val = W.edgeLabel e.val :=
  W.edgeLabel_chainEnd false _

@[simp] theorem edgeLabel_chainEquiv_symm
    (e : {e : W.Edge // W.IsNonzeroVertex (W.target e)}) :
    W.edgeLabel (W.chainEquiv.symm e).val = W.edgeLabel e.val :=
  W.edgeLabel_chainEnd true _

theorem chainEquiv_apply_coe (e : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    (W.chainEquiv e).val =
      (W.chainEnd false ⟨e.val, by simpa only [source_def] using e.property⟩).val :=
  (rfl)

theorem chainEquiv_symm_apply_coe (e : {e : W.Edge // W.IsNonzeroVertex (W.target e)}) :
    (W.chainEquiv.symm e).val =
      (W.chainEnd true ⟨e.val, by simpa only [target_def] using e.property⟩).val :=
  (rfl)

/-- A single edge between retained vertices is its own chain. -/
theorem chainEquiv_of_isNonzeroVertex_target
    (e : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) (h : W.IsNonzeroVertex (W.target e.val)) :
    W.chainEquiv e = ⟨e.val, h⟩ := by
  apply Subtype.ext
  rw [chainEquiv_apply_coe, W.chainEnd_of_isNonzeroVertex (b := false)
    (by simpa only [target_def, Bool.not_false] using h)]

/-- A single edge between retained vertices is its own chain. -/
theorem chainEquiv_symm_of_isNonzeroVertex_source
    (e : {e : W.Edge // W.IsNonzeroVertex (W.target e)}) (h : W.IsNonzeroVertex (W.source e.val)) :
    W.chainEquiv.symm e = ⟨e.val, h⟩ := by
  apply Subtype.ext
  rw [chainEquiv_symm_apply_coe, W.chainEnd_of_isNonzeroVertex (b := true)
    (by simpa only [source_def, Bool.not_true] using h)]

/-! ### Closed chains -/

/-- Nonzero edges whose forward chain never meets a retained vertex. They form the closed
chains through smoothed vertices only, which become vertex-free circles. -/
abbrev ClosedChainEdge : Type u :=
  {e : W.Edge // W.edgeLabel e ≠ 0 ∧
    ∀ k, ¬W.IsNonzeroVertex (W.incident ((W.stepEdge true)^[k] e, true))}

/-- The forward chain successor of an edge in a closed chain. -/
private def closedChainStep (e : W.ClosedChainEdge) : W.ClosedChainEdge :=
  ⟨W.stepEdge true e.val,
    (edgeLabel_stepEdge (b := true) e.property.1 (e.property.2 0)).symm ▸ e.property.1,
    fun k ↦ by simpa only [← Function.iterate_succ_apply] using e.property.2 (k + 1)⟩

private theorem closedChainStep_injective : Function.Injective W.closedChainStep := by
  intro e e' h
  apply Subtype.ext
  have h' := congrArg (fun x : W.ClosedChainEdge ↦ W.stepEdge false x.val) h
  have h₁ := stepEdge_not_stepEdge (b := true) e.property.1 (e.property.2 0)
  have h₂ := stepEdge_not_stepEdge (b := true) e'.property.1 (e'.property.2 0)
  rw [Bool.not_true] at h₁ h₂
  simpa only [closedChainStep, h₁, h₂] using h'

/-- The forward chain successor permutes the edges of closed chains. -/
def closedChainSucc : Perm W.ClosedChainEdge :=
  Equiv.ofBijective W.closedChainStep (Finite.injective_iff_bijective.mp
    W.closedChainStep_injective)

@[simp] theorem closedChainSucc_apply_coe (e : W.ClosedChainEdge) :
    (W.closedChainSucc e).val = W.stepEdge true e.val := (rfl)

/-- The backward chain successor: the inverse of the closed-chain successor steps back through
the source vertex. -/
@[simp] theorem closedChainSucc_symm_apply_coe (e : W.ClosedChainEdge) :
    (W.closedChainSucc.symm e).val = W.stepEdge false e.val := by
  obtain ⟨e, rfl⟩ := W.closedChainSucc.surjective e
  rw [Equiv.symm_apply_apply, closedChainSucc_apply_coe]
  exact (stepEdge_not_stepEdge (b := true) e.property.1 (e.property.2 0)).symm

theorem edgeLabel_closedChainSucc (e : W.ClosedChainEdge) :
    W.edgeLabel (W.closedChainSucc e).val = W.edgeLabel e.val :=
  edgeLabel_stepEdge (b := true) e.property.1 (e.property.2 0)

/-- Labels are constant along a closed chain. -/
theorem edgeLabel_pow_closedChainSucc (n : ℕ) (e : W.ClosedChainEdge) :
    W.edgeLabel ((W.closedChainSucc ^ n) e).val = W.edgeLabel e.val := by
  rw [Perm.coe_pow]
  exact congrFun (Function.iterate_invariant (g := fun x : W.ClosedChainEdge ↦ W.edgeLabel x.val)
    (funext W.edgeLabel_closedChainSucc) n) e

/-- The closed chains of nonzero edges through smoothed vertices only: the cycles of the
forward chain successor. -/
abbrev ClosedChain : Type u := Quotient (Perm.SameCycle.setoid W.closedChainSucc)

/-- The common label of the edges of a closed chain. -/
def closedChainLabel : W.ClosedChain → Λ :=
  Quotient.lift (fun e : W.ClosedChainEdge ↦ W.edgeLabel e.val) fun e e' h ↦ by
    obtain ⟨n, -, rfl⟩ := Perm.SameCycle.exists_pow_eq' h
    exact (W.edgeLabel_pow_closedChainSucc n e).symm

@[simp] theorem closedChainLabel_mk (e : W.ClosedChainEdge) :
    W.closedChainLabel ⟦e⟧ = W.edgeLabel e.val := (rfl)

/-- Closed chains carry nonzero labels. -/
theorem closedChainLabel_ne_zero (c : W.ClosedChain) : W.closedChainLabel c ≠ 0 :=
  Quotient.inductionOn c fun e ↦ e.property.1

/-! ### The erased web -/

/-- Ends at retained vertices, matched with the ends of the erased edges. A source end belongs
to the edge starting there; a target end belongs to the first edge of the chain ending there. -/
def retainedEndEquiv : {d : W.End // W.IsNonzeroVertex (W.incident d)} ≃
    {e : W.Edge // W.IsNonzeroVertex (W.source e)} × Bool where
  toFun
    | ⟨(e, false), h⟩ => (⟨e, by rwa [source_def]⟩, false)
    | ⟨(e, true), h⟩ => (W.chainEquiv.symm ⟨e, by rwa [target_def]⟩, true)
  invFun
    | (e, false) => ⟨(e.val, false), by simpa only [source_def] using e.property⟩
    | (e, true) =>
      ⟨((W.chainEquiv e).val, true), by simpa only [target_def] using (W.chainEquiv e).property⟩
  left_inv := by
    rintro ⟨⟨e, _ | _⟩, h⟩
    · rfl
    · simp
  right_inv := by
    rintro ⟨e, _ | _⟩
    · rfl
    · simp

@[simp] theorem retainedEndEquiv_apply_false (e : W.Edge)
    (h : W.IsNonzeroVertex (W.incident (e, false))) :
    W.retainedEndEquiv ⟨(e, false), h⟩ = (⟨e, by rwa [source_def]⟩, false) := (rfl)

@[simp] theorem retainedEndEquiv_apply_true (e : W.Edge)
    (h : W.IsNonzeroVertex (W.incident (e, true))) :
    W.retainedEndEquiv ⟨(e, true), h⟩ = (W.chainEquiv.symm ⟨e, by rwa [target_def]⟩, true) :=
  (rfl)

@[simp] theorem retainedEndEquiv_symm_apply_false
    (e : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    W.retainedEndEquiv.symm (e, false) =
      ⟨(e.val, false), by simpa only [source_def] using e.property⟩ := (rfl)

@[simp] theorem retainedEndEquiv_symm_apply_true
    (e : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    W.retainedEndEquiv.symm (e, true) =
      ⟨((W.chainEquiv e).val, true), by simpa only [target_def] using (W.chainEquiv e).property⟩ :=
  (rfl)

@[simp] theorem retainedEndEquiv_snd (d : {d : W.End // W.IsNonzeroVertex (W.incident d)}) :
    (W.retainedEndEquiv d).2 = d.val.2 := by
  obtain ⟨⟨e, _ | _⟩, h⟩ := d <;> rfl

@[simp] theorem edgeLabel_retainedEndEquiv_fst
    (d : {d : W.End // W.IsNonzeroVertex (W.incident d)}) :
    W.edgeLabel (W.retainedEndEquiv d).1.val = W.edgeLabel d.val.1 := by
  obtain ⟨⟨e, _ | _⟩, h⟩ := d
  · rfl
  · exact W.edgeLabel_chainEquiv_symm _

/-- An end at a retained vertex belongs to its own edge when the other end of that edge is
also retained. -/
theorem retainedEndEquiv_fst_coe_of_isNonzeroVertex
    (d : {d : W.End // W.IsNonzeroVertex (W.incident d)})
    (h : W.IsNonzeroVertex (W.incident (d.val.1, !d.val.2))) :
    (W.retainedEndEquiv d).1.val = d.val.1 := by
  obtain ⟨⟨e, _ | _⟩, hd⟩ := d
  · rfl
  · exact congrArg Subtype.val (W.chainEquiv_symm_of_isNonzeroVertex_source _
      (by simpa only [source_def, Bool.not_true] using h))

/-- Zero-label erasure. Zero-labelled edges and circles and all-zero vertices are deleted;
each maximal chain of nonzero edges through `(a, 0, a)` vertices becomes one edge between
retained vertices, represented by its first edge, or one vertex-free circle when it closes up.
Retained vertices keep their local slots, hence their cyclic orders and merge/split roles. -/
abbrev eraseZero : LabeledClosedWeb.{u} Λ where
  Vertex := {v // W.IsNonzeroVertex v}
  Edge := {e // W.IsNonzeroVertex (W.source e)}
  Circle := {c // W.circleLabel c ≠ 0} ⊕ W.ClosedChain
  ends := W.retainedSlotEquiv.trans W.retainedEndEquiv
  orientation_one v := by
    simp only [Equiv.trans_apply, retainedEndEquiv_snd, retainedSlotEquiv_apply_coe]
    exact W.orientation_one v.val
  orientation_two v := by
    simp only [Equiv.trans_apply, retainedEndEquiv_snd, retainedSlotEquiv_apply_coe]
    exact W.orientation_two v.val
  edgeLabel e := W.edgeLabel e.val
  circleLabel := Sum.elim (fun c ↦ W.circleLabel c.val) W.closedChainLabel
  isLabeling := isLabeling_def.mpr fun v ↦ by
    simp only [Equiv.trans_apply, edgeLabel_retainedEndEquiv_fst, retainedSlotEquiv_apply_coe]
    exact W.isLabeling.add_eq v.val

theorem eraseZero_ends_apply (v : {v // W.IsNonzeroVertex v}) (i : Fin 3) :
    W.eraseZero.ends (v, i) = W.retainedEndEquiv (W.retainedSlotEquiv (v, i)) := (rfl)

theorem eraseZero_ends_snd (v : {v // W.IsNonzeroVertex v}) (i : Fin 3) :
    (W.eraseZero.ends (v, i)).2 = (W.ends (v.val, i)).2 := by
  simp

theorem edgeLabel_eraseZero_ends_fst (v : {v // W.IsNonzeroVertex v}) (i : Fin 3) :
    W.edgeLabel (W.eraseZero.ends (v, i)).1.val = W.edgeLabel (W.ends (v.val, i)).1 := by
  simp

/-- An erased edge starts at the source of the first edge of its chain. -/
@[simp] theorem eraseZero_source_coe (e : W.eraseZero.Edge) :
    (W.eraseZero.source e).val = W.source e.val := by
  rw [source_def, incident_def, Equiv.symm_trans_apply, retainedEndEquiv_symm_apply_false,
    retainedSlotEquiv_symm_apply_fst_coe, source_def]

/-- An erased edge ends at the target of the last edge of its chain. -/
@[simp] theorem eraseZero_target_coe (e : W.eraseZero.Edge) :
    (W.eraseZero.target e).val = W.target (W.chainEquiv e).val := by
  rw [target_def, incident_def, Equiv.symm_trans_apply, retainedEndEquiv_symm_apply_true,
    retainedSlotEquiv_symm_apply_fst_coe, target_def]

theorem eraseZero_edgeLabel (e : {e // W.IsNonzeroVertex (W.source e)}) :
    W.eraseZero.edgeLabel e = W.edgeLabel e.val := (rfl)

theorem eraseZero_circleLabel_inl (c : {c // W.circleLabel c ≠ 0}) :
    W.eraseZero.circleLabel (Sum.inl c) = W.circleLabel c.val := (rfl)

theorem eraseZero_circleLabel_inr (c : W.ClosedChain) :
    W.eraseZero.circleLabel (Sum.inr c) = W.closedChainLabel c := (rfl)

/-- Every edge of the erased web has a nonzero label. -/
theorem eraseZero_edgeLabel_ne_zero (e : W.eraseZero.Edge) : W.eraseZero.edgeLabel e ≠ 0 :=
  IsNonzeroVertex.edgeLabel_ne_zero (d := (e.val, false))
    (by simpa only [source_def] using e.property)

/-- Every circle of the erased web has a nonzero label. -/
theorem eraseZero_circleLabel_ne_zero (c : W.eraseZero.Circle) :
    W.eraseZero.circleLabel c ≠ 0 := by
  rcases c with c | c
  · exact c.property
  · exact W.closedChainLabel_ne_zero c

/-- Every vertex of the erased web is retained by a further erasure. -/
theorem isNonzeroVertex_eraseZero (v : W.eraseZero.Vertex) : W.eraseZero.IsNonzeroVertex v :=
  fun _ ↦ W.eraseZero_edgeLabel_ne_zero _

/-! ### Webs without zero labels -/

variable {W}

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
theorem isEmpty_closedChainEdge_of_forall_edgeLabel_ne_zero (h : ∀ e, W.edgeLabel e ≠ 0) :
    IsEmpty W.ClosedChainEdge :=
  ⟨fun e ↦ e.property.2 0 (isNonzeroVertex_of_forall_edgeLabel_ne_zero h _)⟩

/-- A web without zero labels is isomorphic to its zero-label erasure. -/
def eraseZeroIso (h : ∀ e, W.edgeLabel e ≠ 0) (hc : ∀ c, W.circleLabel c ≠ 0) :
    W.eraseZero.Iso W :=
  haveI := isEmpty_closedChainEdge_of_forall_edgeLabel_ne_zero h
  haveI : IsEmpty W.ClosedChain := ⟨fun c ↦ Quotient.inductionOn c isEmptyElim⟩
  { vertex := subtypeUnivEquiv (isNonzeroVertex_of_forall_edgeLabel_ne_zero h)
    edge := subtypeUnivEquiv fun _ ↦ isNonzeroVertex_of_forall_edgeLabel_ne_zero h _
    circle := (Equiv.sumEmpty _ _).trans (subtypeUnivEquiv hc)
    map_ends := by
      rintro ⟨v, i⟩
      refine Prod.ext ?_ (W.eraseZero_ends_snd v i).symm
      exact (W.retainedEndEquiv_fst_coe_of_isNonzeroVertex (W.retainedSlotEquiv (v, i))
        (isNonzeroVertex_of_forall_edgeLabel_ne_zero h _)).symm
    edgeLabel_edge := fun _ ↦ rfl
    circleLabel_circle := by
      rintro (c | c)
      · rfl
      · exact isEmptyElim c }

@[simp] theorem eraseZeroIso_vertex_apply (h : ∀ e, W.edgeLabel e ≠ 0)
    (hc : ∀ c, W.circleLabel c ≠ 0) (v : W.eraseZero.Vertex) :
    (eraseZeroIso h hc).vertex v = v.val := (rfl)

@[simp] theorem eraseZeroIso_edge_apply (h : ∀ e, W.edgeLabel e ≠ 0)
    (hc : ∀ c, W.circleLabel c ≠ 0) (e : W.eraseZero.Edge) :
    (eraseZeroIso h hc).edge e = e.val := (rfl)

@[simp] theorem eraseZeroIso_circle_inl (h : ∀ e, W.edgeLabel e ≠ 0)
    (hc : ∀ c, W.circleLabel c ≠ 0) (c : {c // W.circleLabel c ≠ 0}) :
    (eraseZeroIso h hc).circle (Sum.inl c) = c.val := (rfl)

variable (W) in
/-- Zero-label erasure is idempotent up to isomorphism. -/
def eraseZeroEraseZeroIso : W.eraseZero.eraseZero.Iso W.eraseZero :=
  W.eraseZero.eraseZeroIso W.eraseZero_edgeLabel_ne_zero W.eraseZero_circleLabel_ne_zero

/-! ### Webs with only zero labels -/

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
theorem not_isNonzeroVertex_of_forall_edgeLabel_eq_zero (h : ∀ e, W.edgeLabel e = 0)
    (v : W.Vertex) : ¬W.IsNonzeroVertex v :=
  fun hv ↦ hv 0 (h _)

/-- A web all of whose labels are zero erases to the empty web. -/
def eraseZeroIsoEmpty (h : ∀ e, W.edgeLabel e = 0) (hc : ∀ c, W.circleLabel c = 0) :
    W.eraseZero.Iso (empty.{v} : LabeledClosedWeb Λ) :=
  haveI : IsEmpty W.eraseZero.Vertex :=
    ⟨fun v ↦ not_isNonzeroVertex_of_forall_edgeLabel_eq_zero h _ v.property⟩
  haveI : IsEmpty W.eraseZero.Edge :=
    ⟨fun e ↦ not_isNonzeroVertex_of_forall_edgeLabel_eq_zero h _ e.property⟩
  haveI : IsEmpty {c // W.circleLabel c ≠ 0} := ⟨fun c ↦ c.property (hc _)⟩
  haveI : IsEmpty W.ClosedChain :=
    ⟨fun c ↦ Quotient.inductionOn c fun e ↦ e.property.1 (h _)⟩
  { vertex := equivOfIsEmpty _ _
    edge := equivOfIsEmpty _ _
    circle := equivOfIsEmpty _ _
    map_ends := fun x ↦ isEmptyElim x.1
    edgeLabel_edge := fun e ↦ isEmptyElim e
    circleLabel_circle := fun c ↦ isEmptyElim c }

end Erasure

/-! ### Invariance under isomorphism -/

namespace Iso

section

variable [AddMonoid Λ] {W : LabeledClosedWeb.{u} Λ} {V : LabeledClosedWeb.{v} Λ} (f : W.Iso V)

/-- Isomorphisms preserve retained vertices. -/
@[simp] theorem isNonzeroVertex_vertex_iff (x : W.Vertex) :
    V.IsNonzeroVertex (f.vertex x) ↔ W.IsNonzeroVertex x := by
  simp [isNonzeroVertex_def]

@[simp] theorem smoothingSwap_vertex (x : W.Vertex) :
    V.smoothingSwap (f.vertex x) = W.smoothingSwap x := by
  have h : V.edgeLabel (V.ends (f.vertex x, 1)).1 = W.edgeLabel (W.ends (x, 1)).1 := by
    rw [ClosedWeb.Iso.map_ends_apply f.toIso, f.edgeLabel_edge]
  by_cases h0 : W.edgeLabel (W.ends (x, 1)).1 = 0
  · rw [V.smoothingSwap_of_edgeLabel_eq_zero (h.trans h0), W.smoothingSwap_of_edgeLabel_eq_zero h0]
  · rw [V.smoothingSwap_of_edgeLabel_ne_zero (h.trans_ne h0),
      W.smoothingSwap_of_edgeLabel_ne_zero h0]

theorem smoothEnd_edge (e : W.Edge) (b : Bool) :
    V.smoothEnd (f.edge e, b) = (f.edge (W.smoothEnd (e, b)).1, (W.smoothEnd (e, b)).2) := by
  obtain ⟨⟨x, i⟩, h⟩ := W.ends.surjective (e, b)
  have hV : (f.edge e, b) = V.ends (f.vertex x, i) := by
    rw [ClosedWeb.Iso.map_ends_apply, h]
  rw [hV, smoothEnd_ends, smoothingSwap_vertex, ClosedWeb.Iso.map_ends_apply, ← smoothEnd_ends, h]

theorem stepEdge_edge (b : Bool) (e : W.Edge) :
    V.stepEdge b (f.edge e) = f.edge (W.stepEdge b e) := by
  rw [stepEdge_def, stepEdge_def, smoothEnd_edge]

theorem iterate_stepEdge_edge (b : Bool) (n : ℕ) (e : W.Edge) :
    (V.stepEdge b)^[n] (f.edge e) = f.edge ((W.stepEdge b)^[n] e) :=
  ((Function.Semiconj.iterate_right (fun e ↦ (f.stepEdge_edge b e).symm) n) e).symm

end

variable [AddMonoid Λ] [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)]
  {W : LabeledClosedWeb.{u} Λ} {V : LabeledClosedWeb.{v} Λ} (f : W.Iso V)

/-- Isomorphisms transport chains through smoothed vertices. -/
theorem chainEnd_edge (b : Bool) (e : {e : W.Edge // W.IsNonzeroVertex (W.incident (e, b))}) :
    (V.chainEnd b ⟨f.edge e.val, by simpa using e.property⟩).val =
      f.edge (W.chainEnd b e).val := by
  classical
  rw [chainEnd_coe, chainEnd_coe, iterate_stepEdge_edge]
  congr 2
  exact Nat.find_congr' (by simp [iterate_stepEdge_edge])

theorem chainEquiv_symm_edge (e : {e : W.Edge // W.IsNonzeroVertex (W.target e)}) :
    (V.chainEquiv.symm ⟨f.edge e.val, by simpa using e.property⟩).val =
      f.edge (W.chainEquiv.symm e).val := by
  rw [chainEquiv_symm_apply_coe, chainEquiv_symm_apply_coe, ← f.chainEnd_edge]

/-- Transport of the ends at retained vertices along an isomorphism. -/
theorem retainedEndEquiv_edge (d : {d : W.End // W.IsNonzeroVertex (W.incident d)}) :
    V.retainedEndEquiv ⟨(f.edge d.val.1, d.val.2), by simpa using d.property⟩ =
      (⟨f.edge (W.retainedEndEquiv d).1.val, by simpa using (W.retainedEndEquiv d).1.property⟩,
        (W.retainedEndEquiv d).2) := by
  obtain ⟨⟨e, _ | _⟩, hd⟩ := d
  · rfl
  · exact Prod.ext (Subtype.ext (f.chainEquiv_symm_edge ⟨e, by rwa [target_def]⟩)) rfl

/-- An isomorphism matches the edges of closed chains. -/
def closedChainEdgeEquiv : W.ClosedChainEdge ≃ V.ClosedChainEdge :=
  f.edge.subtypeEquiv fun e ↦ by simp [iterate_stepEdge_edge]

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
@[simp] theorem closedChainEdgeEquiv_apply_coe (e : W.ClosedChainEdge) :
    (f.closedChainEdgeEquiv e).val = f.edge e.val := (rfl)

theorem closedChainSucc_closedChainEdgeEquiv (e : W.ClosedChainEdge) :
    V.closedChainSucc (f.closedChainEdgeEquiv e) = f.closedChainEdgeEquiv (W.closedChainSucc e) :=
  Subtype.ext (by simp [stepEdge_edge])

/-- The closed-chain successor of the target web is the transport of that of the source web. -/
theorem closedChainSucc_eq_permCongr :
    V.closedChainSucc = f.closedChainEdgeEquiv.permCongr W.closedChainSucc :=
  Equiv.ext fun e ↦ by
    simpa [Equiv.permCongr_apply] using
      f.closedChainSucc_closedChainEdgeEquiv (f.closedChainEdgeEquiv.symm e)

/-- An isomorphism matches the closed chains. -/
def closedChainEquiv : W.ClosedChain ≃ V.ClosedChain :=
  Quotient.congr f.closedChainEdgeEquiv fun e e' ↦ by
    rw [f.closedChainSucc_eq_permCongr]
    exact (Perm.sameCycle_permCongr _ f.closedChainEdgeEquiv).symm

@[simp] theorem closedChainEquiv_mk (e : W.ClosedChainEdge) :
    f.closedChainEquiv ⟦e⟧ = ⟦f.closedChainEdgeEquiv e⟧ := (rfl)

@[simp] theorem closedChainLabel_closedChainEquiv (c : W.ClosedChain) :
    V.closedChainLabel (f.closedChainEquiv c) = W.closedChainLabel c := by
  induction c using Quotient.ind
  simp

/-- Zero-label erasure respects isomorphisms of labelled webs. -/
def eraseZero : W.eraseZero.Iso V.eraseZero where
  vertex := f.vertex.subtypeEquiv fun x ↦ (f.isNonzeroVertex_vertex_iff x).symm
  edge := f.edge.subtypeEquiv fun e ↦ by simp
  circle := sumCongr (f.circle.subtypeEquiv fun c ↦ by simp) f.closedChainEquiv
  map_ends := by
    rintro ⟨x, i⟩
    have h : V.retainedSlotEquiv (f.vertex.subtypeEquiv
        (fun x ↦ (f.isNonzeroVertex_vertex_iff x).symm) x, i) =
        ⟨(f.edge (W.retainedSlotEquiv (x, i)).val.1, (W.retainedSlotEquiv (x, i)).val.2),
          by simpa using (W.retainedSlotEquiv (x, i)).property⟩ :=
      Subtype.ext (ClosedWeb.Iso.map_ends_apply f.toIso x.val i)
    rw [eraseZero_ends_apply, eraseZero_ends_apply, h, retainedEndEquiv_edge,
      Equiv.subtypeEquiv_apply]
  edgeLabel_edge e := f.edgeLabel_edge e.val
  circleLabel_circle := by
    rintro (c | c)
    · exact f.circleLabel_circle c.val
    · exact f.closedChainLabel_closedChainEquiv c

@[simp] theorem eraseZero_vertex_coe (x : W.eraseZero.Vertex) :
    (f.eraseZero.vertex x).val = f.vertex x.val := (rfl)

@[simp] theorem eraseZero_edge_coe (e : W.eraseZero.Edge) :
    (f.eraseZero.edge e).val = f.edge e.val := (rfl)

@[simp] theorem eraseZero_circle_inl (c : {c // W.circleLabel c ≠ 0}) :
    f.eraseZero.circle (Sum.inl c) = Sum.inl ⟨f.circle c.val, by simpa using c.property⟩ := (rfl)

@[simp] theorem eraseZero_circle_inr (c : W.ClosedChain) :
    f.eraseZero.circle (Sum.inr c) = Sum.inr (f.closedChainEquiv c) := (rfl)

end Iso

/-! ### Erasing the theta web with a zero label -/

section Theta

variable [AddMonoid Λ] {a : Λ}

theorem smoothingSwap_theta_zero (ha : a ≠ 0) (v : Bool) :
    (theta a 0).smoothingSwap v = swap 0 1 :=
  smoothingSwap_of_edgeLabel_ne_zero _ (by simpa using ha)

theorem not_isNonzeroVertex_theta_zero (v : Bool) : ¬(theta a 0).IsNonzeroVertex v :=
  fun h ↦ h 2 (by simp)

/-- In the theta web labelled `a` and `0`, passing forward through the merge takes edge one to
edge zero. -/
theorem stepEdge_theta_zero_one (ha : a ≠ 0) : (theta a 0).stepEdge true 1 = 0 := by
  have h : ((1 : Fin 3), true) = ClosedWeb.theta.ends (false, 1) := by
    simp
  rw [stepEdge_def, h, smoothEnd_ends, smoothingSwap_theta_zero ha, ClosedWeb.theta_ends_apply]
  simp

variable [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)]

/-- The closed chain formed by the two `a`-labelled edges of the theta web labelled `a`
and `0`. -/
def thetaZeroClosedChain (ha : a ≠ 0) : (theta a 0).ClosedChain :=
  ⟦⟨0, by simpa using ha, fun _ ↦ not_isNonzeroVertex_theta_zero _⟩⟧

/-- The theta web labelled `a` and `0` has exactly one closed chain. -/
theorem eq_thetaZeroClosedChain (ha : a ≠ 0) (c : (theta a 0).ClosedChain) :
    c = thetaZeroClosedChain ha := by
  induction c using Quotient.ind with | _ e
  obtain ⟨e, he, hk⟩ := e
  refine Quotient.sound ?_
  fin_cases e
  · exact Perm.SameCycle.refl _ _
  · exact ⟨1, Subtype.ext (by simp [stepEdge_theta_zero_one ha])⟩
  · exact absurd (by simp) he

@[simp] theorem closedChainLabel_thetaZeroClosedChain (ha : a ≠ 0) :
    (theta a 0).closedChainLabel (thetaZeroClosedChain ha) = a := by
  simp [thetaZeroClosedChain]

/-- Erasing the two `(a, 0, a)` vertices of the theta web labelled `a` and `0` joins its two
`a`-labelled edges into a single vertex-free circle labelled `a`. -/
def eraseZeroThetaIso (ha : a ≠ 0) : (theta a 0).eraseZero.Iso (circle.{v} a) :=
  haveI : IsEmpty (theta a 0).eraseZero.Vertex :=
    ⟨fun v ↦ not_isNonzeroVertex_theta_zero v.val v.property⟩
  haveI : IsEmpty (theta a 0).eraseZero.Edge :=
    ⟨fun e ↦ not_isNonzeroVertex_theta_zero _ e.property⟩
  { vertex := equivOfIsEmpty _ _
    edge := equivOfIsEmpty _ _
    circle := (Equiv.emptySum _ _).trans
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ thetaZeroClosedChain ha
        left_inv := fun c ↦ (eq_thetaZeroClosedChain ha c).symm
        right_inv := fun _ ↦ rfl }
    map_ends := fun x ↦ isEmptyElim x.1
    edgeLabel_edge := fun e ↦ isEmptyElim e
    circleLabel_circle := by
      rintro (c | c)
      · exact c.val.elim
      · rw [eq_thetaZeroClosedChain ha c]
        exact (closedChainLabel_thetaZeroClosedChain ha).symm }

end Theta

end TauCeti.LabeledClosedWeb
