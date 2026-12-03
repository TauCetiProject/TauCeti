/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Augmentation

/-!
# Eulerian circuits of an arrow family

An Eulerian circuit is a closed directed walk traversing every arrow exactly once. Arrows
retain their identities, so parallel arrows are distinct and loops are allowed. The in-degree
and out-degree count a loop once each. The sum of either degree function is the total number
of arrows.

An Eulerian circuit has length equal to the number of arrows, balances the degrees at every
vertex, and gives directed walks between any two vertices with positive out-degree. These are
the necessary conditions in Euler's criterion for a finite directed multigraph. The balance
proof uses the circulation associated to a closed walk, rather than counting visits again.

The conventions follow R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of
1 February 2013, Chapter 10, Theorems 10.1 and 10.2, pp. 190–192.
-/

public section

namespace TauCeti

open Finset

universe u v

variable {V : Type u} (Q : V → V → Type v)

section Degrees

variable [Fintype V] [∀ x y, Fintype (Q x y)]

/-- The number of arrows leaving `v`, counting parallel arrows separately and loops once. -/
def outDegree (v : V) : ℕ := Fintype.card (Σ w, Q v w)

/-- The number of arrows entering `v`, counting parallel arrows separately and loops once. -/
def inDegree (v : V) : ℕ := Fintype.card (Σ w, Q w v)

/-- The out-degree counts the arrows with the given source. -/
theorem outDegree_def (v : V) : outDegree Q v = Fintype.card (Σ w, Q v w) := (rfl)

/-- The in-degree counts the arrows with the given target. -/
theorem inDegree_def (v : V) : inDegree Q v = Fintype.card (Σ w, Q w v) := (rfl)

/-- The out-degree is the sum of the numbers of arrows to the individual target vertices. -/
theorem outDegree_eq_sum (v : V) : outDegree Q v = ∑ w, Fintype.card (Q v w) :=
  Fintype.card_sigma

/-- The in-degree is the sum of the numbers of arrows from the individual source vertices. -/
theorem inDegree_eq_sum (v : V) : inDegree Q v = ∑ w, Fintype.card (Q w v) :=
  Fintype.card_sigma

/-- Summing the out-degrees counts every arrow once. -/
theorem sum_outDegree : ∑ v, outDegree Q v = Fintype.card (Σ x y, Q x y) := by
  simp [outDegree_def, Fintype.card_sigma]

/-- Summing the in-degrees counts every arrow once. -/
theorem sum_inDegree : ∑ v, inDegree Q v = Fintype.card (Σ x y, Q x y) := by
  simp only [inDegree_eq_sum, Fintype.card_sigma]
  exact Finset.sum_comm

/-- A vertex has positive out-degree exactly when it is the source of an arrow. -/
theorem outDegree_pos_iff (v : V) : 0 < outDegree Q v ↔ ∃ w, Nonempty (Q v w) := by
  simp only [outDegree_def, Fintype.card_pos_iff, nonempty_sigma]

/-- A vertex has positive in-degree exactly when it is the target of an arrow. -/
theorem inDegree_pos_iff (v : V) : 0 < inDegree Q v ↔ ∃ w, Nonempty (Q w v) := by
  simp only [inDegree_def, Fintype.card_pos_iff, nonempty_sigma]

/-- Adjoining one loop at `a` increases the out-degree at `a` by one and leaves the other
out-degrees unchanged. The right summand supplies precisely the new loop. -/
theorem outDegree_add_loop [DecidableEq V] (a v : V) :
    outDegree (fun x y ↦ Q x y ⊕ PLift (x = a ∧ y = a)) v =
      outDegree Q v + if v = a then 1 else 0 := by
  simp only [outDegree_eq_sum, Fintype.card_sum, Finset.sum_add_distrib]
  congr 1
  by_cases hv : v = a
  · subst v
    simp only [true_and, ite_true]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  · simp [hv]

/-- Adjoining one loop at `a` increases the in-degree at `a` by one and leaves the other
in-degrees unchanged. The right summand supplies precisely the new loop. -/
theorem inDegree_add_loop [DecidableEq V] (a v : V) :
    inDegree (fun x y ↦ Q x y ⊕ PLift (x = a ∧ y = a)) v =
      inDegree Q v + if v = a then 1 else 0 := by
  simp only [inDegree_eq_sum, Fintype.card_sum, Finset.sum_add_distrib]
  congr 1
  by_cases hv : v = a
  · subst v
    simp only [and_true, ite_true]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  · simp [hv]

end Degrees

variable {Q}

namespace ArrowWalk

/-- A closed walk is Eulerian when its arrow list has no repetitions and contains every arrow
of the family. The length-zero walk is allowed when the family has no arrows. -/
def IsEulerianCircuit {s : V} (c : ArrowWalk Q s s) : Prop :=
  c.arrows.Nodup ∧ ∀ a : Σ x y, Q x y, a ∈ c.arrows

/-- The defining characterization of an Eulerian circuit. -/
theorem isEulerianCircuit_def {s : V} (c : ArrowWalk Q s s) :
    c.IsEulerianCircuit ↔ c.arrows.Nodup ∧ ∀ a : Σ x y, Q x y, a ∈ c.arrows :=
  Iff.rfl

variable {s : V} {c : ArrowWalk Q s s}

/-- An Eulerian circuit traverses no arrow twice. -/
@[simp]
theorem IsEulerianCircuit.nodup_arrows (h : c.IsEulerianCircuit) : c.arrows.Nodup := h.1

/-- Every arrow occurs in an Eulerian circuit. -/
@[simp]
theorem IsEulerianCircuit.mem_arrows (h : c.IsEulerianCircuit) (a : Σ x y, Q x y) :
    a ∈ c.arrows := h.2 a

/-- The length-zero walk is Eulerian exactly when the family has no arrows. -/
@[simp]
theorem isEulerianCircuit_nil_iff (s : V) :
    (nil s : ArrowWalk Q s s).IsEulerianCircuit ↔ ∀ x y, IsEmpty (Q x y) := by
  simp only [isEulerianCircuit_def, arrows_nil, List.nodup_nil, List.not_mem_nil,
    true_and]
  exact ⟨fun h x y ↦ ⟨fun e ↦ h ⟨x, y, e⟩⟩, fun h ⟨x, y, e⟩ ↦ (h x y).false e⟩

/-- A walk consisting of one loop is Eulerian exactly when it is the only arrow. -/
@[simp]
theorem isEulerianCircuit_loop_iff (e : Q s s) :
    ((nil s).cons e).IsEulerianCircuit ↔ ∀ a : Σ x y, Q x y, a = ⟨s, s, e⟩ := by
  simp [isEulerianCircuit_def]

/-- Moving the initial segment of a closed walk to the end preserves being Eulerian. -/
theorem isEulerianCircuit_comp_comm {t : V} (p : ArrowWalk Q s t) (q : ArrowWalk Q t s) :
    (p.comp q).IsEulerianCircuit ↔ (q.comp p).IsEulerianCircuit := by
  simp only [isEulerianCircuit_def, arrows_comp]
  exact ⟨fun ⟨hn, hm⟩ ↦ ⟨List.nodup_append_comm.1 hn,
    fun a ↦ List.mem_append.2 (List.mem_append.1 (hm a)).symm⟩,
    fun ⟨hn, hm⟩ ↦ ⟨List.nodup_append_comm.1 hn,
      fun a ↦ List.mem_append.2 (List.mem_append.1 (hm a)).symm⟩⟩

/-- Weighting an Eulerian circuit by `q` assigns `q` to every arrow. -/
@[simp]
theorem IsEulerianCircuit.walkAssignment_eq {K : Type*} [AddMonoid K]
    (h : c.IsEulerianCircuit) (q : K) : walkAssignment c q = fun _ _ _ ↦ q := by
  funext x y e
  exact walkAssignment_eq_of_mem h.nodup_arrows q (h.mem_arrows ⟨x, y, e⟩)

/-- An Eulerian circuit gives a directed walk from the source of any arrow to the source of
any other arrow. Isolated vertices need not be visited. -/
theorem IsEulerianCircuit.nonempty_arrowWalk (h : c.IsEulerianCircuit)
    {x x' y y' : V} (e : Q x x') (f : Q y y') : Nonempty (ArrowWalk Q x y) := by
  obtain ⟨_, p, _⟩ := exists_eq_comp_cons_comp_of_mem_arrows (h.mem_arrows ⟨x, x', e⟩)
  obtain ⟨q, _, _⟩ := exists_eq_comp_cons_comp_of_mem_arrows (h.mem_arrows ⟨y, y', f⟩)
  exact ⟨(((nil x).cons e).comp p).comp q⟩

section Enumeration

variable [Fintype (Σ x y, Q x y)]

/-- The Eulerian circuit condition is decidable for a finite family with decidable arrow
equality. -/
instance [DecidableEq (Σ x y, Q x y)] (c : ArrowWalk Q s s) :
    Decidable c.IsEulerianCircuit :=
  decidable_of_iff _ (isEulerianCircuit_def c).symm

/-- The arrows of an Eulerian circuit enumerate the total arrow type, in some order. -/
theorem isEulerianCircuit_iff_perm (c : ArrowWalk Q s s) :
    c.IsEulerianCircuit ↔ c.arrows.Perm (univ : Finset (Σ x y, Q x y)).toList := by
  classical
  constructor
  · intro h
    exact (List.perm_ext_iff_of_nodup h.nodup_arrows (nodup_toList _)).2
      fun a ↦ by simp [h.mem_arrows a]
  · intro h
    exact ⟨h.nodup_iff.2 (nodup_toList _), fun a ↦ h.mem_iff.2 (by simp)⟩

/-- The length of an Eulerian circuit is the total number of arrows. -/
theorem IsEulerianCircuit.length_eq_card (h : c.IsEulerianCircuit) :
    c.length = Fintype.card (Σ x y, Q x y) := by
  simpa using ((isEulerianCircuit_iff_perm c).1 h).length_eq

end Enumeration

section Finite

variable [Fintype V] [∀ x y, Fintype (Q x y)]

/-- An Eulerian circuit forces the in-degree and out-degree of every vertex to agree. -/
theorem IsEulerianCircuit.inDegree_eq_outDegree (h : c.IsEulerianCircuit) (v : V) :
    inDegree Q v = outDegree Q v := by
  classical
  have he := excessAt_walkAssignment c (1 : ℤ) v
  rw [h.walkAssignment_eq] at he
  simpa [excessAt_def, inDegree_eq_sum, outDegree_eq_sum, ← Nat.cast_sum,
    sub_eq_zero] using he

/-- Any two vertices of positive out-degree are joined by a directed walk along an Eulerian
circuit. This is stronger than the zigzag connectivity required by Euler's criterion. -/
theorem IsEulerianCircuit.nonempty_arrowWalk_of_outDegree_pos (h : c.IsEulerianCircuit)
    {x y : V} (hx : 0 < outDegree Q x) (hy : 0 < outDegree Q y) :
    Nonempty (ArrowWalk Q x y) := by
  obtain ⟨x', ⟨e⟩⟩ := (outDegree_pos_iff Q x).1 hx
  obtain ⟨y', ⟨f⟩⟩ := (outDegree_pos_iff Q y).1 hy
  exact h.nonempty_arrowWalk e f

end Finite

end ArrowWalk

end TauCeti
