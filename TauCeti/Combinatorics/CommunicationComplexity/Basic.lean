/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat

/-!
# Deterministic protocols and communication complexity

Alice holds `x : X`, Bob holds `y : Y`, and they want to learn the bit `f x y`. A deterministic
protocol is a finite binary tree. Each inner node belongs to Alice or to Bob and carries a
bit-valued function of the input of that player; the protocol continues in the first subtree
after the bit `false` and in the second subtree after the bit `true`. Each leaf carries an output.
The cost of a protocol is the depth of its tree, the number of bits sent on a longest path from
the root to a leaf, also when no input follows that path. The output is the label of the leaf
reached, so both players know it and the last bit sent counts.

The communication complexity `D(f)` of `f : X → Y → Bool` is the infimum of the depths of the
protocols that compute `f`. When `X` is finite, the protocol in which Alice sends her input and
Bob sends the answer computes `f`, and then `D(f)` is the least depth of a protocol that computes
`f`. When no protocol computes `f`, the convention `sInf ∅ = 0` gives the value `D(f) = 0`, so
the statements that need the infimum to be attained assume that some protocol computes `f` or
that `X` or `Y` is finite.

## Main definitions

* `TauCeti.CommunicationComplexity.Protocol X Y Z`: deterministic protocols with inputs `X` and
  `Y` and outputs in `Z`.
* `TauCeti.CommunicationComplexity.Protocol.eval`: the output of a protocol on a pair of inputs.
* `TauCeti.CommunicationComplexity.Protocol.depth`: the cost of a protocol.
* `TauCeti.CommunicationComplexity.Protocol.swap`: the protocol in which Alice and Bob exchange
  their roles.
* `TauCeti.CommunicationComplexity.commComplexity f`: the communication complexity `D(f)`.

## Main statements

* `TauCeti.CommunicationComplexity.commComplexity_le_depth`: a protocol that computes `f` has
  depth at least `D(f)`.
* `TauCeti.CommunicationComplexity.Protocol.exists_eval_eq_and_depth_eq_commComplexity`: if some
  protocol computes `f`, then some protocol of depth exactly `D(f)` computes `f`.
* `TauCeti.CommunicationComplexity.commComplexity_le_iff`: if some protocol computes `f`, then
  `D(f) ≤ d` exactly when some protocol of depth at most `d` computes `f`.
* `TauCeti.CommunicationComplexity.commComplexity_le`: for finite `X`,
  `D(f) ≤ ⌈log₂ |X|⌉ + 1`, by the protocol in which Alice sends her input and Bob sends the
  answer; `TauCeti.CommunicationComplexity.commComplexity_le_right` is the same bound for
  finite `Y`.
* `TauCeti.CommunicationComplexity.commComplexity_le_add_one_of_card_le_two_pow`: if `X` has
  at most `2 ^ k` elements, then `D(f) ≤ k + 1`.
* `TauCeti.CommunicationComplexity.commComplexity_eq_zero_iff`: if some protocol computes `f`,
  then `D(f) = 0` exactly when `f` is constant. In particular `D(f) = 0` when `X` or `Y` is
  empty.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, p. 2 and Definition 2.1, p. 14.
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, p. 12.2.
-/

public section

namespace TauCeti.CommunicationComplexity

/-- A deterministic two-party protocol with inputs `X` (Alice) and `Y` (Bob) and outputs in
`Z`: a leaf with an output, or a node at which Alice (or Bob) sends the bit `a x` (or `b y`);
the protocol continues with the first subtree after the bit `false` and with the second after
`true`. -/
inductive Protocol (X Y Z : Type*) : Type _ where
  /-- The leaf with output `z`. -/
  | leaf (z : Z) : Protocol X Y Z
  /-- The node at which Alice sends the bit `a x` and the protocol continues with `p₀` after
  `false` and with `p₁` after `true`. -/
  | alice (a : X → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z
  /-- The node at which Bob sends the bit `b y` and the protocol continues with `p₀` after
  `false` and with `p₁` after `true`. -/
  | bob (b : Y → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z

namespace Protocol

variable {X Y Z : Type*}

/-- The output of a protocol on the inputs `x` and `y`: the label of the leaf reached. -/
def eval : Protocol X Y Z → X → Y → Z
  | leaf z, _, _ => z
  | alice a p₀ p₁, x, y => if a x then p₁.eval x y else p₀.eval x y
  | bob b p₀ p₁, x, y => if b y then p₁.eval x y else p₀.eval x y

/-- The cost of a protocol: the depth of its tree, the number of bits sent on a longest
path from the root to a leaf. -/
def depth : Protocol X Y Z → ℕ
  | leaf _ => 0
  | alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- The output of a leaf is its label. -/
@[simp]
theorem eval_leaf (z : Z) (x : X) (y : Y) : (leaf z : Protocol X Y Z).eval x y = z := by
  rw [eval]

/-- At an Alice node the protocol follows the second subtree when Alice sends `true` and the
first subtree otherwise. -/
@[simp]
theorem eval_alice (a : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (alice a p₀ p₁).eval x y = if a x then p₁.eval x y else p₀.eval x y := by
  rw [eval]

/-- At a Bob node the protocol follows the second subtree when Bob sends `true` and the first
subtree otherwise. -/
@[simp]
theorem eval_bob (b : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (bob b p₀ p₁).eval x y = if b y then p₁.eval x y else p₀.eval x y := by
  rw [eval]

/-- A leaf has depth `0`. -/
@[simp]
theorem depth_leaf (z : Z) : (leaf z : Protocol X Y Z).depth = 0 := by
  rw [depth]

/-- The depth of an Alice node is one more than the larger depth of its two subtrees. -/
@[simp]
theorem depth_alice (a : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (alice a p₀ p₁).depth = max p₀.depth p₁.depth + 1 := by
  rw [depth]

/-- The depth of a Bob node is one more than the larger depth of its two subtrees. -/
@[simp]
theorem depth_bob (b : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (bob b p₀ p₁).depth = max p₀.depth p₁.depth + 1 := by
  rw [depth]

/-- A protocol has depth `0` exactly when it is a leaf. -/
theorem depth_eq_zero_iff {p : Protocol X Y Z} : p.depth = 0 ↔ ∃ z, p = leaf z := by
  cases p <;> simp

/-- The protocol in which Alice and Bob exchange their roles: every Alice node becomes a Bob
node with the same function and the same subtrees, and every Bob node an Alice node. -/
def swap : Protocol X Y Z → Protocol Y X Z
  | leaf z => leaf z
  | alice a p₀ p₁ => bob a p₀.swap p₁.swap
  | bob b p₀ p₁ => alice b p₀.swap p₁.swap

/-- Exchanging the roles in a leaf gives the same leaf. -/
@[simp]
theorem swap_leaf (z : Z) : (leaf z : Protocol X Y Z).swap = leaf z := by
  rw [swap]

/-- Exchanging the roles turns an Alice node into a Bob node. -/
@[simp]
theorem swap_alice (a : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (alice a p₀ p₁).swap = bob a p₀.swap p₁.swap := by
  rw [swap]

/-- Exchanging the roles turns a Bob node into an Alice node. -/
@[simp]
theorem swap_bob (b : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (bob b p₀ p₁).swap = alice b p₀.swap p₁.swap := by
  rw [swap]

/-- Exchanging the roles two times gives the protocol back. -/
@[simp]
theorem swap_swap (p : Protocol X Y Z) : p.swap.swap = p := by
  induction p <;> simp_all

/-- The protocol with exchanged roles has the same output on the exchanged inputs. -/
@[simp]
theorem eval_swap (p : Protocol X Y Z) (y : Y) (x : X) : p.swap.eval y x = p.eval x y := by
  induction p <;> simp_all

/-- Exchanging the roles does not change the depth. -/
@[simp]
theorem depth_swap (p : Protocol X Y Z) : p.swap.depth = p.depth := by
  induction p <;> simp_all

/-- Let Alice encode her input `x` by the `k` bits `e x`, and let `g v` be a function of Bob's
input for each code `v`. Some protocol of depth at most `k + 1` outputs `g (e x) y` on every
pair `(x, y)`: Alice sends the `k` bits of `e x`, then Bob sends the bit `g (e x) y`. -/
theorem exists_eval_eq_and_depth_le_add_one {k : ℕ} (e : X → Fin k → Bool)
    (g : (Fin k → Bool) → Y → Bool) :
    ∃ p : Protocol X Y Bool, (∀ x y, p.eval x y = g (e x) y) ∧ p.depth ≤ k + 1 := by
  induction k with
  | zero =>
    refine ⟨bob (g Fin.elim0) (leaf false) (leaf true), fun x y => ?_, by simp⟩
    rw [Subsingleton.elim (e x) Fin.elim0]
    cases h : g Fin.elim0 y <;> simp [h]
  | succ k ih =>
    obtain ⟨p₀, hp₀, hd₀⟩ := ih (fun x => Fin.tail (e x)) fun v => g (Fin.cons false v)
    obtain ⟨p₁, hp₁, hd₁⟩ := ih (fun x => Fin.tail (e x)) fun v => g (Fin.cons true v)
    refine ⟨alice (fun x => e x 0) p₀ p₁, fun x y => ?_, ?_⟩
    · -- the first bit and the remaining bits of `e x` determine `e x`, by `Fin.cons_self_tail`
      rw [eval_alice, hp₀, hp₁, ← Fin.cons_self_tail (e x)]
      cases e x 0 <;> simp
    · rw [depth_alice, Nat.add_right_comm]
      exact Nat.add_le_add_right (max_le hd₀ hd₁) 1

end Protocol

open Protocol

variable {X Y : Type*}

/-- The deterministic communication complexity `D(f)`: the least depth of a protocol whose
output on every pair of inputs is `f x y`. When no protocol computes `f`, the value is `0`. -/
noncomputable def commComplexity (f : X → Y → Bool) : ℕ :=
  sInf {d | ∃ p : Protocol X Y Bool, (∀ x y, p.eval x y = f x y) ∧ p.depth ≤ d}

/-- A protocol that computes `f` has depth at least the communication complexity of `f`. -/
theorem commComplexity_le_depth {f : X → Y → Bool} (p : Protocol X Y Bool)
    (hp : ∀ x y, p.eval x y = f x y) : commComplexity f ≤ p.depth :=
  Nat.sInf_le ⟨p, hp, le_rfl⟩

/-- If some protocol computes `f`, then some protocol of depth exactly `D(f)` computes `f`. -/
theorem Protocol.exists_eval_eq_and_depth_eq_commComplexity {f : X → Y → Bool}
    (h : ∃ p : Protocol X Y Bool, ∀ x y, p.eval x y = f x y) :
    ∃ p : Protocol X Y Bool, (∀ x y, p.eval x y = f x y) ∧ p.depth = commComplexity f := by
  obtain ⟨p₀, hp₀⟩ := h
  obtain ⟨p, hp, hd⟩ := Nat.sInf_mem (s := {d | ∃ p : Protocol X Y Bool,
    (∀ x y, p.eval x y = f x y) ∧ p.depth ≤ d}) ⟨p₀.depth, p₀, hp₀, le_rfl⟩
  exact ⟨p, hp, le_antisymm hd (commComplexity_le_depth p hp)⟩

/-- If some protocol computes `f`, then `D(f) ≤ d` exactly when some protocol of depth at most
`d` computes `f`. -/
theorem commComplexity_le_iff {f : X → Y → Bool}
    (h : ∃ p : Protocol X Y Bool, ∀ x y, p.eval x y = f x y) {d : ℕ} :
    commComplexity f ≤ d ↔ ∃ p : Protocol X Y Bool, (∀ x y, p.eval x y = f x y) ∧ p.depth ≤ d := by
  refine ⟨fun hd => ?_, fun ⟨p, hp, hd⟩ => (commComplexity_le_depth p hp).trans hd⟩
  obtain ⟨p, hp, hpd⟩ := exists_eval_eq_and_depth_eq_commComplexity h
  exact ⟨p, hp, hpd.trans_le hd⟩

/-- The communication complexity of a constant function is `0`. -/
@[simp]
theorem commComplexity_const (b : Bool) : commComplexity (fun (_ : X) (_ : Y) => b) = 0 :=
  Nat.le_zero.1 <| commComplexity_le_depth (leaf b) fun _ _ => eval_leaf b _ _

/-- If some protocol computes `f`, then `D(f) = 0` exactly when `f` is constant. In particular
`D(f) = 0` when `X` or `Y` is empty. -/
theorem commComplexity_eq_zero_iff {f : X → Y → Bool}
    (h : ∃ p : Protocol X Y Bool, ∀ x y, p.eval x y = f x y) :
    commComplexity f = 0 ↔ ∃ b, ∀ x y, f x y = b := by
  rw [← Nat.le_zero, commComplexity_le_iff h]
  constructor
  · rintro ⟨p, hp, hd⟩
    obtain ⟨b, rfl⟩ := depth_eq_zero_iff.1 (Nat.le_zero.1 hd)
    exact ⟨b, fun x y => (hp x y).symm.trans (eval_leaf b x y)⟩
  · rintro ⟨b, hb⟩
    exact ⟨leaf b, fun x y => (hb x y).symm, (depth_leaf b).le⟩

/-- Exchanging the roles of Alice and Bob does not change the communication complexity. -/
@[simp]
theorem commComplexity_swap (f : X → Y → Bool) :
    commComplexity (Function.swap f) = commComplexity f := by
  -- `Protocol.swap` maps the protocols computing `f` onto those computing `Function.swap f`
  refine congrArg sInf (Set.ext fun d => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, hd⟩
    exact ⟨p.swap, fun x y => (eval_swap p x y).trans (hp y x), (depth_swap p).trans_le hd⟩
  · rintro ⟨p, hp, hd⟩
    exact ⟨p.swap, fun y x => (eval_swap p y x).trans (hp x y), (depth_swap p).trans_le hd⟩

/-- The trivial protocol: for finite `X`, Alice sends her input in `⌈log₂ |X|⌉` bits and Bob
sends the value, so some protocol of depth at most `⌈log₂ |X|⌉ + 1` computes `f`. -/
theorem Protocol.exists_eval_eq_and_depth_le_clog [Fintype X] (f : X → Y → Bool) :
    ∃ p : Protocol X Y Bool, (∀ x y, p.eval x y = f x y) ∧
      p.depth ≤ Nat.clog 2 (Fintype.card X) + 1 := by
  obtain ⟨e⟩ : Nonempty (X ↪ (Fin (Nat.clog 2 (Fintype.card X)) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa using Nat.le_pow_clog Nat.one_lt_two (Fintype.card X))
  obtain ⟨p, hp, hd⟩ := exists_eval_eq_and_depth_le_add_one e
    (Function.extend e f fun _ _ => false)
  exact ⟨p, fun x y => by rw [hp, e.injective.extend_apply], hd⟩

/-- For finite `X`, `D(f) ≤ ⌈log₂ |X|⌉ + 1`. The protocol that gives this bound is
`Protocol.exists_eval_eq_and_depth_le_clog`. -/
theorem commComplexity_le [Fintype X] (f : X → Y → Bool) :
    commComplexity f ≤ Nat.clog 2 (Fintype.card X) + 1 :=
  let ⟨p, hp, hd⟩ := exists_eval_eq_and_depth_le_clog f
  (commComplexity_le_depth p hp).trans hd

/-- For finite `Y`, `D(f) ≤ ⌈log₂ |Y|⌉ + 1`: Bob sends his input and Alice sends the value. -/
theorem commComplexity_le_right [Fintype Y] (f : X → Y → Bool) :
    commComplexity f ≤ Nat.clog 2 (Fintype.card Y) + 1 :=
  commComplexity_swap f ▸ commComplexity_le (Function.swap f)

/-- If `X` has at most `2 ^ k` elements, then `D(f) ≤ k + 1`: Alice sends her input in `k` bits
and Bob sends the value. For `X` the `k`-bit strings this is the bound `D(f) ≤ k + 1`. -/
theorem commComplexity_le_add_one_of_card_le_two_pow [Fintype X] (f : X → Y → Bool) {k : ℕ}
    (hX : Fintype.card X ≤ 2 ^ k) : commComplexity f ≤ k + 1 :=
  (commComplexity_le f).trans (Nat.add_le_add_right (Nat.clog_le_of_le_pow hX) 1)

end TauCeti.CommunicationComplexity
