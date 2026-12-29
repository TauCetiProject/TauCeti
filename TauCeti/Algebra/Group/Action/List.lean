/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Data.Nat.Order.Lemmas
import TauCeti.Algebra.Group.Action.SemiconjBy

/-!
# Actions of list products

Evaluation of a list product and its inverse in a monoid or group action as a right fold and a
left fold of inverse actions (`List.prod_smul`, `List.inv_prod_smul`). Scalars factor out of a
product of multiples of a single element (`List.prod_map_smul_eq_prod_map_smul_pow`).

For a family `g i` that acts on a type with a zero, nilpotence at a point is expressed by words: all
products of `t` of the `g i` kill the point.

* `TauCeti.list_prod_map_smul_smul_eq_zero`: if all words of length `t + 1` kill `x`, then all
  words of length `t` kill `g i • x`.
* `TauCeti.list_prod_map_smul_eq_zero_of_pow_smul_eq_zero`: the words in a single letter `i` are
  the powers of `g i`.
* `TauCeti.list_prod_map_smul_eq_zero_of_le_length`: if all words of length `l` kill `x`, then so do
  all words of length at least `l`.
* `TauCeti.list_prod_map_smul_smul_eq_zero_of_mul_eq_smul`: a word that kills `x` kills `a • x` if
  its letters commute with `a` up to a scalar.
* `TauCeti.exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero`: if all words of some length send
  `v ≠ 0` to zero, then some word sends `v` to a nonzero element that every `g i` sends to zero.
  Raising operators of representations use this to produce highest-weight vectors.
-/

public section

namespace List

/-- Evaluating a list product in a monoid action applies the factors from right to left. -/
theorem prod_smul {M α : Type*} [Monoid M] [MulAction M α] (l : List M) (a : α) :
    l.prod • a = l.foldr (· • ·) a := by
  induction l with
  | nil => simp
  | cons m l ih => simp [mul_smul, ih]

/-- Evaluating the inverse of a list product in a group action applies the inverse factors from
left to right. -/
theorem inv_prod_smul {G α : Type*} [Group G] [MulAction G α] (l : List G) (a : α) :
    (l.prod)⁻¹ • a = l.foldl (fun x g => g⁻¹ • x) a := by
  induction l generalizing a with
  | nil => simp
  | cons g l ih => simp [mul_inv_rev, mul_smul, ih]

/-- Scalars factor out of a product of multiples of a single element:
`∏ (aₓ • c) = (∏ aₓ) • c ^ length`. -/
theorem prod_map_smul_eq_prod_map_smul_pow {ι M R : Type*} [Monoid M] [Monoid R]
    [MulAction M R] [IsScalarTower M R R] [SMulCommClass M R R] (l : List ι) (a : ι → M) (c : R) :
    (l.map fun x ↦ a x • c).prod = (l.map a).prod • c ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [map_cons, prod_cons, ih, smul_mul_smul_comm, map_cons, prod_cons,
      length_cons, pow_succ']

end List

namespace TauCeti

variable {ι A P : Type*} [Monoid A] [Zero P] {g : ι → A} {i : ι} {x : P}

/-- If all words of length `t + 1` in the `g i`, `i ∈ S`, kill `x`, then all those of length `t`
kill `g i • x` for `i ∈ S`. -/
theorem list_prod_map_smul_smul_eq_zero [SemigroupAction A P] {S : Set ι} (hi : i ∈ S) {t : ℕ}
    (hx : ∀ w : List ι, (∀ j ∈ w, j ∈ S) → w.length = t + 1 → (w.map g).prod • x = 0)
    (v : List ι) (hv : ∀ j ∈ v, j ∈ S) (hvt : v.length = t) : (v.map g).prod • g i • x = 0 := by
  have h := hx (v ++ [i]) (by simpa [or_imp, forall_and] using ⟨hv, hi⟩) (by simp [hvt])
  simpa [mul_smul] using h

/-- If `g i ^ r` kills `x`, then so does every word of length `r` in the single letter `i`. -/
theorem list_prod_map_smul_eq_zero_of_pow_smul_eq_zero [SMul A P] {r : ℕ} (hx : g i ^ r • x = 0)
    (w : List ι) (hw : ∀ j ∈ w, j ∈ ({i} : Set ι)) (hr : w.length = r) :
    (w.map g).prod • x = 0 := by
  rw [List.eq_replicate_iff.mpr ⟨hr, hw⟩]
  simpa using hx

/-- If every word of length `l` in the `g i` kills `x`, then so does every word of length at
least `l`. -/
theorem list_prod_map_smul_eq_zero_of_le_length [SMulZeroClass A P] [IsScalarTower A A P] {l : ℕ}
    (hx : ∀ w : List ι, w.length = l → (w.map g).prod • x = 0) {w : List ι} (hw : l ≤ w.length) :
    (w.map g).prod • x = 0 := by
  rw [← w.take_append_drop (w.length - l), List.map_append, List.prod_append, ← smul_eq_mul,
    smul_assoc, hx _ (by rw [List.length_drop]; lia), smul_zero]

/-- If a word in the `g i` kills `x`, and each of its letters commutes with `a` up to a scalar, then
the word kills `a • x`. -/
theorem list_prod_map_smul_smul_eq_zero_of_mul_eq_smul (R : Type*) [Monoid R] [MulAction R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [SMulZeroClass A P] [IsScalarTower A A P] {a : A}
    {w : List ι} (ha : ∀ i ∈ w, ∃ c : R, g i * a = c • (a * g i))
    (hx : (w.map g).prod • x = 0) : (w.map g).prod • a • x = 0 := by
  have h : ∃ c : R, (w.map g).prod * a = c • (a * (w.map g).prod) := by
    clear hx
    induction w with
    | nil => exact ⟨1, by simp⟩
    | cons i w ih =>
      obtain ⟨c, hc⟩ := ih fun j hj ↦ ha j (List.mem_cons_of_mem i hj)
      obtain ⟨d, hd⟩ := ha i List.mem_cons_self
      exact ⟨c * d, mul_mul_eq_smul_of_mul_eq_smul_left hd hc⟩
  obtain ⟨c, hc⟩ := h
  rw [← smul_assoc, smul_eq_mul, hc, ← smul_mul_assoc, ← smul_eq_mul, smul_assoc, hx, smul_zero]

/-- If all words of some length in the family `x` send `v ≠ 0` to zero, then some word sends `v` to
a nonzero element that every `x i` sends to zero. The action need not fix zero. -/
theorem exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero {ι M V : Type*} [Monoid M]
    [Zero V] [MulAction M V] (x : ι → M) {v : V} (hv : v ≠ 0)
    (h : ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map x).prod • v = 0) :
    ∃ w : List ι, (w.map x).prod • v ≠ 0 ∧ ∀ i, x i • (w.map x).prod • v = 0 := by
  obtain ⟨l, hlt, hl⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (fun h0 => hv (by simpa using h0 [] rfl)) h
  push Not at hlt
  obtain ⟨w, hw, hne⟩ := hlt
  refine ⟨w, hne, fun i => ?_⟩
  simpa [mul_smul] using hl (i :: w) (by rw [List.length_cons, hw])

end TauCeti
