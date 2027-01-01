/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.FreeGroup.Orbit
public import TauCeti.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# Free group elements sorted by the first letter of their reduced word

For a letter `w : α × Bool`, Mathlib's `FreeGroup.startsWith w` is the set of elements of
`FreeGroup α` whose reduced word begins with `w`. Write `w⁻¹ = (w.1, !w.2)` for the inverse letter.
Mathlib proves that the sets `startsWith w` for distinct letters are disjoint
(`FreeGroup.startsWith.disjoint_iff_ne`). This file proves that they cover the nontrivial elements
of the free group, so that together with `{1}` they partition it, and the cancellation identity

```text
FreeGroup α = startsWith w ⊔ mk [w] • startsWith w⁻¹.
```

That is, left multiplication by `w` maps the elements starting with `w⁻¹` bijectively onto the
elements that do not start with `w`: it cancels the leading `w⁻¹`, and the next letter of a reduced
word cannot be `w`.

For the free group on two generators `a = of 0` and `b = of 1`, these results give the four
pairwise disjoint sets `W(a)`, `W(a⁻¹)`, `W(b)`, `W(b⁻¹)` of reduced words by first letter, with

```text
F₂ = {1} ⊔ W(a) ⊔ W(a⁻¹) ⊔ W(b) ⊔ W(b⁻¹),
F₂ = W(a) ⊔ a • W(a⁻¹) = W(b) ⊔ b • W(b⁻¹).
```

These are the combinatorial input to the paradoxical decomposition of the free group of rank two
for its left regular action, and hence to its nonamenability.

Finally, the file splits off the leading power of a generator `b`: every element factors as
`b ^ k * g'` with `g'` beginning with neither `b` nor `b⁻¹`, and when `g` does not begin with the
inverse of the letter `b ^ sign k`, nothing cancels in `b ^ k * g`. In particular nothing cancels
in a product of powers of two distinct generators.

## Main results

* `FreeGroup.mem_startsWith_iff_exists_toWord_eq_cons`: membership in `startsWith w` means the
  reduced word is `w :: l` for some `l`.
* `FreeGroup.mem_startsWith_iff_norm_inv_mul_lt`: `g` starts with `w` exactly when `w⁻¹ * g` is
  shorter than `g`.
* `FreeGroup.eq_of_norm_mk_singleton_mul_lt`: a vertex of the Cayley tree has at most one neighbour
  closer to `1`.
* `MonoidHom.apply_mem_startsWith_iff`: a homomorphism preserving the word length and sending the
  letter `w` to the letter `w'` matches `startsWith w` with `startsWith w'`.
* `FreeGroup.iUnion_startsWith`: the sets `startsWith w` cover exactly the nontrivial elements.
* `FreeGroup.card_filter_head?_toWord_eq`: exactly one letter has its inverse at the start of a
  nontrivial element, and none for `1`.
* `FreeGroup.sum_apply_norm_mk_singleton_mul`, `FreeGroup.sum_apply_norm_mul_mk_singleton`: of the
  `2 |α|` neighbours of `g ≠ 1` one is shorter by one and the others longer by one, summed against
  any function of the word length.
* `FreeGroup.sum_inv_pow_norm_mk_singleton_mul`,
  `FreeGroup.sum_inv_pow_norm_mul_mk_singleton`: away from `1`, the radial function
  `x ↦ t^(-|x|)` is an eigenfunction of the sum over neighbours, with eigenvalue
  `t + (2 |α| - 1) / t`.
* `FreeGroup.sum_inv_pow_norm_mk_singleton_mul_le`,
  `FreeGroup.sum_inv_pow_norm_mul_mk_singleton_le`: for `t ≥ 1` this function is superharmonic at
  every point, `1` included, for the same eigenvalue.
* `FreeGroup.mk_singleton_mul_mem_startsWith_iff`: `w * g` starts with `w` exactly when `g` does
  not start with `w⁻¹`.
* `FreeGroup.mk_singleton_smul_startsWith`: `w • startsWith w⁻¹` is the complement of
  `startsWith w`.
* `FreeGroup.isCompl_startsWith_of_smul`, `FreeGroup.isCompl_startsWith_inv_of_smul`: the
  decompositions `FreeGroup α = W(a) ⊔ a • W(a⁻¹) = W(a⁻¹) ⊔ a⁻¹ • W(a)` for a generator `a`.
* `FreeGroup.mul_mem_startsWith_of_not_invRev_prefix`: `u * v` keeps the first letter of `u`
  when the reduced word of `u` does not cancel completely against `v`.
* `FreeGroup.mul_mk_singleton_mem_startsWith_iff`: two adjacent nontrivial elements of the Cayley
  tree have the same first letter.
* `FreeGroup.toWord_of_zpow_mul`: if `g` does not begin with the inverse of the letter
  `b ^ sign k`, the reduced word of `b ^ k * g` is `|k|` copies of that letter followed by the
  reduced word of `g`.
* `FreeGroup.exists_eq_of_zpow_mul`: every element is `b ^ k * g'` with `g'` beginning with
  neither `b` nor `b⁻¹`.
* `FreeGroup.norm_of_zpow_mul_of_zpow`: nothing cancels in a product of powers of two distinct
  generators.

## References

* A. Garrido, *An introduction to amenable groups*, Proposition 1.5.
* G. Tomkowicz, S. Wagon, *The Banach–Tarski Paradox*, Theorem 1.2.
-/

public section

open Pointwise

namespace FreeGroup

variable {α : Type*}

variable [DecidableEq α]

section Prefix

/-- An element starts with the letter `w` exactly when `w` is the head of its reduced word. -/
theorem mem_startsWith_iff_head?_eq {w : α × Bool} {g : FreeGroup α} :
    g ∈ startsWith w ↔ g.toWord.head? = some w := by
  rw [List.head?_eq_getElem?, startsWith, Set.mem_ofPred_eq]

/-- An element starts with the letter `w` exactly when its reduced word is `w :: l` for some
`l`. -/
theorem mem_startsWith_iff_exists_toWord_eq_cons {w : α × Bool} {g : FreeGroup α} :
    g ∈ startsWith w ↔ ∃ l, g.toWord = w :: l := by
  rw [mem_startsWith_iff_head?_eq, List.head?_eq_some_iff]

/-- The element represented by a reduced word `w :: l` starts with `w`. -/
theorem mk_cons_mem_startsWith {w : α × Bool} {l : List (α × Bool)} (h : IsReduced (w :: l)) :
    mk (w :: l) ∈ startsWith w :=
  mem_startsWith_iff_exists_toWord_eq_cons.2 ⟨l, by rw [toWord_mk, h.reduce_eq]⟩

/-- A generator starts with itself. -/
@[simp]
theorem of_mem_startsWith (a : α) : of a ∈ startsWith (a, true) := by
  rw [of]
  exact mk_cons_mem_startsWith .singleton

/-- The inverse of a generator starts with the inverse letter. -/
@[simp]
theorem inv_of_mem_startsWith (a : α) : (of a)⁻¹ ∈ startsWith (a, false) := by
  rw [of, inv_mk_singleton]
  exact mk_cons_mem_startsWith .singleton

/-- An element starts with the letter `w` exactly when multiplying it on the left by `w⁻¹` shortens
its reduced word. -/
theorem mem_startsWith_iff_norm_inv_mul_lt {w : α × Bool} {g : FreeGroup α} :
    g ∈ startsWith w ↔ norm ((mk [w])⁻¹ * g) < norm g := by
  rw [inv_mk_singleton, norm_mk_singleton_mul, mem_startsWith_iff_head?_eq]
  simp only [Bool.not_not]
  split_ifs with h
  · have : 0 < norm g := by
      rw [norm, List.length_pos_iff]
      rintro h0
      simp [h0] at h
    simp only [h, true_iff]
    omega
  · simp [h]

/-- A vertex of the Cayley tree has at most one neighbour closer to `1`: at most one letter `x`
shortens `g` when multiplied on the left, the inverse of the first letter of `g`. -/
theorem eq_of_norm_mk_singleton_mul_lt {x y : α × Bool} {g : FreeGroup α}
    (hx : norm (mk [x] * g) < norm g) (hy : norm (mk [y] * g) < norm g) : x = y := by
  have h (z : α × Bool) (hz : norm (mk [z] * g) < norm g) : g ∈ startsWith (z.1, !z.2) :=
    mem_startsWith_iff_norm_inv_mul_lt.2 (by simpa only [inv_mk_singleton, Bool.not_not] using hz)
  have hxy := mem_startsWith_iff_head?_eq.1 (h x hx)
  rw [mem_startsWith_iff_head?_eq.1 (h y hy), Option.some_inj] at hxy
  simpa [Prod.ext_iff] using hxy.symm

/-- **First letters under length-preserving homomorphisms.** Let `f` be a homomorphism of free
groups that preserves the word length and sends the letter `w` to the letter `w'`. Then the reduced
word of `f g` begins with `w'` exactly when that of `g` begins with `w`. -/
theorem _root_.MonoidHom.apply_mem_startsWith_iff {β : Type*} [DecidableEq β]
    (f : FreeGroup α →* FreeGroup β) (hf : ∀ g, norm (f g) = norm g) {w : α × Bool}
    {w' : β × Bool} (hw : f (mk [w]) = mk [w']) {g : FreeGroup α} :
    f g ∈ startsWith w' ↔ g ∈ startsWith w := by
  rw [mem_startsWith_iff_norm_inv_mul_lt, mem_startsWith_iff_norm_inv_mul_lt, ← hw,
    ← _root_.map_inv, ← _root_.map_mul, hf, hf]

end Prefix

section Partition

/-- A nontrivial element starts with the first letter of its reduced word. -/
theorem exists_mem_startsWith_of_ne_one {g : FreeGroup α} (hg : g ≠ 1) :
    ∃ w, g ∈ startsWith w := by
  obtain ⟨w, l, hl⟩ := List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.1 hg)
  exact ⟨w, mem_startsWith_iff_exists_toWord_eq_cons.2 ⟨l, hl⟩⟩

/-- The sets `startsWith w` cover exactly the nontrivial elements of the free group. -/
theorem iUnion_startsWith : ⋃ w : α × Bool, startsWith w = {1}ᶜ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_compl_singleton_iff]
  exact ⟨fun ⟨w, hw⟩ => startsWith.ne_one g hw, exists_mem_startsWith_of_ne_one⟩

open Finset in
/-- **Exactly one letter cancels.** The reduced word of a nontrivial `g` starts with the inverse
`(x.1, !x.2)` of exactly one letter `x`, and that of `1` with none. -/
theorem card_filter_head?_toWord_eq [Fintype α] (g : FreeGroup α) :
    #{x : α × Bool | g.toWord.head? = some (x.1, !x.2)} = if g = 1 then 0 else 1 := by
  split_ifs with hg
  · subst hg
    simp
  · obtain ⟨w, hw⟩ := exists_mem_startsWith_of_ne_one hg
    refine card_eq_one.2 ⟨(w.1, !w.2), ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ← mem_startsWith_iff_head?_eq]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa [hx] using hw⟩
    have h := not_imp_comm.1 startsWith.disjoint_iff_ne.2 (Set.not_disjoint_iff.2 ⟨g, hx, hw⟩)
    simp [← h]

open Finset in
/-- **Word lengths of the neighbours, multiplying on the left.** Of the `2 |α|` neighbours
`mk [x] * g` of `g` in the Cayley tree, for `g ≠ 1` exactly one is shorter than `g` by one and the
other `2 |α| - 1` are longer by one, while all `2 |α|` neighbours of `1` have length one. So the sum
of any function of the word length over the neighbours is determined by `norm g` and whether
`g = 1`. -/
theorem sum_apply_norm_mk_singleton_mul [Fintype α] {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (g : FreeGroup α) :
    ∑ x : α × Bool, f (norm (mk [x] * g)) =
      if g = 1 then (2 * Fintype.card α) • f 1
      else f (norm g - 1) + (2 * Fintype.card α - 1) • f (norm g + 1) := by
  simp_rw [norm_mk_singleton_mul, apply_ite f]
  rw [Finset.sum_ite, sum_const, sum_const, card_filter_head?_toWord_eq]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (α × Bool)))
    (fun x ↦ g.toWord.head? = some (x.1, !x.2))
  rw [card_filter_head?_toWord_eq, card_univ, Fintype.card_prod, Fintype.card_bool] at h
  split_ifs at h ⊢ with hg
  · subst hg
    rw [zero_nsmul, zero_add, norm_one]
    congr 1
    omega
  · rw [one_nsmul]
    congr 2
    omega

open Finset in
/-- **Word lengths of the neighbours, multiplying on the right.** Of the `2 |α|` neighbours
`g * mk [x]` of `g`, for `g ≠ 1` exactly one is shorter than `g` by one and the other `2 |α| - 1`
are longer by one, while all `2 |α|` neighbours of `1` have length one. This is the step of the
random walk on the free group that multiplies its position on the right by a uniform letter. -/
theorem sum_apply_norm_mul_mk_singleton [Fintype α] {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (g : FreeGroup α) :
    ∑ x : α × Bool, f (norm (g * mk [x])) =
      if g = 1 then (2 * Fintype.card α) • f 1
      else f (norm g - 1) + (2 * Fintype.card α - 1) • f (norm g + 1) := by
  have key (x : α × Bool) : norm (g * mk [x]) = norm (mk [(x.1, !x.2)] * g⁻¹) := by
    rw [← norm_inv_eq, mul_inv_rev, inv_mk_singleton]
  simp_rw [key]
  rw [Fintype.sum_equiv (.prodCongr (.refl α) Equiv.boolNot)
    (fun x ↦ f (norm (mk [(x.1, !x.2)] * g⁻¹))) (fun x ↦ f (norm (mk [x] * g⁻¹)))
    fun _ ↦ by simp [Prod.map_apply', Equiv.boolNot_apply], sum_apply_norm_mk_singleton_mul]
  simp only [inv_eq_one, norm_inv_eq]

/-- **Radial eigenfunctions of the Cayley tree.** For `t ≠ 0`, summing `x ↦ t^(-|x|)` over the
`2 |α|` neighbours `mk [x] * g` of `g ≠ 1` multiplies its value at `g` by
`t + (2 |α| - 1) / t`: one neighbour is shorter and `2 |α| - 1` are longer. At `g = 1` the sum is
`2 |α| / t`. -/
theorem sum_inv_pow_norm_mk_singleton_mul [Fintype α] {K : Type*} [Field K] {t : K} (ht : t ≠ 0)
    (g : FreeGroup α) :
    ∑ x : α × Bool, t⁻¹ ^ norm (mk [x] * g) =
      if g = 1 then 2 * Fintype.card α / t
      else (t + (2 * Fintype.card α - 1) / t) * t⁻¹ ^ norm g := by
  rw [sum_apply_norm_mk_singleton_mul (fun n ↦ t⁻¹ ^ n)]
  split_ifs with hg
  · simp [div_eq_mul_inv]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt norm_eq_zero.1 hg)
  have hk : 1 ≤ 2 * Fintype.card α := by
    have : Nonempty α := not_isEmpty_iff.1 fun (_ : IsEmpty α) ↦ hg (Subsingleton.elim g 1)
    have := Fintype.card_pos (α := α)
    omega
  rw [hn, Nat.succ_eq_add_one, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast [Nat.cast_sub hk]
  rw [add_mul, div_eq_mul_inv, mul_assoc _ t⁻¹, ← pow_succ', pow_succ' t⁻¹ n,
    mul_inv_cancel_left₀ ht]

/-- **Radial eigenfunctions of the Cayley tree, multiplying on the right.** The version of
`FreeGroup.sum_inv_pow_norm_mk_singleton_mul` for the neighbours `g * mk [x]` of `g`. -/
theorem sum_inv_pow_norm_mul_mk_singleton [Fintype α] {K : Type*} [Field K] {t : K} (ht : t ≠ 0)
    (g : FreeGroup α) :
    ∑ x : α × Bool, t⁻¹ ^ norm (g * mk [x]) =
      if g = 1 then 2 * Fintype.card α / t
      else (t + (2 * Fintype.card α - 1) / t) * t⁻¹ ^ norm g := by
  rw [← sum_inv_pow_norm_mk_singleton_mul ht, sum_apply_norm_mul_mk_singleton (fun n ↦ t⁻¹ ^ n),
    sum_apply_norm_mk_singleton_mul (fun n ↦ t⁻¹ ^ n)]

/-- **Radial superharmonic functions of the Cayley tree.** For `t ≥ 1`, summing `x ↦ t^(-|x|)` over
the neighbours `mk [x] * g` of any `g` gives at most `t + (2 |α| - 1) / t` times its value at `g`.
Away from `g = 1` this is an equality, `FreeGroup.sum_inv_pow_norm_mk_singleton_mul`. -/
theorem sum_inv_pow_norm_mk_singleton_mul_le [Fintype α] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : K} (ht : 1 ≤ t) (g : FreeGroup α) :
    ∑ x : α × Bool, t⁻¹ ^ norm (mk [x] * g) ≤
      (t + (2 * Fintype.card α - 1) / t) * t⁻¹ ^ norm g := by
  rw [sum_inv_pow_norm_mk_singleton_mul (zero_lt_one.trans_le ht).ne']
  split_ifs with hg
  · have : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht).trans ht
    rw [hg, norm_one, pow_zero, mul_one, sub_div, one_div, add_sub_left_comm]
    exact le_add_of_nonneg_right (sub_nonneg.2 this)
  · exact le_rfl

/-- **Radial superharmonic functions of the Cayley tree, multiplying on the right.** The version of
`FreeGroup.sum_inv_pow_norm_mk_singleton_mul_le` for the neighbours `g * mk [x]` of `g`. -/
theorem sum_inv_pow_norm_mul_mk_singleton_le [Fintype α] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : K} (ht : 1 ≤ t) (g : FreeGroup α) :
    ∑ x : α × Bool, t⁻¹ ^ norm (g * mk [x]) ≤
      (t + (2 * Fintype.card α - 1) / t) * t⁻¹ ^ norm g := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  rw [sum_inv_pow_norm_mul_mk_singleton ht0, ← sum_inv_pow_norm_mk_singleton_mul ht0]
  exact sum_inv_pow_norm_mk_singleton_mul_le ht g

end Partition

section Cancellation

/-- Left multiplication by the letter `w` cancels the leading inverse letter `w⁻¹`. -/
theorem toWord_mk_singleton_mul_of_mem_startsWith {w : α × Bool} {g : FreeGroup α}
    (hg : g ∈ startsWith (w.1, !w.2)) : (mk [w] * g).toWord = g.toWord.tail := by
  obtain ⟨a, b⟩ := w
  rw [mem_startsWith_iff_head?_eq] at hg
  simp [toWord_mk_mul_eq, hg]

/-- The product `w * g` starts with the letter `w` exactly when `g` does not start with the
inverse letter `w⁻¹`. -/
@[simp]
theorem mk_singleton_mul_mem_startsWith_iff {w : α × Bool} {g : FreeGroup α} :
    mk [w] * g ∈ startsWith w ↔ g ∉ startsWith (w.1, !w.2) := by
  refine ⟨fun h hg => ?_, startsWith_mk_mul g⟩
  obtain ⟨l, hl⟩ := mem_startsWith_iff_exists_toWord_eq_cons.1 hg
  obtain ⟨l', hl'⟩ := mem_startsWith_iff_exists_toWord_eq_cons.1 h
  rw [toWord_mk_singleton_mul_of_mem_startsWith hg, hl, List.tail_cons] at hl'
  have hred : IsReduced ((w.1, !w.2) :: w :: l') := hl' ▸ hl ▸ isReduced_toWord
  simpa using (isReduced_cons_cons.1 hred).1 rfl

/-- Left multiplication by the letter `w` maps the elements starting with `w⁻¹` onto the elements
not starting with `w`. -/
@[simp]
theorem mk_singleton_smul_startsWith (w : α × Bool) :
    mk [w] • startsWith (w.1, !w.2) = (startsWith w)ᶜ := by
  ext g
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_mk_singleton, smul_eq_mul,
    mk_singleton_mul_mem_startsWith_iff, Bool.not_not, Set.mem_compl_iff]

/-- The free group is the disjoint union of `startsWith w` and `w • startsWith w⁻¹`. -/
theorem isCompl_startsWith_mk_singleton_smul (w : α × Bool) :
    IsCompl (startsWith w) (mk [w] • startsWith (w.1, !w.2)) := by
  rw [mk_singleton_smul_startsWith]
  exact isCompl_compl

/-- For a generator `a`, the free group is the disjoint union of `W(a)` and `a • W(a⁻¹)`, where
`W(c)` is the set of elements whose reduced word starts with `c`. -/
theorem isCompl_startsWith_of_smul (a : α) :
    IsCompl (startsWith (a, true)) (of a • startsWith (a, false)) := by
  rw [of]
  exact isCompl_startsWith_mk_singleton_smul (a, true)

/-- For a generator `a`, the free group is the disjoint union of `W(a⁻¹)` and `a⁻¹ • W(a)`, where
`W(c)` is the set of elements whose reduced word starts with `c`. -/
theorem isCompl_startsWith_inv_of_smul (a : α) :
    IsCompl (startsWith (a, false)) ((of a)⁻¹ • startsWith (a, true)) := by
  rw [of, inv_mk_singleton]
  exact isCompl_startsWith_mk_singleton_smul (a, false)

/-- If `u` starts with the letter `w` and the reduced word of `u` does not cancel completely
against `v`, then `u * v` still starts with `w`. -/
theorem mul_mem_startsWith_of_not_invRev_prefix {w : α × Bool} {u v : FreeGroup α}
    (hu : u ∈ startsWith w) (h : ¬invRev u.toWord <+: v.toWord) : u * v ∈ startsWith w := by
  have hhead := head?_toWord_mk_mul isReduced_toWord h
  rw [mk_toWord] at hhead
  rwa [mem_startsWith_iff_head?_eq, hhead, ← mem_startsWith_iff_head?_eq]

/-- **A step between nontrivial elements keeps the first letter.** If `g` and its neighbour
`g * mk [x]` in the Cayley tree are both nontrivial, then their reduced words begin with the same
letter. -/
theorem mul_mk_singleton_mem_startsWith_iff {w x : α × Bool} {g : FreeGroup α} (hg : g ≠ 1)
    (hgx : g * mk [x] ≠ 1) : g * mk [x] ∈ startsWith w ↔ g ∈ startsWith w := by
  have key {y : α × Bool} {h : FreeGroup α} (hh : h ≠ 1) (hhy : h * mk [y] ≠ 1)
      (hw : h ∈ startsWith w) : h * mk [y] ∈ startsWith w := by
    refine mul_mem_startsWith_of_not_invRev_prefix hw fun hpre ↦ hhy ?_
    -- Only a word of length one can cancel against a letter, and the product is then `1`.
    rw [toWord_mk_singleton, ← toWord_inv] at hpre
    have hlen : 0 < h⁻¹.toWord.length :=
      List.length_pos_iff.2 (mt toWord_eq_nil_iff.1 (inv_ne_one.2 hh))
    rw [← hpre.eq_of_length_le hlen, mk_toWord, mul_inv_cancel]
  refine ⟨fun h ↦ ?_, key hg hgx⟩
  have hback : g * mk [x] * mk [(x.1, !x.2)] = g := by
    rw [← inv_mk_singleton, mul_inv_cancel_right]
  exact hback ▸ key hgx (by rwa [hback]) h

end Cancellation

section LeadingPower

variable {b : α} {k : ℤ} {g : FreeGroup α}

/-- If the reduced word of `g` does not begin with the inverse of the letter `b ^ sign k`, nothing
cancels in `b ^ k * g`: its reduced word is `|k|` copies of that letter followed by the reduced word
of `g`. -/
theorem toWord_of_zpow_mul (hg : g ∉ startsWith (b, !decide (0 ≤ k))) :
    (of b ^ k * g).toWord = List.replicate k.natAbs (b, decide (0 ≤ k)) ++ g.toWord := by
  rw [toWord_mul, toWord_of_zpow]
  refine IsReduced.reduce_eq
    (List.isChain_append.2 ⟨isReduced_replicate _ _, isReduced_toWord, ?_⟩)
  intro x hx y hy hxy
  obtain rfl := List.eq_of_mem_replicate (List.mem_of_mem_getLast? hx)
  obtain ⟨y₁, y₂⟩ := y
  dsimp only at hxy ⊢
  subst hxy
  by_contra hne
  refine hg (mem_startsWith_iff_head?_eq.2 ?_)
  rw [Option.mem_def.1 hy]
  cases y₂ <;> simp_all

/-- Under the hypothesis of `toWord_of_zpow_mul`, the word length of `b ^ k * g` is `|k|` plus the
word length of `g`. -/
theorem norm_of_zpow_mul (hg : g ∉ startsWith (b, !decide (0 ≤ k))) :
    norm (of b ^ k * g) = k.natAbs + norm g := by
  simp [norm, toWord_of_zpow_mul hg]

/-- A nontrivial power `b ^ k` times an element not beginning with the inverse of the letter
`b ^ sign k` begins with that letter. -/
theorem of_zpow_mul_mem_startsWith (hk : k ≠ 0) (hg : g ∉ startsWith (b, !decide (0 ≤ k))) :
    of b ^ k * g ∈ startsWith (b, decide (0 ≤ k)) := by
  simp [mem_startsWith_iff_head?_eq, toWord_of_zpow_mul hg, List.head?_replicate, hk]

variable (b) in
/-- Every element of a free group factors as `b ^ k * g'` with `g'` beginning with neither `b` nor
`b⁻¹`: `b ^ k` is the leading power of `b` in its reduced word. -/
theorem exists_eq_of_zpow_mul (g : FreeGroup α) :
    ∃ (k : ℤ) (g' : FreeGroup α), (∀ s, g' ∉ startsWith (b, s)) ∧ g = of b ^ k * g' := by
  suffices h : ∀ l : List (α × Bool), IsReduced l →
      ∃ (k : ℤ) (g' : FreeGroup α), (∀ s, g' ∉ startsWith (b, s)) ∧ mk l = of b ^ k * g' by
    obtain ⟨k, g', hg', h⟩ := h g.toWord isReduced_toWord
    exact ⟨k, g', hg', by rwa [mk_toWord] at h⟩
  intro l hl
  induction l with
  | nil => exact ⟨0, 1, fun s h => startsWith.ne_one _ h rfl, by rw [zpow_zero, one_mul, one_eq_mk]⟩
  | cons c l ih =>
    by_cases hc : c.1 = b
    · obtain ⟨k, g', hg', hl'⟩ := ih (hl.infix (List.suffix_cons c l).isInfix)
      obtain ⟨_, s⟩ := c
      dsimp only at hc
      subst hc
      rw [← List.singleton_append, ← mul_mk, hl', ← mul_assoc]
      cases s
      · refine ⟨-1 + k, g', hg', ?_⟩
        rw [zpow_add, zpow_neg_one, of, inv_mk_singleton]
        rfl
      · exact ⟨1 + k, g', hg', by rw [zpow_add, zpow_one, of]⟩
    · refine ⟨0, mk (c :: l), fun s hs => hc ?_, by simp⟩
      rw [mem_startsWith_iff_head?_eq, toWord_mk, hl.reduce_eq, List.head?_cons,
        Option.some_inj] at hs
      rw [hs]

/-- A power of the generator `a` does not begin with a letter of another generator `b`. -/
theorem of_zpow_notMem_startsWith {a : α} (hab : a ≠ b) (k : ℤ) (s : Bool) :
    of a ^ k ∉ startsWith (b, s) := by
  rw [mem_startsWith_iff_head?_eq, toWord_of_zpow, List.head?_replicate]
  split_ifs <;> simp [hab]

/-- In a product of powers of two distinct generators nothing cancels: the word length of
`a ^ k * b ^ l` is `|k| + |l|`. -/
theorem norm_of_zpow_mul_of_zpow {a : α} (hab : a ≠ b) (k l : ℤ) :
    norm (of a ^ k * of b ^ l) = k.natAbs + l.natAbs := by
  rw [norm_of_zpow_mul (of_zpow_notMem_startsWith hab.symm _ _), norm_of_zpow]

end LeadingPower

end FreeGroup
