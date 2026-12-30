/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.Data.List.Infix
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Cyclic reduction and word length in a free group

These lemmas characterize cyclic reduction of words and powers, relate cyclic reduction to the
identity and word length, and control prefixes of reduced words of powers.

Words in which no generator occurs with both signs—in particular words of constant sign—are
cyclically reduced (`FreeGroup.isCyclicallyReduced_of_forall_mem`,
`FreeGroup.isCyclicallyReduced_of_forall_snd_eq`). A power `wⁿ = (List.replicate n w).flatten` is
cyclically reduced exactly when `n = 0` or `w` is cyclically reduced
(`FreeGroup.isCyclicallyReduced_flatten_replicate_iff`, complementing Mathlib's
`FreeGroup.IsCyclicallyReduced.flatten_replicate`). Being cyclically reduced is decidable
(`FreeGroup.instDecidableIsCyclicallyReduced`).
The formal inverse of a cyclically reduced word is cyclically reduced
(`FreeGroup.isCyclicallyReduced_invRev`), and one of the two can be appended to any given reduced
word without cancellation (`FreeGroup.IsReduced.append_or_append_invRev`).

The length of a word splits as twice its conjugator length plus the length of its cyclic reduction
(`FreeGroup.two_mul_length_conjugator_add_length_reduceCyclically`). A reduced word has empty
cyclic reduction exactly when it is empty (`FreeGroup.IsReduced.reduceCyclically_eq_nil_iff`).
Word length of nonzero natural and integer powers is computed explicitly
(`FreeGroup.norm_pow_eq`, `FreeGroup.norm_zpow_eq`) and is monotone in the absolute exponent
(`FreeGroup.norm_pow_le_norm_pow`, `FreeGroup.norm_zpow_le_norm_zpow`). The cancellation in a
square `x * x` equals the conjugator length (`FreeGroup.cancelLength_self`), so less than half of
`x` cancels in `x * x` exactly when `x ≠ 1` (`FreeGroup.two_mul_cancelLength_self_lt_iff`).

If the reduced word of `x ≠ 1` is `c ++ v ++ c⁻¹` with `v` cyclically reduced, then the reduced
word of `x ^ m` is `c ++ vᵐ ++ c⁻¹` for `m ≥ 1`. In particular `x ^ m` has word length at least
`m` (`FreeGroup.le_norm_pow`), and its first `L` letters do not depend on `m ≥ L`
(`FreeGroup.take_toWord_pow_of_le`): they are the first `L` letters of the attracting ray
`c ++ v ++ v ++ ⋯` of `x`.
-/

public section

namespace FreeGroup

variable {α : Type*}

/-- A word in which no generator occurs with both signs is cyclically reduced. -/
@[to_additive]
theorem isCyclicallyReduced_of_forall_mem {w : List (α × Bool)}
    (h : ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2) : IsCyclicallyReduced w :=
  ⟨(List.pairwise_of_forall_mem_list h).isChain,
    fun x hx y hy ↦ h x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy)⟩

/-- A word all of whose letters have the same sign is cyclically reduced. -/
@[to_additive]
theorem isCyclicallyReduced_of_forall_snd_eq {w : List (α × Bool)} {e : Bool}
    (h : ∀ x ∈ w, x.2 = e) : IsCyclicallyReduced w :=
  isCyclicallyReduced_of_forall_mem fun x hx y hy _ ↦ (h x hx).trans (h y hy).symm

/-- A power `wⁿ` of a word is cyclically reduced exactly when `n = 0` or `w` is cyclically
reduced. -/
@[to_additive (attr := simp)]
theorem isCyclicallyReduced_flatten_replicate_iff {w : List (α × Bool)} {n : ℕ} :
    IsCyclicallyReduced (List.replicate n w).flatten ↔ n = 0 ∨ IsCyclicallyReduced w := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hn ↦ ?_, ?_⟩
  · refine ⟨h.isReduced.infix (List.infix_of_mem_flatten (List.mem_replicate.2 ⟨hn, rfl⟩)),
      fun x hx y hy ↦ h.2 x ?_ y ?_⟩
    · rwa [List.getLast?_flatten_replicate hn]
    · rwa [List.head?_flatten_replicate hn]
  · rintro (rfl | hw)
    · simp
    · exact hw.flatten_replicate n

/-- If a nonzero power `wⁿ` of a word is cyclically reduced, then so is `w`. This is the converse
of `FreeGroup.IsCyclicallyReduced.flatten_replicate`. -/
@[to_additive]
theorem IsCyclicallyReduced.of_flatten_replicate {w : List (α × Bool)} {n : ℕ}
    (h : IsCyclicallyReduced (List.replicate n w).flatten) (hn : n ≠ 0) :
    IsCyclicallyReduced w :=
  (isCyclicallyReduced_flatten_replicate_iff.1 h).resolve_left hn

/-- The formal inverse of a word is cyclically reduced exactly when the word is. -/
@[simp]
theorem isCyclicallyReduced_invRev {w : List (α × Bool)} :
    IsCyclicallyReduced (invRev w) ↔ IsCyclicallyReduced w := by
  suffices h : ∀ {w : List (α × Bool)}, IsCyclicallyReduced w → IsCyclicallyReduced (invRev w) from
    ⟨fun hw ↦ by simpa using h hw, h⟩
  refine fun {w} hw ↦ ⟨hw.isReduced.invRev, ?_⟩
  simp only [TauCeti.FreeGroup.getLast?_invRev, TauCeti.FreeGroup.head?_invRev, Option.mem_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact congrArg (!·) (hw.2 b hb a ha hab.symm).symm

/-- A reduced word can be extended to the right by a cyclically reduced word `w` or by its formal
inverse without cancellation. -/
theorem IsReduced.append_or_append_invRev {v w : List (α × Bool)} (hv : IsReduced v)
    (hw : IsCyclicallyReduced w) : IsReduced (v ++ w) ∨ IsReduced (v ++ FreeGroup.invRev w) := by
  refine or_iff_not_imp_left.2 fun h ↦ List.isChain_append.2 ⟨hv, hw.isReduced.invRev, ?_⟩
  -- The last letter of `v` cancels the first letter of `w`, so it is not the last letter of `w`.
  have h' : ¬∀ z ∈ v.getLast?, ∀ a ∈ w.head?, z.1 = a.1 → z.2 = a.2 := fun h' ↦
    h (List.isChain_append.2 ⟨hv, hw.isReduced, h'⟩)
  push Not at h'
  obtain ⟨z, hz, a, ha, hza, hne⟩ := h'
  simp only [TauCeti.FreeGroup.head?_invRev, Option.mem_map]
  rintro y hy _ ⟨b, hb, rfl⟩ hyb
  obtain rfl : y = z := Option.mem_unique hy hz
  have := hw.2 b hb a ha (hyb.symm.trans hza)
  grind

variable [DecidableEq α]

/-- A word is cyclically reduced exactly when free reduction leaves it alone and its last letter
does not cancel against its first, and both halves of that are decidable. -/
@[to_additive]
instance instDecidableIsCyclicallyReduced (w : List (α × Bool)) :
    Decidable (IsCyclicallyReduced w) :=
  decidable_of_iff _ (and_congr_left' isReduced_iff_reduce_eq).symm

/-- The length of a word is twice the length of its cyclic-reduction conjugator plus the length
of its cyclic reduction. -/
@[to_additive]
theorem two_mul_length_conjugator_add_length_reduceCyclically (L : List (α × Bool)) :
    2 * (reduceCyclically.conjugator L).length + (reduceCyclically L).length = L.length := by
  have h := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically L)
  simp only [List.length_append, invRev_length] at h
  omega

/-- Cyclic reduction does not lengthen a word. -/
@[to_additive]
theorem length_reduceCyclically_le (L : List (α × Bool)) :
    (reduceCyclically L).length ≤ L.length := by
  have := two_mul_length_conjugator_add_length_reduceCyclically L
  omega

/-- A reduced word has empty cyclic reduction exactly when it is empty. -/
@[to_additive (attr := simp)]
theorem IsReduced.reduceCyclically_eq_nil_iff {L : List (α × Bool)} (hL : IsReduced L) :
    reduceCyclically L = [] ↔ L = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hw := reduceCyclically.conj_conjugator_reduceCyclically L
  rw [h, List.append_nil] at hw
  have hm : mk L = 1 := by simpa [← mul_mk, ← inv_mk] using (congrArg mk hw).symm
  rw [← hL.reduce_eq, ← toWord_mk, hm, toWord_one]

/-- A free-group element has empty cyclic reduction exactly when it is the identity. -/
@[to_additive (attr := simp)]
theorem reduceCyclically_toWord_eq_nil_iff {x : FreeGroup α} :
    reduceCyclically x.toWord = [] ↔ x = 1 :=
  isReduced_toWord.reduceCyclically_eq_nil_iff.trans toWord_eq_nil_iff

/-- A free-group element has nonempty cyclic reduction exactly when it is not the identity. -/
@[to_additive]
theorem length_reduceCyclically_toWord_pos_iff {x : FreeGroup α} :
    0 < (reduceCyclically x.toWord).length ↔ x ≠ 1 := by
  rw [List.length_pos_iff, Ne, reduceCyclically_toWord_eq_nil_iff]

/-- The reduced-word length of a positive power is the length of the conjugating
prefix twice, plus the exponent times the cyclically reduced length. -/
@[to_additive]
theorem norm_pow_eq (x : FreeGroup α) {n : ℕ} (hn : 0 < n) :
    norm (x ^ n) = 2 * (reduceCyclically.conjugator x.toWord).length +
      n * (reduceCyclically x.toWord).length := by
  have hn0 : n ≠ 0 := by omega
  simp [norm, toWord_pow,
    reduceCyclically.reduce_flatten_replicate isReduced_toWord, hn0,
    List.length_flatten, List.map_replicate]
  omega

/-- The reduced-word length of a nonzero integer power is twice the length of the conjugating
prefix plus the absolute value of the exponent times the cyclically reduced length. -/
@[to_additive]
theorem norm_zpow_eq (x : FreeGroup α) {n : ℤ} (hn : n ≠ 0) :
    norm (x ^ n) = 2 * (reduceCyclically.conjugator x.toWord).length +
      n.natAbs * (reduceCyclically x.toWord).length := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa [zpow_natCast] using norm_pow_eq x (Nat.pos_of_ne_zero (by lia))
  · simpa [zpow_neg, zpow_natCast, norm_inv_eq] using norm_pow_eq x (Nat.pos_of_ne_zero (by lia))

/-- Word length is monotone along natural powers of an element. -/
@[to_additive]
theorem norm_pow_le_norm_pow (x : FreeGroup α) {m n : ℕ} (h : m ≤ n) :
    norm (x ^ m) ≤ norm (x ^ n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [norm_pow_eq x hm, norm_pow_eq x (hm.trans_le h)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Word length is monotone in the absolute value of the integer exponent. -/
@[to_additive]
theorem norm_zpow_le_norm_zpow (x : FreeGroup α) {m n : ℤ} (h : m.natAbs ≤ n.natAbs) :
    norm (x ^ m) ≤ norm (x ^ n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [norm_zpow_eq x hm, norm_zpow_eq x (Int.natAbs_ne_zero.1 (by omega))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- A nonzero natural power of an element is at least as long as the element. -/
@[to_additive]
theorem norm_le_norm_pow (x : FreeGroup α) {n : ℕ} (hn : n ≠ 0) : norm x ≤ norm (x ^ n) := by
  simpa using norm_pow_le_norm_pow x (Nat.one_le_iff_ne_zero.2 hn)

/-- A nonzero integer power of an element is at least as long as the element. -/
@[to_additive]
theorem norm_le_norm_zpow (x : FreeGroup α) {n : ℤ} (hn : n ≠ 0) : norm x ≤ norm (x ^ n) := by
  simpa using norm_zpow_le_norm_zpow x (m := 1) (Int.natAbs_pos.2 hn)

/-- For a nonidentity element `x`, the reduced word of `x ^ n` has length at least `n`. -/
@[to_additive]
theorem le_norm_pow {x : FreeGroup α} (hx : x ≠ 1) (n : ℕ) : n ≤ norm (x ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [norm_pow_eq x hn]
  exact (Nat.le_mul_of_pos_right n (length_reduceCyclically_toWord_pos_iff.2 hx)).trans
    (Nat.le_add_left _ _)

/-- The number of letters cancelling in `x * x` is the length of the cyclic-reduction conjugator
of `x`. -/
theorem cancelLength_self (x : FreeGroup α) :
    cancelLength x x = (reduceCyclically.conjugator x.toWord).length := by
  have h₁ := two_mul_length_conjugator_add_length_reduceCyclically x.toWord
  have h₂ := norm_pow_eq x (n := 2) (by omega)
  have h₃ := norm_mul_add_two_mul_cancelLength x x
  rw [← norm] at h₁
  rw [← sq] at h₃
  omega

/-- Less than half of an element cancels against itself in its square exactly when the element is
nontrivial. -/
@[simp]
theorem two_mul_cancelLength_self_lt_iff {x : FreeGroup α} :
    2 * cancelLength x x < norm x ↔ x ≠ 1 := by
  rw [cancelLength_self, ← length_reduceCyclically_toWord_pos_iff]
  have h := two_mul_length_conjugator_add_length_reduceCyclically x.toWord
  rw [← norm] at h
  omega

/-- The first `L` letters of the reduced word of `x ^ m` are the same for every `m ≥ L`: they are
the first `L` letters of the attracting ray of `x`. -/
@[to_additive]
theorem take_toWord_pow_of_le (x : FreeGroup α) {L m : ℕ} (h : L ≤ m) :
    (x ^ m).toWord.take L = (x ^ L).toWord.take L := by
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  set c := reduceCyclically.conjugator x.toWord
  set v := reduceCyclically x.toWord
  have hlen : L ≤ (c ++ (List.replicate L v).flatten).length := by
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    exact (Nat.le_mul_of_pos_right L (length_reduceCyclically_toWord_pos_iff.2 hx)).trans
      (Nat.le_add_left _ _)
  have hp : c ++ (List.replicate L v).flatten <+: c ++ (List.replicate m v).flatten :=
    (List.prefix_append_right_inj c).2 (List.flatten_replicate_prefix_flatten_replicate v h)
  have hw (k : ℕ) (hk : k ≠ 0) :
      (x ^ k).toWord = c ++ (List.replicate k v).flatten ++ invRev c := by
    simp [c, v, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord, hk]
  rw [hw m (by omega), hw L hL.ne',
    List.take_append_of_le_length (hlen.trans hp.length_le),
    List.take_append_of_le_length hlen,
    List.prefix_iff_eq_take.1 hp, List.take_take, Nat.min_eq_left hlen]

/-- For `x ≠ 1` and `L ≤ m`, the reduced word of `x ^ m` has at least `L` letters. -/
@[to_additive]
theorem length_take_toWord_pow {x : FreeGroup α} (hx : x ≠ 1) {L m : ℕ} (h : L ≤ m) :
    ((x ^ m).toWord.take L).length = L :=
  List.length_take_of_le (h.trans (le_norm_pow hx m))

end FreeGroup
