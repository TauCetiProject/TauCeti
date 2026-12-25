/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Equivalences for finite indices and consecutive blocks of natural numbers

The equivalence omitting the last finite index embeds preceding indices by `Fin.castSucc`.
The quotient-remainder equivalence identifies a natural number with a block number and a
position inside that block. `Nat.piDivModEquiv` does this for each entry of a tuple.
`Int.addFinDiv` and `Int.addFinMod` compute the quotient and remainder of a translated finite index.
This file records the induced block permutations and compatibility of nested blocks with the
finite-product indexing equivalence. It also computes the inverse casts along `Nat.mul_assoc`,
`Nat.one_mul` and `Nat.mul_one` in product coordinates.
It also concatenates two finite blocks with the second block read in reverse order, and splits
the first pair off a doubly indexed family listed pair by pair through `finProdFinEquiv`, and
splits `Fin n` as `Fin (n - r) ⊕ Fin r` with the initial block of `r` indices moved to the end. The
index `finProdFinEquiv (i, c)` of `Fin (l * n)` lies among the first `k * n` exactly when `i < k`,
and is then the index `finProdFinEquiv (i, c)` of `Fin (k * n)`.

It also concatenates two finite blocks with the second block read in reverse order. For two
blocks of equal length, laid out as the bottom and the top row of a rectangle and read
counterclockwise around it, exchanging the two blocks reverses the concatenated order, and
reversing each block is reversing the concatenated order followed by a rotation by one block.
Finally, `TauCeti.apply_comp_finCycle` iterates a single-step rotation rule (`Fin.cons` to
`Fin.snoc`) along `finCycle`, and `TauCeti.apply_comp_finCycle_of_anticyclic` specializes it to
anticyclic functions.
`TauCeti.finProdFinTwoEquiv` identifies `Fin (2 ^ n) × Fin 2` with `Fin (2 ^ (n + 1))`.
`TauCeti.homotopyIndexEquiv` splits `Fin (n + 1) × Fin (n + 2)` into off-diagonal, diagonal, and
superdiagonal pairs.
`TauCeti.iterateProd` iterates maps `G k × α → G (k + 1)` to `G 0 × (Fin k → α) → G k`, appending
one entry of the tuple at each step, and `TauCeti.iterateProdEquiv` does the same for equivalences.
`Fin.option_elim'_comp_finSuccEquiv` recovers a tuple from its first entry and tail.
`Fin.divNat_finProdFinEquiv` reads back the first component of `finProdFinEquiv (a, b)` with
`Fin.divNat`. Exchanging the two blocks of `Fin (m + n)` by `finAddFlip` and back is the identity
(`TauCeti.finAddFlip_symm`), so for blocks of the same size `finAddFlip` is an involution
(`TauCeti.finAddFlip_inv`).
-/

public section

/-- Reindexing the option family formed from the first entry and tail of a tuple along
`finSuccEquiv` recovers the tuple. -/
theorem Fin.option_elim'_comp_finSuccEquiv {α : Type*} {n : ℕ} (a : Fin (n + 1) → α) :
    Option.elim' (a 0) (Fin.tail a) ∘ finSuccEquiv n = a := by
  funext i
  cases i using Fin.cases <;>
    simp only [Function.comp_apply, finSuccEquiv_zero, finSuccEquiv_succ, Option.elim',
      Fin.tail_def]

/-- `Fin.divNat` reads back the first component of the index `finProdFinEquiv (a, b)`. -/
@[simp]
theorem Fin.divNat_finProdFinEquiv {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).divNat = a := by
  simpa only [finProdFinEquiv_symm_apply] using
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))

namespace Fin

/-- The inverse associativity cast takes a right-grouped triple to left-grouped coordinates. -/
@[simp] theorem cast_mul_assoc_symm_finProdFinEquiv {m n l : ℕ} (a : Fin m) (b : Fin n)
    (c : Fin l) :
    Fin.cast (Nat.mul_assoc m n l).symm (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      finProdFinEquiv (finProdFinEquiv (a, b), c) := by
  ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- The associativity cast groups the last two coordinates together. -/
@[simp] theorem cast_mul_assoc_finProdFinEquiv {m n l : ℕ} (a : Fin m) (b : Fin n) (c : Fin l) :
    Fin.cast (Nat.mul_assoc m n l) (finProdFinEquiv (finProdFinEquiv (a, b), c)) =
      finProdFinEquiv (a, finProdFinEquiv (b, c)) := by
  rw [← cast_mul_assoc_symm_finProdFinEquiv, Fin.cast_cast, Fin.cast_refl, id_eq]

/-- The inverse left unit cast inserts the unique coordinate of `Fin 1` on the left. -/
@[simp] theorem cast_one_mul_symm {n : ℕ} (a : Fin n) :
    Fin.cast (Nat.one_mul n).symm a = finProdFinEquiv ((0 : Fin 1), a) := by
  ext
  simp [finProdFinEquiv_apply_val]

/-- The inverse right unit cast inserts the unique coordinate of `Fin 1` on the right. -/
@[simp] theorem cast_mul_one_symm {n : ℕ} (a : Fin n) :
    Fin.cast (Nat.mul_one n).symm a = finProdFinEquiv (a, (0 : Fin 1)) := by
  ext
  simp [finProdFinEquiv_apply_val]

end Fin

namespace TauCeti

/-- Exchanging the two blocks back undoes the block exchange `finAddFlip`. -/
@[simp]
theorem finAddFlip_symm {m n : ℕ} : (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm = finAddFlip := by
  refine Equiv.ext fun x ↦ (Equiv.symm_apply_eq _).mpr ?_
  induction x using Fin.addCases <;> simp

/-- For two blocks of the same size, the block exchange `finAddFlip` is an involution. -/
@[simp]
theorem finAddFlip_inv {n : ℕ} : (finAddFlip : Equiv.Perm (Fin (n + n)))⁻¹ = finAddFlip :=
  finAddFlip_symm

/-- The inverse of reversal followed by transport is reversal followed by transport back. -/
theorem revPerm_trans_finCongr_symm {m n : ℕ} (h : m = n) :
    (Fin.revPerm.trans (finCongr h)).symm = Fin.revPerm.trans (finCongr h.symm) := by
  ext j
  simp only [Equiv.symm_trans_apply, Equiv.trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    finCongr_symm_apply, finCongr_apply, Fin.cast_rev]

/-- Omitting the last index embeds each preceding index by `Fin.castSucc`. -/
@[simp]
theorem finSuccAboveEquiv_last_apply (n : ℕ) (i : Fin n) :
    finSuccAboveEquiv (Fin.last n) i = ⟨i.castSucc, Fin.castSucc_ne_last i⟩ :=
  (finSuccAboveEquiv_apply (Fin.last n) i).trans
    (by apply Subtype.ext; exact Fin.succAbove_last_apply i)

/-- Concatenate two finite blocks, keeping the first in order and reversing the second. -/
def finSumFinRevEquiv (p q n : ℕ) (hpq : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv).trans (finCongr hpq)

/-- The first block keeps its original index. -/
@[simp]
theorem finSumFinRevEquiv_inl_val (p q n : ℕ) (hpq : p + q = n) (i : Fin p) :
    (finSumFinRevEquiv p q n hpq (Sum.inl i) : ℕ) = i := by
  simp [finSumFinRevEquiv]

/-- The second block follows the first in reverse order. -/
@[simp]
theorem finSumFinRevEquiv_inr_val (p q n : ℕ) (hpq : p + q = n) (i : Fin q) :
    (finSumFinRevEquiv p q n hpq (Sum.inr i) : ℕ) = p + (q - 1 - i) := by
  simp [finSumFinRevEquiv, Fin.rev]
  omega

/-- Every index of the first block precedes every index of the second. -/
@[simp]
theorem finSumFinRevEquiv_inl_lt_inr (p q n : ℕ) (hpq : p + q = n) (i : Fin p) (j : Fin q) :
    finSumFinRevEquiv p q n hpq (Sum.inl i) < finSumFinRevEquiv p q n hpq (Sum.inr j) := by
  have := i.isLt
  rw [Fin.lt_def, finSumFinRevEquiv_inl_val, finSumFinRevEquiv_inr_val]
  omega

/-- No index of the second block precedes an index of the first. -/
@[simp]
theorem not_finSumFinRevEquiv_inr_lt_inl (p q n : ℕ) (hpq : p + q = n) (i : Fin p) (j : Fin q) :
    ¬finSumFinRevEquiv p q n hpq (Sum.inr j) < finSumFinRevEquiv p q n hpq (Sum.inl i) :=
  (finSumFinRevEquiv_inl_lt_inr p q n hpq i j).not_gt

/-- The first block is kept in order. -/
@[simp]
theorem finSumFinRevEquiv_inl_lt_inl_iff (p q n : ℕ) (hpq : p + q = n) {i i' : Fin p} :
    finSumFinRevEquiv p q n hpq (Sum.inl i) < finSumFinRevEquiv p q n hpq (Sum.inl i') ↔
      i < i' := by
  rw [Fin.lt_def, finSumFinRevEquiv_inl_val, finSumFinRevEquiv_inl_val, Fin.lt_def]

/-- The second block is read in reverse order. -/
@[simp]
theorem finSumFinRevEquiv_inr_lt_inr_iff (p q n : ℕ) (hpq : p + q = n) {j j' : Fin q} :
    finSumFinRevEquiv p q n hpq (Sum.inr j) < finSumFinRevEquiv p q n hpq (Sum.inr j') ↔
      j' < j := by
  have := j.isLt
  have := j'.isLt
  rw [Fin.lt_def, finSumFinRevEquiv_inr_val, finSumFinRevEquiv_inr_val, Fin.lt_def]
  omega

/-- The family `(b (0, 0), b (0, 1), b (1, 0), b (1, 1), …)` of a doubly indexed family, listed
pair by pair through `finProdFinEquiv`, splits off its first pair. -/
theorem comp_finProdFinEquiv_symm_succ {α : Type*} {m : ℕ} (b : Fin (m + 1) × Fin 2 → α) :
    (fun r : Fin (2 * (m + 1)) ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1)) r))) =
      Matrix.vecCons (b (0, 0)) (Matrix.vecCons (b (0, 1))
        (fun r : Fin (2 * m) ↦
          (b ∘ Prod.map Fin.succ id) (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)))) := by
  ext r
  refine Fin.cases ?_ (fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r) r
  · congr 1
    ext <;> simp [Fin.coe_divNat, Fin.coe_modNat]
  · congr 1
    ext <;> simp [Fin.coe_divNat, Fin.coe_modNat, fun k ↦ Nat.lt_succ_of_le (Nat.mod_le 1 k)]
  · simp only [Matrix.cons_val_succ]
    congr 1
    ext <;> simp [Fin.coe_divNat, Fin.coe_modNat] <;> omega

/-- The index `c + n * i` of `Fin (l * n)` is among the first `k * n` exactly when `i < k`. -/
theorem finProdFinEquiv_lt_mul_iff {k l n : ℕ} (i : Fin l) (c : Fin n) :
    (finProdFinEquiv (i, c) : ℕ) < k * n ↔ (i : ℕ) < k := by
  rw [← Nat.div_lt_iff_lt_mul c.pos, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ c.pos,
    Nat.div_eq_of_lt c.isLt, zero_add]

/-- Reading the index `c + n * i` of `Fin (l * n)` with `i < k` in `Fin (k * n)` gives the index
`finProdFinEquiv (i, c)` of `Fin (k * n)`. -/
theorem mk_finProdFinEquiv {k l n : ℕ} {i : Fin l} (c : Fin n) (hi : (i : ℕ) < k) :
    (⟨finProdFinEquiv (i, c), (finProdFinEquiv_lt_mul_iff i c).2 hi⟩ : Fin (k * n)) =
      finProdFinEquiv (⟨i, hi⟩, c) :=
  Fin.ext (by simp [finProdFinEquiv_apply_val])

/-- For two blocks of equal length, exchanging the blocks reverses the concatenated order. -/
theorem finSumFinRevEquiv_swap {k n : ℕ} (h : k + k = n) (x : Fin k ⊕ Fin k) :
    finSumFinRevEquiv k k n h x.swap = (finSumFinRevEquiv k k n h x).rev := by
  subst h
  rcases x with i | j <;>
  · ext
    simp only [Sum.swap_inl, Sum.swap_inr, finSumFinRevEquiv_inl_val, finSumFinRevEquiv_inr_val,
      Fin.val_rev]
    omega

/-- For two blocks of equal length, reversing each block is reversing the concatenated order and
then rotating by the length of one block. -/
theorem finSumFinRevEquiv_map_rev {k n : ℕ} (h : k + k = n) (x : Fin k ⊕ Fin k) :
    finSumFinRevEquiv k k n h (Sum.map Fin.rev Fin.rev x) =
      (finRotate n ^ k) (finSumFinRevEquiv k k n h x).rev := by
  subst h
  ext
  rcases x with i | j
  · have := i.isLt
    simp only [Sum.map_inl, finSumFinRevEquiv_inl_val, Fin.coe_finRotate_pow, Fin.val_rev]
    rw [show k + k - (i + 1) + k = (k - (i + 1)) + (k + k) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have := j.isLt
    simp only [Sum.map_inr, finSumFinRevEquiv_inr_val, Fin.coe_finRotate_pow, Fin.val_rev]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Shifting a tuple of length `n + 1` cyclically by `r` steps applies `f` `r` times whenever
moving the first entry to the end (`Fin.cons` to `Fin.snoc`) applies `f`. -/
theorem apply_comp_finCycle {α β : Type*} {n : ℕ} {a : (Fin (n + 1) → α) → β} {f : β → β}
    (hrot : ∀ (u : Fin n → α) (e : α), a (Fin.snoc u e) = f (a (Fin.cons e u)))
    (r : Fin (n + 1)) (w : Fin (n + 1) → α) :
    a (w ∘ finCycle r) = f^[r.val] (a w) := by
  have h1 (v : Fin (n + 1) → α) : a (v ∘ finRotate (n + 1)) = f (a v) := by
    rw [Fin.comp_finRotate_eq_snoc, hrot, Fin.cons_self_tail]
  have hiter : ∀ (m : ℕ) (v : Fin (n + 1) → α), a (v ∘ (finRotate (n + 1))^[m]) = f^[m] (a v) := by
    intro m
    induction m with
    | zero => intro v; simp [Function.comp_id]
    | succ m ih =>
      intro v
      rw [Function.iterate_succ', ← Function.comp_assoc, ih, h1, ← Function.iterate_succ_apply]
  rw [finCycle_eq_finRotate_iterate]
  exact hiter r.val w

/-- Rotating an anticyclic function `a` on tuples by `finCycle r` multiplies it by
`(-1) ^ r.val`. -/
theorem apply_comp_finCycle_of_anticyclic {α β : Type*} [Monoid β] [HasDistribNeg β] {n : ℕ}
    {a : (Fin (n + 1) → α) → β}
    (hrot : ∀ (u : Fin n → α) (e : α), a (Fin.snoc u e) = -a (Fin.cons e u))
    (r : Fin (n + 1)) (w : Fin (n + 1) → α) :
    a (w ∘ finCycle r) = (-1 : β) ^ r.val * a w := by
  simpa only [mul_left_iterate_apply] using
    apply_comp_finCycle (f := ((-1 : β) * ·)) (fun u e ↦ by simpa using hrot u e) r w

/-- The equivalence `Fin n ≃ Fin (n - r) ⊕ Fin r` sending the first `r` indices to the second
summand and the last `n - r` indices to the first summand, both in order. It moves an initial
block of `r` indices to the end. -/
def finSubSumEquiv {r n : ℕ} (h : r ≤ n) : Fin n ≃ Fin (n - r) ⊕ Fin r :=
  (finCongr (Nat.add_sub_cancel' h).symm).trans (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))

/-- The equivalence `Fin n ≃ Fin (n - r) ⊕ Fin r` sends the index `j < r` to `inr j`. -/
@[simp]
theorem finSubSumEquiv_symm_inr {r n : ℕ} (h : r ≤ n) (j : Fin r) :
    (finSubSumEquiv h).symm (Sum.inr j) = Fin.castLE h j := by
  ext
  simp [finSubSumEquiv]

/-- The equivalence `Fin n ≃ Fin (n - r) ⊕ Fin r` sends the index `r + i` to `inl i`. -/
@[simp]
theorem coe_finSubSumEquiv_symm_inl {r n : ℕ} (h : r ≤ n) (i : Fin (n - r)) :
    ((finSubSumEquiv h).symm (Sum.inl i) : ℕ) = r + i := by
  simp [finSubSumEquiv]

/-- The equivalence `Fin n ≃ Fin (n - r) ⊕ Fin r` sends the index `j < r` to `inr j`. -/
@[simp]
theorem finSubSumEquiv_castLE {r n : ℕ} (h : r ≤ n) (j : Fin r) :
    finSubSumEquiv h (Fin.castLE h j) = Sum.inr j :=
  (finSubSumEquiv h).eq_symm_apply.1 (finSubSumEquiv_symm_inr h j).symm

/-- The equivalence `Fin n ≃ Fin (n - r) ⊕ Fin r` sends an index `i ≥ r` to `inl (i - r)`. -/
theorem finSubSumEquiv_apply_of_le {r n : ℕ} (h : r ≤ n) {i : Fin n} (hi : r ≤ i) :
    finSubSumEquiv h i = Sum.inl ⟨i - r, by omega⟩ := by
  rw [← Equiv.eq_symm_apply]
  ext
  simp only [coe_finSubSumEquiv_symm_inl]
  omega

/-- Reindexing equivalence splitting `Fin (n + 1) × Fin (n + 2)` into off-diagonal pairs
`(m, k') ∈ Fin (n + 1) × Fin n` and the diagonal and superdiagonal copies of `Fin (n + 1)`. -/
def homotopyIndexEquiv (n : ℕ) :
    (Fin (n + 1) × Fin n) ⊕ (Fin (n + 1) ⊕ Fin (n + 1)) ≃ Fin (n + 1) × Fin (n + 2) where
  toFun
    | .inl (m, k') => if (m : ℕ) ≤ (k' : ℕ) then (k'.succ, m.castSucc) else (k'.castSucc, m.succ)
    | .inr (.inl k) => (k, k.castSucc)
    | .inr (.inr k) => (k, k.succ)
  invFun x :=
    if _ : (x.2 : ℕ) < (x.1 : ℕ) then .inl (⟨x.2, by omega⟩, ⟨x.1 - 1, by omega⟩)
    else if _ : (x.2 : ℕ) = (x.1 : ℕ) then .inr (.inl x.1)
    else if _ : (x.2 : ℕ) = (x.1 : ℕ) + 1 then .inr (.inr x.1)
    else .inl (⟨x.2 - 1, by omega⟩, ⟨x.1, by omega⟩)
  left_inv := by
    rintro (⟨m, k'⟩ | k | k)
    · by_cases hmk : (m : ℕ) ≤ (k' : ℕ)
      · simp [hmk, show (m : ℕ) < (k' : ℕ) + 1 by omega]
      · simp [hmk, show ¬(m : ℕ) + 1 < k' by omega, show ¬(m : ℕ) + 1 = k' by omega,
          show ¬(m : ℕ) = k' by omega]
    · simp
    · simp [show ¬(k : ℕ) + 1 < k by omega]
  right_inv := by
    rintro ⟨k, i⟩; simp only; split_ifs with h1 h2 h3
    · simp [show (i : ℕ) ≤ (k : ℕ) - 1 by omega, Fin.ext_iff]; omega
    · ext <;> simp [h2]
    · ext <;> simp [h3]
    · simp [show ¬(i : ℕ) - 1 ≤ k by omega, Fin.ext_iff]; omega

/-- Off-diagonal action of `homotopyIndexEquiv`. -/
@[simp] theorem homotopyIndexEquiv_inl (n : ℕ) (m : Fin (n + 1)) (k' : Fin n) :
    homotopyIndexEquiv n (.inl (m, k')) =
      if (m : ℕ) ≤ (k' : ℕ) then (k'.succ, m.castSucc) else (k'.castSucc, m.succ) := (rfl)
/-- Diagonal action of `homotopyIndexEquiv`. -/
@[simp] theorem homotopyIndexEquiv_inr_inl (n : ℕ) (k : Fin (n + 1)) :
    homotopyIndexEquiv n (.inr (.inl k)) = (k, k.castSucc) := (rfl)
/-- Superdiagonal action of `homotopyIndexEquiv`. -/
@[simp] theorem homotopyIndexEquiv_inr_inr (n : ℕ) (k : Fin (n + 1)) :
    homotopyIndexEquiv n (.inr (.inr k)) = (k, k.succ) := (rfl)

/-- The identification `Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))` sending `(k, j)` to `2 k + j`. -/
def finProdFinTwoEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

/-- `TauCeti.finProdFinTwoEquiv n` sends `(k, j)` to `j + 2 k`. -/
@[simp]
theorem finProdFinTwoEquiv_apply_val (n : ℕ) (p : Fin (2 ^ n) × Fin 2) :
    (finProdFinTwoEquiv n p : ℕ) = p.2 + 2 * p.1 := by
  simp [finProdFinTwoEquiv]

/-- The first component of `(TauCeti.finProdFinTwoEquiv n).symm i` is `i / 2`. -/
@[simp]
theorem finProdFinTwoEquiv_symm_apply_fst_val (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    (((finProdFinTwoEquiv n).symm i).1 : ℕ) = i / 2 := by
  simp [finProdFinTwoEquiv, Fin.divNat]

/-- The second component of `(TauCeti.finProdFinTwoEquiv n).symm i` is `i % 2`. -/
@[simp]
theorem finProdFinTwoEquiv_symm_apply_snd_val (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    (((finProdFinTwoEquiv n).symm i).2 : ℕ) = i % 2 := by
  simp [finProdFinTwoEquiv, Fin.modNat]

/-- Iterating maps `G k × α → G (k + 1)`: an element of `G 0` and a tuple `Fin k → α` give an
element of `G k`, the step `f k` appending the last entry of the tuple. -/
def iterateProd {G : ℕ → Type*} {α : Type*} (f : ∀ k, G k × α → G (k + 1)) :
    ∀ k, G 0 × (Fin k → α) → G k
  | 0, c => c.1
  | k + 1, c => f k (iterateProd f k (c.1, Fin.init c.2), c.2 (Fin.last k))

/-- With no step, `iterateProd` forgets the empty tuple. -/
@[simp]
theorem iterateProd_zero {G : ℕ → Type*} {α : Type*} (f : ∀ k, G k × α → G (k + 1))
    (c : G 0 × (Fin 0 → α)) : iterateProd f 0 c = c.1 :=
  (rfl)

/-- The last step of `iterateProd` applies `f k` to the image of the initial part of the tuple and
its last entry. -/
@[simp]
theorem iterateProd_succ {G : ℕ → Type*} {α : Type*} (f : ∀ k, G k × α → G (k + 1)) (k : ℕ)
    (c : G 0 × (Fin (k + 1) → α)) :
    iterateProd f (k + 1) c = f k (iterateProd f k (c.1, Fin.init c.2), c.2 (Fin.last k)) :=
  (rfl)

/-- Iterating equivalences `G k × α ≃ G (k + 1)`: an element of `G k` is an element of `G 0`
together with a tuple `Fin k → α`, the step `e k` appending the last entry of the tuple
(`Fin.snocEquiv`). As a function it is `TauCeti.iterateProd` (`TauCeti.iterateProdEquiv_apply`). -/
def iterateProdEquiv {G : ℕ → Type*} {α : Type*} (e : ∀ k, G k × α ≃ G (k + 1)) :
    ∀ k, G 0 × (Fin k → α) ≃ G k
  | 0 => Equiv.prodUnique _ _
  | k + 1 => ((Equiv.prodCongr (Equiv.refl _)
      ((Fin.snocEquiv fun _ => α).symm.trans (Equiv.prodComm _ _))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (iterateProdEquiv e k) (Equiv.refl _)))).trans (e k)

/-- The iterated equivalence is `TauCeti.iterateProd` of its steps. -/
@[simp]
theorem iterateProdEquiv_apply {G : ℕ → Type*} {α : Type*} (e : ∀ k, G k × α ≃ G (k + 1)) :
    ∀ k (c : G 0 × (Fin k → α)), iterateProdEquiv e k c = iterateProd (fun k c => e k c) k c
  | 0, _ => rfl
  | k + 1, c => by
    rw [iterateProd_succ, ← iterateProdEquiv_apply e k]
    simp [iterateProdEquiv]

/-- If each step `e k` agrees with a function `f k`, the iterated equivalence is
`TauCeti.iterateProd f`. -/
theorem iterateProdEquiv_apply_of_eq {G : ℕ → Type*} {α : Type*} {e : ∀ k, G k × α ≃ G (k + 1)}
    {f : ∀ k, G k × α → G (k + 1)} (h : ∀ k c, e k c = f k c) (k : ℕ)
    (c : G 0 × (Fin k → α)) : iterateProdEquiv e k c = iterateProd f k c :=
  (iterateProdEquiv_apply e k c).trans (congrArg (iterateProd · k c) (funext₂ h))

/-- The inverse of the last step of the iterated equivalence applies `(e k).symm` and appends the
new entry to the tuple read off from the first component. -/
@[simp]
theorem iterateProdEquiv_succ_symm_apply {G : ℕ → Type*} {α : Type*}
    (e : ∀ k, G k × α ≃ G (k + 1)) (k : ℕ) (y : G (k + 1)) :
    (iterateProdEquiv e (k + 1)).symm y =
      (((iterateProdEquiv e k).symm ((e k).symm y).1).1,
        Fin.snoc ((iterateProdEquiv e k).symm ((e k).symm y).1).2 ((e k).symm y).2) := by
  rw [Equiv.symm_apply_eq, iterateProdEquiv_apply, iterateProd_succ, ← iterateProdEquiv_apply]
  simp

end TauCeti

/-- The quotient-remainder equivalence for tuples: a tuple `n` of natural numbers corresponds to the
tuple of the quotients `n i / m` and the tuple of the remainders `n i % m`. -/
def Nat.piDivModEquiv (ι : Type*) (m : ℕ) [NeZero m] : (ι → ℕ) ≃ (ι → ℕ) × (ι → Fin m) :=
  ((Equiv.refl ι).arrowCongr (Nat.divModEquiv m)).trans
    (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ℕ) fun _ ↦ Fin m)

open Fin.NatCast in
@[simp]
theorem Nat.piDivModEquiv_apply {ι : Type*} (m : ℕ) [NeZero m] (n : ι → ℕ) :
    Nat.piDivModEquiv ι m n = (fun i ↦ n i / m, fun i ↦ (n i : Fin m)) :=
  (rfl)

@[simp]
theorem Nat.piDivModEquiv_symm_apply {ι : Type*} (m : ℕ) [NeZero m] (p : (ι → ℕ) × (ι → Fin m)) :
    (Nat.piDivModEquiv ι m).symm p = fun i ↦ p.1 i * m + p.2 i :=
  (rfl)

/-- The permutation of path coordinates that permutes the consecutive blocks of width `m` by `τ`
and preserves the position inside each block. -/
def _root_.Nat.blockPerm (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  (Nat.divModEquiv m).symm.permCongr (Equiv.prodCongr τ (Equiv.refl (Fin m)))

/-- The block permutation moves position `j` of block `i` to position `j` of block `τ i`. -/
@[simp]
theorem _root_.Nat.blockPerm_mul_add (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) (i : ℕ) (j : Fin m) :
    Nat.blockPerm m τ (i * m + j) = τ i * m + j := by
  have h (k : ℕ) : k * m + (j : ℕ) = (Nat.divModEquiv m).symm (k, j) :=
    (Nat.divModEquiv_symm_apply m (k, j)).symm
  -- Keep the indices in `divModEquiv` form so that `simp` cancels the equivalence.
  rw [h, h]
  simp [Nat.blockPerm, -Nat.divModEquiv_symm_apply]

/-- Flattening nested finite blocks agrees with the quotient-remainder inverse. -/
theorem Nat.divModEquiv_symm_finProdFinEquiv (m n : ℕ) [NeZero m] [NeZero n]
    (i : ℕ) (r : Fin n) (j : Fin m) :
    (Nat.divModEquiv (n * m)).symm (i, finProdFinEquiv (r, j)) =
      (Nat.divModEquiv m).symm (i * n + r, j) := by
  -- Evaluate the inverse quotient-remainder maps and the underlying natural number of the
  -- finite-product index by definition; this leaves a polynomial identity for `ring`.
  change i * (n * m) + (j + m * r) = (i * n + r) * m + j
  ring

namespace Int

variable {d : ℕ} [NeZero d]

/-- Quotient of the translated finite index `a + k` by the block length `d`. -/
def addFinDiv (a : ℤ) (k : Fin d) : ℤ := (divModEquiv d (a + k)).1

/-- Remainder of the translated finite index `a + k` in a block of length `d`. -/
def addFinMod (a : ℤ) (k : Fin d) : Fin d := (divModEquiv d (a + k)).2

/-- The block quotient and remainder recover the translated index. -/
theorem addFinDiv_mul_add_addFinMod (a : ℤ) (k : Fin d) :
    addFinDiv a k * d + (addFinMod a k).val = a + k.val := by
  simpa only [divModEquiv_symm_apply, addFinDiv, addFinMod] using
    (divModEquiv d).symm_apply_apply (a + k.val)

/-- The quotient of the translated finite index is its integer division by `d`. -/
theorem addFinDiv_eq (a : ℤ) (k : Fin d) : addFinDiv a k = (a + k) / d := (rfl)

/-- The remainder, read as an integer, is the Euclidean remainder of the translated index. -/
theorem coe_addFinMod (a : ℤ) (k : Fin d) : ((addFinMod a k : ℕ) : ℤ) = (a + k) % d := by
  have h := addFinDiv_mul_add_addFinMod a k
  rw [addFinDiv_eq] at h
  have he := Int.ediv_mul_add_emod (a + k) d
  omega

/-- Any decomposition of the translated index with a finite remainder is the canonical one. -/
theorem addFinDiv_addFinMod_unique (a : ℤ) (k : Fin d) {m : ℤ} {j : Fin d}
    (h : m * d + j = a + k) : m = addFinDiv a k ∧ j = addFinMod a k := by
  have h' : (divModEquiv d).symm (m, j) = a + k := by
    rw [divModEquiv_symm_apply, h]
  exact Prod.mk.inj ((divModEquiv d).symm_apply_eq.mp h')

/-- At offset zero, every finite index has quotient zero. -/
@[simp] theorem addFinDiv_zero (k : Fin d) : addFinDiv 0 k = 0 :=
  (addFinDiv_addFinMod_unique 0 k (m := 0) (j := k) (by simp)).1.symm

/-- At offset zero, the remainder is the original finite index. -/
@[simp] theorem addFinMod_zero (k : Fin d) : addFinMod 0 k = k :=
  (addFinDiv_addFinMod_unique 0 k (m := 0) (j := k) (by simp)).2.symm

/-- The remainder and quotient together determine the finite index at a fixed offset. -/
theorem addFinMod_addFinDiv_injective (a : ℤ) :
    Function.Injective fun k : Fin d ↦ (addFinMod a k, addFinDiv a k) := by
  intro k l h
  obtain ⟨hmod, hdiv⟩ := Prod.mk.inj h
  have hk := addFinDiv_mul_add_addFinMod a k
  rw [hmod, hdiv, addFinDiv_mul_add_addFinMod] at hk
  exact Fin.ext (by omega)

open scoped Fin.CommRing

/-- Translating an index and taking the remainder is addition in the finite ring. -/
theorem addFinMod_eq_add_intCast (a : ℤ) (i : Fin d) : addFinMod a i = i + (a : Fin d) := by
  have hc : i + (a : Fin d) = ((a + (i : ℤ) : ℤ) : Fin d) := by simp [add_comm]
  rw [hc]
  apply Fin.ext
  rw [Fin.val_intCast, ← coe_addFinMod, Int.toNat_natCast]

/-- The carry and cyclic index recover the translated integer, also for negative shifts. -/
theorem mul_ediv_add_val_add_intCast (a : ℤ) (i : Fin d) :
    (d : ℤ) * ((a + (i : ℤ)) / d) + ((i + (a : Fin d) : Fin d) : ℤ) = a + (i : ℤ) := by
  rw [← addFinMod_eq_add_intCast, ← addFinDiv_eq, mul_comm, addFinDiv_mul_add_addFinMod]

end Int
