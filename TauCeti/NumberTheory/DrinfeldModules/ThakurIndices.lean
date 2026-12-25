/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Thakur's index family and the `q`-indivisible indices

Fix a natural number `q`, in practice the size of the finite constant field. Among the
compositions of `w`, which index the multiple zeta values of weight `w` over `F_q[θ]`, three
families are singled out:

* `TauCeti.DrinfeldModules.thakurIndices q w`, Thakur's family `I^T_w`: every part is at most
  `q` and the last part is less than `q`;
* `TauCeti.DrinfeldModules.indivisibleIndices q w`, the Hoffman-type family `IND_w`: no part is
  divisible by `q`;
* `TauCeti.DrinfeldModules.smallEntryIndices q w`, the small-entry family `I^0_w`: every part is
  less than `q`.

The zeta values at `I^T_w` form a basis of the span of the multiple zeta values of weight `w`
(Thakur's basis conjecture, proved by Chang–Chen–Mishiba and by Im–Kim–Le–Ngo Dac–Pham), the
Carlitz multiple polylogarithm values at `IND_w` form another basis, and Ngo Dac proved that the
zeta values at `I^0_w` are linearly independent. Counting these bases needs the bijection below.

The main result is the block bijection
`TauCeti.DrinfeldModules.indivisibleIndicesEquivThakurIndices` between `IND_w` and `I^T_w`, for
`q > 0`. It replaces each part `h * q + r` with `0 < r < q` by the block of `h` parts `q`
followed by `r` (`TauCeti.DrinfeldModules.blockExpand`). Its inverse parses an index of
Thakur's family into maximal runs of `q` closed by a part less than `q`, and adds each run to
the part closing it (`TauCeti.DrinfeldModules.blockContract`). Since both families are sets of
compositions of the same `w`, the bijection preserves the weight.

We also show that `I^0_w` lies in `IND_w`, and also in `I^T_w` when `q > 0`, that `I^0` and
`IND` are closed under taking subwords (indeed, under passing to any index whose parts occur
among the parts of a member), and that the three families agree in weights `w ≤ q` when
`q > 0`. Thakur's family is not closed
under prefixes: for `q > 1`, the index `(q, 1)` lies in it while `(q)` does not.

## References

* T. Ngo Dac, *On Zagier–Hoffman's conjectures in positive characteristic*, Ann. of Math. 194
  (2021), §1.2, Theorem B, and §6, Lemma 6.1.
* C.-Y. Chang, Y.-T. Chen, Y. Mishiba, *On Thakur's basis conjecture for multiple zeta values
  in positive characteristic*, Forum Math. Pi 11 (2023), e26, arXiv:2205.09929, §2.1 and
  Proposition 2.1.1.
* B.-H. Im, H. Kim, K. N. Le, T. Ngo Dac, L. H. Pham, *Zagier–Hoffman's conjectures in positive
  characteristic*, arXiv:2205.07165, §1.3.2 and §§1.4.1–1.4.2.
-/

public section

namespace TauCeti.DrinfeldModules

open List

/-! ### The block expansion and its inverse on lists -/

/-- The block of an entry `a`: writing `a = h * q + r` with `r < q`, it is the list of `h`
entries `q` followed by `r`. For `q = 0` it is the singleton `[a]`. -/
def blockExpand (q a : ℕ) : List ℕ :=
  replicate (a / q) q ++ [a % q]

theorem blockExpand_def (q a : ℕ) : blockExpand q a = replicate (a / q) q ++ [a % q] :=
  (rfl)

/-- The entries of the block of `a` add up to `a`. -/
@[simp]
theorem sum_blockExpand (q a : ℕ) : (blockExpand q a).sum = a := by
  simp [blockExpand_def, Nat.div_add_mod']

/-- Expanding every entry of a list into its block preserves the sum. -/
@[simp]
theorem sum_flatMap_blockExpand (q : ℕ) (l : List ℕ) :
    (l.flatMap (blockExpand q)).sum = l.sum := by
  induction l <;> simp_all

/-- An entry below `q` is its own block. -/
theorem blockExpand_of_lt {q a : ℕ} (h : a < q) : blockExpand q a = [a] := by
  simp [blockExpand_def, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

/-- Adding `q` to an entry adds one entry `q` at the front of its block. -/
theorem blockExpand_add_self {q : ℕ} (hq : 0 < q) (a : ℕ) :
    blockExpand q (a + q) = q :: blockExpand q a := by
  simp [blockExpand_def, Nat.add_div_right a hq, replicate_succ]

/-- The block of `a = h * q + r` has `h + 1` entries. -/
@[simp]
theorem length_blockExpand (q a : ℕ) : (blockExpand q a).length = a / q + 1 := by
  simp [blockExpand_def]

/-- The entries of the block of `a` are `q`, present when `0 < q ≤ a`, and the remainder
`a % q`. -/
@[simp]
theorem mem_blockExpand {q a x : ℕ} :
    x ∈ blockExpand q a ↔ q ≠ 0 ∧ q ≤ a ∧ x = q ∨ x = a % q := by
  simp [blockExpand_def, and_assoc]

/-- The remainder `a % q` is the last entry of the block of `a`. -/
@[simp]
theorem getLast?_blockExpand (q a : ℕ) : (blockExpand q a).getLast? = some (a % q) := by
  simp [blockExpand_def]

/-- The inverse of the block expansion: reading from the right, every entry `q` is added to
the entry following it, and every other entry starts a new entry. Thus a list made of maximal
runs `q, …, q, r` with `r ≠ q` is sent to the list of the sums of its runs. Entries `q` that are
not followed by an entry different from `q` are dropped. -/
def blockContract (q : ℕ) (l : List ℕ) : List ℕ :=
  l.foldr (fun a t ↦ if a = q then t.modifyHead (· + q) else a :: t) []

@[simp]
theorem blockContract_nil (q : ℕ) : blockContract q [] = [] :=
  (rfl)

theorem blockContract_cons (q a : ℕ) (l : List ℕ) :
    blockContract q (a :: l) =
      if a = q then (blockContract q l).modifyHead (· + q) else a :: blockContract q l :=
  (rfl)

@[simp]
theorem blockContract_cons_self (q : ℕ) (l : List ℕ) :
    blockContract q (q :: l) = (blockContract q l).modifyHead (· + q) := by
  simp [blockContract_cons]

@[simp]
theorem blockContract_cons_of_ne {q a : ℕ} (h : a ≠ q) (l : List ℕ) :
    blockContract q (a :: l) = a :: blockContract q l := by
  simp [blockContract_cons, h]

/-- A run of `h` entries `q` closed by an entry `r ≠ q` contracts to `r + h * q`. -/
theorem blockContract_replicate_append_cons {q r : ℕ} (hr : r ≠ q) (h : ℕ) (l : List ℕ) :
    blockContract q (replicate h q ++ r :: l) = (r + h * q) :: blockContract q l := by
  induction h with
  | zero => simp [hr]
  | succ h ih => simp [replicate_succ, ih, Nat.succ_mul, Nat.add_assoc]

/-- Contracting a block followed by any list recovers the entry of the block, for `q > 0`. -/
theorem blockContract_blockExpand_append {q : ℕ} (hq : 0 < q) (a : ℕ) (l : List ℕ) :
    blockContract q (blockExpand q a ++ l) = a :: blockContract q l := by
  rw [blockExpand_def, append_assoc, singleton_append,
    blockContract_replicate_append_cons (Nat.mod_lt a hq).ne, Nat.mod_add_div']

/-- For `q > 0`, the contraction is a left inverse of the block expansion on all lists. -/
@[simp]
theorem blockContract_flatMap_blockExpand {q : ℕ} (hq : 0 < q) (l : List ℕ) :
    blockContract q (l.flatMap (blockExpand q)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [flatMap_cons, blockContract_blockExpand_append hq, ih]

/-- The block expansion is a left inverse of the contraction on every list whose entries are at
most `q` and whose last entry (zero for the empty list) is less than `q`. -/
theorem flatMap_blockExpand_blockContract {q : ℕ} {l : List ℕ}
    (hle : ∀ a ∈ l, a ≤ q) (hlast : l.getLast?.getD 0 < q) :
    (blockContract q l).flatMap (blockExpand q) = l := by
  have hq : 0 < q := (Nat.zero_le _).trans_lt hlast
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [forall_mem_cons] at hle
    rcases l with _ | ⟨b, l⟩
    · have ha : a < q := by simpa using hlast
      simp [ha.ne, blockExpand_of_lt ha]
    · have hlast' : (b :: l).getLast?.getD 0 < q := by simpa [getLast?_cons] using hlast
      specialize ih hle.2 hlast'
      by_cases ha : a = q
      · subst ha
        obtain ⟨c, t, hct⟩ : ∃ c t, blockContract a (b :: l) = c :: t := by
          rcases h : blockContract a (b :: l) with _ | ⟨c, t⟩
          · simp [h] at ih
          · exact ⟨c, t, rfl⟩
        simp only [hct, flatMap_cons] at ih
        simp [hct, blockExpand_add_self hq, ih]
      · rw [blockContract_cons_of_ne ha, flatMap_cons,
          blockExpand_of_lt (lt_of_le_of_ne hle.1 ha), ih, singleton_append]

/-! ### The three index families -/

variable {q w : ℕ}

variable (q w) in
/-- Thakur's family `I^T_w` of indices of weight `w`: every part is at most `q`, and the last
part is less than `q`. The empty composition, whose last part counts as zero, belongs to it
exactly when `q > 0`. -/
def thakurIndices : Set (Composition w) :=
  {s | (∀ a ∈ s.blocks, a ≤ q) ∧ s.blocks.getLast?.getD 0 < q}

variable (q w) in
/-- The Hoffman-type family `IND_w` of indices of weight `w` with no part divisible by `q`. -/
def indivisibleIndices : Set (Composition w) :=
  {s | ∀ a ∈ s.blocks, ¬q ∣ a}

variable (q w) in
/-- The small-entry family `I^0_w` of indices of weight `w` with every part less than `q`. -/
def smallEntryIndices : Set (Composition w) :=
  {s | ∀ a ∈ s.blocks, a < q}

@[simp]
theorem mem_thakurIndices {s : Composition w} :
    s ∈ thakurIndices q w ↔ (∀ a ∈ s.blocks, a ≤ q) ∧ s.blocks.getLast?.getD 0 < q :=
  Iff.rfl

@[simp]
theorem mem_indivisibleIndices {s : Composition w} :
    s ∈ indivisibleIndices q w ↔ ∀ a ∈ s.blocks, ¬q ∣ a :=
  Iff.rfl

@[simp]
theorem mem_smallEntryIndices {s : Composition w} :
    s ∈ smallEntryIndices q w ↔ ∀ a ∈ s.blocks, a < q :=
  Iff.rfl

instance : DecidablePred (· ∈ thakurIndices q w) :=
  fun _ ↦ decidable_of_iff' _ mem_thakurIndices

instance : DecidablePred (· ∈ indivisibleIndices q w) :=
  fun _ ↦ decidable_of_iff' _ mem_indivisibleIndices

instance : DecidablePred (· ∈ smallEntryIndices q w) :=
  fun _ ↦ decidable_of_iff' _ mem_smallEntryIndices

/-- Every index with all parts less than `q` has no part divisible by `q`. -/
theorem smallEntryIndices_subset_indivisibleIndices :
    smallEntryIndices q w ⊆ indivisibleIndices q w :=
  fun s hs a ha hdvd ↦ (hs a ha).not_ge (Nat.le_of_dvd (s.blocks_pos ha) hdvd)

/-- For `q > 0`, every index with all parts less than `q` lies in Thakur's family. -/
theorem smallEntryIndices_subset_thakurIndices (hq : 0 < q) :
    smallEntryIndices q w ⊆ thakurIndices q w := by
  intro s hs
  refine ⟨fun a ha ↦ (hs a ha).le, ?_⟩
  cases h : s.blocks.getLast? with
  | none => exact hq
  | some a => exact hs a (mem_of_getLast? h)

/-- An index of any weight whose parts are among those of an index with all parts less than `q`
has all parts less than `q`. This covers its consecutive subwords and, more generally, its
sublists. -/
theorem mem_smallEntryIndices_of_subset {v : ℕ} {s : Composition w} {t : Composition v}
    (hs : s ∈ smallEntryIndices q w) (h : t.blocks ⊆ s.blocks) : t ∈ smallEntryIndices q v :=
  fun a ha ↦ hs a (h ha)

/-- An index of any weight whose parts are among those of an index with no part divisible by `q`
has no part divisible by `q`. This covers its consecutive subwords and, more generally, its
sublists. -/
theorem mem_indivisibleIndices_of_subset {v : ℕ} {s : Composition w} {t : Composition v}
    (hs : s ∈ indivisibleIndices q w) (h : t.blocks ⊆ s.blocks) :
    t ∈ indivisibleIndices q v :=
  fun a ha ↦ hs a (h ha)

/-- In weights `w ≤ q`, an index has all parts less than `q` exactly when no part is divisible
by `q`. -/
theorem smallEntryIndices_eq_indivisibleIndices (hw : w ≤ q) :
    smallEntryIndices q w = indivisibleIndices q w := by
  refine smallEntryIndices_subset_indivisibleIndices.antisymm fun s hs a ha ↦ ?_
  exact lt_of_le_of_ne ((s.blocks_le ha).trans hw) fun h ↦ hs a ha (h ▸ dvd_rfl)

/-- In weights `w ≤ q` with `q > 0`, Thakur's family is the family of indices with all parts
less than `q`: a part equal to `q` would be the whole index, hence its last part. -/
theorem thakurIndices_eq_smallEntryIndices (hq : 0 < q) (hw : w ≤ q) :
    thakurIndices q w = smallEntryIndices q w := by
  refine Set.Subset.antisymm (fun s hs a ha ↦ ?_) (smallEntryIndices_subset_thakurIndices hq)
  refine lt_of_le_of_ne (hs.1 a ha) fun haq ↦ ?_
  obtain ⟨l₁, l₂, hl⟩ := append_of_mem ha
  have hsum := s.blocks_sum
  rw [hl, sum_append, sum_cons] at hsum
  have hle := s.blocks_le ha
  have h₂ : l₂ = [] := by
    refine eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ?_
    have := s.blocks_pos (hl ▸ mem_append_right l₁ (mem_cons_of_mem a hb))
    have := le_sum_of_mem hb
    omega
  have hlast := hs.2
  simp [hl, h₂] at hlast
  omega

/-! ### The block bijection -/

/-- The block expansion of the parts of an index with no part divisible by `q > 0` has
positive parts, all at most `q`, and last part less than `q`. -/
private theorem flatMap_blockExpand_spec (hq : 0 < q) {l : List ℕ} (hl : ∀ a ∈ l, ¬q ∣ a) :
    (∀ x ∈ l.flatMap (blockExpand q), 0 < x ∧ x ≤ q) ∧
      (l.flatMap (blockExpand q)).getLast?.getD 0 < q := by
  have hmod (a : ℕ) (ha : a ∈ l) : 0 < a % q :=
    Nat.pos_of_ne_zero fun h ↦ hl a ha (Nat.dvd_of_mod_eq_zero h)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hx⟩ := mem_flatMap.mp hx
    rcases mem_blockExpand.mp hx with ⟨-, -, rfl⟩ | rfl
    · exact ⟨hq, le_rfl⟩
    · exact ⟨hmod a ha, (Nat.mod_lt a hq).le⟩
  · rcases eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
    · exact hq
    · simp [flatMap_append, Nat.mod_lt a hq]

/-- The contraction of the parts of an index in Thakur's family has positive parts, none of them
divisible by `q`. -/
private theorem blockContract_spec {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a)
    (hle : ∀ a ∈ l, a ≤ q) (hlast : l.getLast?.getD 0 < q) :
    ∀ b ∈ blockContract q l, 0 < b ∧ ¬q ∣ b := by
  intro b hb
  have hmem : b % q ∈ (blockContract q l).flatMap (blockExpand q) :=
    mem_flatMap.mpr ⟨b, hb, by simp⟩
  rw [flatMap_blockExpand_blockContract hle hlast] at hmem
  have hmod := (hpos _ hmem).ne'
  exact ⟨Nat.pos_of_ne_zero fun h ↦ hmod (by simp [h]), fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h)⟩

/-- The block bijection `ι` from the indices of weight `w` with no part divisible by `q` to
Thakur's family `I^T_w`, for `q > 0`. It replaces each part `h * q + r` with `0 < r < q` by `h`
parts `q` followed by `r`; its inverse adds every part `q` to the part following it. -/
def indivisibleIndicesEquivThakurIndices (hq : 0 < q) (w : ℕ) :
    indivisibleIndices q w ≃ thakurIndices q w where
  toFun s :=
    ⟨⟨s.val.blocks.flatMap (blockExpand q),
      fun hx ↦ ((flatMap_blockExpand_spec hq s.property).1 _ hx).1,
      by rw [sum_flatMap_blockExpand, s.val.blocks_sum]⟩,
      fun x hx ↦ ((flatMap_blockExpand_spec hq s.property).1 x hx).2,
      (flatMap_blockExpand_spec hq s.property).2⟩
  invFun s :=
    ⟨⟨blockContract q s.val.blocks,
      fun hb ↦ (blockContract_spec (fun _ ↦ s.val.blocks_pos) s.property.1 s.property.2 _ hb).1,
      by
        rw [← sum_flatMap_blockExpand q,
          flatMap_blockExpand_blockContract s.property.1 s.property.2, s.val.blocks_sum]⟩,
      fun b hb ↦
        (blockContract_spec (fun _ ↦ s.val.blocks_pos) s.property.1 s.property.2 b hb).2⟩
  left_inv s := Subtype.ext (Composition.ext (blockContract_flatMap_blockExpand hq _))
  right_inv s :=
    Subtype.ext (Composition.ext (flatMap_blockExpand_blockContract s.property.1 s.property.2))

@[simp]
theorem blocks_indivisibleIndicesEquivThakurIndices_apply (hq : 0 < q)
    (s : indivisibleIndices q w) :
    (indivisibleIndicesEquivThakurIndices hq w s : Composition w).blocks =
      s.val.blocks.flatMap (blockExpand q) :=
  (rfl)

@[simp]
theorem blocks_indivisibleIndicesEquivThakurIndices_symm_apply (hq : 0 < q)
    (s : thakurIndices q w) :
    ((indivisibleIndicesEquivThakurIndices hq w).symm s : Composition w).blocks =
      blockContract q s.val.blocks :=
  (rfl)

end TauCeti.DrinfeldModules
