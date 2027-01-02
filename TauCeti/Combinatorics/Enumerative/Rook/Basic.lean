/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Nat.Choose.Basic

/-!
# Rook numbers and rook polynomials of boards

A board is a finite set `B : Finset (α × β)` of cells, with rows in `α` and columns in `β`. A set
of cells is *nonattacking* if no two of its cells share a row or a column, and the rook number
`r_k(B)` is the number of nonattacking sets of `k` cells of `B`, that is, the number of ways to
place `k` rooks on `B` with no two attacking each other. The rook polynomial of `B` is
`∑_k r_k(B) x^k`.

Rook numbers count permutations with restricted positions: by inclusion–exclusion, they determine
the number of permutations whose graph meets a given board in a given number of cells.

## Main definitions

* `Finset.IsNonattacking C`: the two projections are injective on the set of cells `C`.
* `Finset.rookNumber B k`: the number of nonattacking sets of `k` cells of `B`.
* `Finset.rookPolynomial R B`: the polynomial over `R` whose `k`-th coefficient is `r_k(B)`.

## Main results

* `Finset.rookNumber_map_prodMap`, `Finset.rookNumber_map_prodComm`: rook numbers do not change
  under injective relabellings of the rows and of the columns, or when rows and columns are
  exchanged.
* `Finset.rookNumber_succ_eq`: the cell recurrence, according to whether a given cell is used;
  `Finset.rookPolynomial_eq_add_X_mul` is its polynomial form.
* `Finset.rookNumber_succ_eq_add_sum_row`, `Finset.rookNumber_succ_eq_add_sum_column`: the row and
  column recurrences, according to which cell of a given row or column is used, if any.
* `Finset.rookNumber_succ_add_mul_eq_of_column`, `Finset.rookNumber_succ_add_mul_eq_of_row`: their
  closed forms for a column which meets every row of the board, or a row which meets every column.
* `Finset.rookNumber_product`: a rectangle with `m` rows and `n` columns has
  `r_k = C(m, k) C(n, k) k!`.
* `Finset.rookPolynomial_union`: the rook polynomial is multiplicative on boards which share no row
  and no column.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.3.
* I. Kaplansky and J. Riordan, *The problem of the rooks and its applications*, Duke Math. J. 13
  (1946), 259–268.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). The following statements, and some of
  their proofs, are adapted from it: in `EnumerativeCombinatorics/Definitions.lean`,
  `IsNonattacking` (here `Finset.isNonattacking_iff`), `rookNumber` and `rookPolynomial`; in
  `EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean`, `rookNumber_zero`,
  `rookNumber_one`, `rookNumber_eq_zero_of_card_lt`, `rookNumber_ferrersBoard_eq_zero` (here for
  any board, `Finset.rookNumber_eq_zero_of_card_image_fst_lt`), `coeff_rookPolynomial`,
  `isNonattacking_map_iff`, `rookNumber_map`, `IsNonattacking.injOn_fst` and
  `IsNonattacking.injOn_snd`; and in
  `EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean`, `IsNonattacking.insert`.
-/

public section

open Polynomial

namespace Finset

variable {α β α' β' : Type*}

/-! ### Nonattacking sets of cells -/

/-- A set of cells is nonattacking if no two of its cells lie in the same row or in the same
column: both projections are injective on it. -/
def IsNonattacking (C : Finset (α × β)) : Prop :=
  Set.InjOn Prod.fst (C : Set (α × β)) ∧ Set.InjOn Prod.snd (C : Set (α × β))

theorem isNonattacking_def {C : Finset (α × β)} :
    C.IsNonattacking ↔
      Set.InjOn Prod.fst (C : Set (α × β)) ∧ Set.InjOn Prod.snd (C : Set (α × β)) :=
  Iff.rfl

/-- A set of cells is nonattacking if and only if any two distinct cells of it lie in different
rows and in different columns. -/
theorem isNonattacking_iff {C : Finset (α × β)} :
    C.IsNonattacking ↔ ∀ c ∈ C, ∀ d ∈ C, c ≠ d → c.1 ≠ d.1 ∧ c.2 ≠ d.2 := by
  simp only [isNonattacking_def, Set.InjOn, mem_coe]
  grind

instance [DecidableEq α] [DecidableEq β] (C : Finset (α × β)) : Decidable C.IsNonattacking :=
  decidable_of_iff _ isNonattacking_iff.symm

theorem IsNonattacking.injOn_fst {C : Finset (α × β)} (hC : C.IsNonattacking) :
    Set.InjOn Prod.fst (C : Set (α × β)) :=
  hC.1

theorem IsNonattacking.injOn_snd {C : Finset (α × β)} (hC : C.IsNonattacking) :
    Set.InjOn Prod.snd (C : Set (α × β)) :=
  hC.2

theorem IsNonattacking.mono {C D : Finset (α × β)} (hD : D.IsNonattacking) (h : C ⊆ D) :
    C.IsNonattacking :=
  ⟨hD.injOn_fst.mono (coe_subset.2 h), hD.injOn_snd.mono (coe_subset.2 h)⟩

@[simp]
theorem isNonattacking_empty : (∅ : Finset (α × β)).IsNonattacking := by
  simp [isNonattacking_def]

@[simp]
theorem isNonattacking_singleton (c : α × β) : ({c} : Finset (α × β)).IsNonattacking := by
  simp [isNonattacking_def]

/-- Adding a new cell `c` to `C` gives a nonattacking set if and only if `C` is nonattacking and
has no cell in the row or in the column of `c`. -/
theorem isNonattacking_insert [DecidableEq α] [DecidableEq β] {C : Finset (α × β)} {c : α × β}
    (hc : c ∉ C) :
    (insert c C).IsNonattacking ↔ C.IsNonattacking ∧ ∀ d ∈ C, d.1 ≠ c.1 ∧ d.2 ≠ c.2 := by
  simp only [isNonattacking_iff, mem_insert]
  grind

/-- Relabelling the rows and the columns injectively preserves and reflects being nonattacking. -/
@[simp]
theorem isNonattacking_map_prodMap (f : α ↪ α') (g : β ↪ β') {C : Finset (α × β)} :
    (C.map (f.prodMap g)).IsNonattacking ↔ C.IsNonattacking := by
  simp [isNonattacking_iff, Prod.ext_iff]

/-- Exchanging rows and columns preserves and reflects being nonattacking. -/
@[simp]
theorem isNonattacking_map_prodComm {C : Finset (α × β)} :
    (C.map (Equiv.prodComm α β).toEmbedding).IsNonattacking ↔ C.IsNonattacking := by
  simp only [isNonattacking_iff, forall_mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap, Prod.swap_injective.ne_iff, and_comm]

/-- If the row and column labels agree at every cell of `C` and each labelling is injective
on the rows or columns occupied by `C`, then `C` is nonattacking. -/
theorem isNonattacking_of_forall_apply_eq {γ : Type*} {C : Finset (α × β)}
    {f : α → γ} {g : β → γ}
    (hf : Set.InjOn f (Prod.fst '' (C : Set (α × β))))
    (hg : Set.InjOn g (Prod.snd '' (C : Set (α × β))))
    (hC : ∀ c ∈ C, f c.1 = g c.2) : C.IsNonattacking := by
  constructor <;> intro c hc d hd h
  · refine Prod.ext h (hg ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ ?_)
    rw [← hC c hc, ← hC d hd, h]
  · refine Prod.ext (hf ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ ?_) h
    rw [hC c hc, hC d hd, h]

/-- The cells of `B` with matching row and column labels are nonattacking if the row labels
are distinct on the rows of those cells and the column labels are distinct on their columns. -/
theorem isNonattacking_filter_apply_eq {γ : Type*} (B : Finset (α × β))
    {f : α → γ} {g : β → γ} [DecidablePred fun c : α × β ↦ f c.1 = g c.2]
    (hf : Set.InjOn f (Prod.fst '' (↑{c ∈ B | f c.1 = g c.2} : Set (α × β))))
    (hg : Set.InjOn g (Prod.snd '' (↑{c ∈ B | f c.1 = g c.2} : Set (α × β)))) :
    {c ∈ B | f c.1 = g c.2}.IsNonattacking :=
  isNonattacking_of_forall_apply_eq hf hg fun _ hc ↦ (mem_filter.1 hc).2

/-! ### Rook numbers -/

/-- The rook number `r_k(B)`: the number of nonattacking sets of `k` cells of the board `B`. -/
noncomputable def rookNumber (B : Finset (α × β)) (k : ℕ) : ℕ :=
  Nat.card {C : Finset (α × β) // C ⊆ B ∧ #C = k ∧ C.IsNonattacking}

theorem rookNumber_def (B : Finset (α × β)) (k : ℕ) :
    B.rookNumber k = Nat.card {C : Finset (α × β) // C ⊆ B ∧ #C = k ∧ C.IsNonattacking} :=
  (rfl)

/-- The rook number `r_k(B)` as the cardinality of a finset of sets of cells. -/
theorem rookNumber_eq_card_filter [DecidablePred (IsNonattacking (α := α) (β := β))]
    (B : Finset (α × β)) (k : ℕ) :
    B.rookNumber k = #{C ∈ B.powersetCard k | C.IsNonattacking} :=
  Nat.subtype_card _ fun C ↦ by simp [mem_powersetCard, and_assoc]

/-- A larger board has at least as many placements of `k` rooks. -/
theorem rookNumber_mono {B B' : Finset (α × β)} (h : B ⊆ B') (k : ℕ) :
    B.rookNumber k ≤ B'.rookNumber k := by
  classical
  rw [rookNumber_eq_card_filter, rookNumber_eq_card_filter]
  exact card_le_card (filter_subset_filter _ (powersetCard_mono h))

/-- There is one way to place no rooks. -/
@[simp]
theorem rookNumber_zero (B : Finset (α × β)) : B.rookNumber 0 = 1 := by
  classical
  simp [rookNumber_eq_card_filter, filter_singleton]

/-- The number of ways to place one rook on a board is its number of cells. -/
@[simp]
theorem rookNumber_one (B : Finset (α × β)) : B.rookNumber 1 = #B := by
  classical
  rw [rookNumber_eq_card_filter, filter_true_of_mem, card_powersetCard, Nat.choose_one_right]
  intro C hC
  obtain ⟨c, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hC).2
  exact isNonattacking_singleton c

/-- A board has no nonattacking set with more cells than the number of rows it meets. -/
theorem rookNumber_eq_zero_of_card_image_fst_lt [DecidableEq α] {B : Finset (α × β)} {k : ℕ}
    (hk : #(B.image Prod.fst) < k) : B.rookNumber k = 0 := by
  classical
  rw [rookNumber_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  intro C hC hna
  obtain ⟨hCB, rfl⟩ := mem_powersetCard.1 hC
  rw [← card_image_of_injOn hna.injOn_fst] at hk
  exact hk.not_ge (card_le_card (image_subset_image hCB))

/-- A board has no nonattacking set with more cells than it has itself. -/
theorem rookNumber_eq_zero_of_card_lt {B : Finset (α × β)} {k : ℕ} (hk : #B < k) :
    B.rookNumber k = 0 := by
  classical
  exact rookNumber_eq_zero_of_card_image_fst_lt (card_image_le.trans_lt hk)

/-- The empty board has only the empty placement. -/
@[simp]
theorem rookNumber_empty (k : ℕ) :
    (∅ : Finset (α × β)).rookNumber k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · rw [hk, rookNumber_zero]
  · exact rookNumber_eq_zero_of_card_lt (by simpa [Nat.pos_iff_ne_zero] using hk)

/-- Rook numbers are invariant under an embedding of the cells which preserves and reflects being
nonattacking. -/
private theorem rookNumber_map_of_iff (e : α × β ↪ α' × β')
    (he : ∀ C : Finset (α × β), (C.map e).IsNonattacking ↔ C.IsNonattacking)
    (B : Finset (α × β)) (k : ℕ) : (B.map e).rookNumber k = B.rookNumber k := by
  classical
  rw [rookNumber_eq_card_filter, rookNumber_eq_card_filter, powersetCard_map, filter_map, card_map]
  refine congrArg card (filter_congr fun C _ ↦ ?_)
  rw [Function.comp_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, he]

/-- Relabelling the rows and the columns injectively does not change the rook numbers. -/
@[simp]
theorem rookNumber_map_prodMap (f : α ↪ α') (g : β ↪ β') (B : Finset (α × β)) (k : ℕ) :
    (B.map (f.prodMap g)).rookNumber k = B.rookNumber k :=
  rookNumber_map_of_iff _ (fun _ ↦ isNonattacking_map_prodMap f g) B k

/-- Exchanging rows and columns does not change the rook numbers. -/
@[simp]
theorem rookNumber_map_prodComm (B : Finset (α × β)) (k : ℕ) :
    (B.map (Equiv.prodComm α β).toEmbedding).rookNumber k = B.rookNumber k :=
  rookNumber_map_of_iff _ (fun _ ↦ isNonattacking_map_prodComm) B k

/-- A board has no nonattacking set with more cells than the number of columns it meets. -/
theorem rookNumber_eq_zero_of_card_image_snd_lt [DecidableEq β] {B : Finset (α × β)} {k : ℕ}
    (hk : #(B.image Prod.snd) < k) : B.rookNumber k = 0 := by
  classical
  rw [← rookNumber_map_prodComm]
  refine rookNumber_eq_zero_of_card_image_fst_lt ?_
  simpa [map_eq_image, image_image, Function.comp_def] using hk

/-! ### Recurrences -/

section Recurrence

variable [DecidableEq α] [DecidableEq β]

/-- The cell recurrence: `k + 1` nonattacking rooks on `B` either avoid the cell `c` of `B`, or
consist of a rook on `c` and `k` nonattacking rooks on the cells of `B` in neither the row nor the
column of `c`. -/
theorem rookNumber_succ_eq (B : Finset (α × β)) {c : α × β} (hc : c ∈ B) (k : ℕ) :
    B.rookNumber (k + 1) = (B.erase c).rookNumber (k + 1) +
      {d ∈ B | d.1 ≠ c.1 ∧ d.2 ≠ c.2}.rookNumber k := by
  -- The placements using `c` arise by adding `c` to the placements in the second board.
  have hset : {C ∈ (B.erase c).powersetCard k | (insert c C).IsNonattacking} =
      {C ∈ {d ∈ B | d.1 ≠ c.1 ∧ d.2 ≠ c.2}.powersetCard k | C.IsNonattacking} := by
    ext C
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_erase]
    constructor
    · rintro ⟨⟨hCB, hk⟩, hna⟩
      have h := (isNonattacking_insert fun hcC ↦ (hCB hcC).1 rfl).1 hna
      exact ⟨⟨fun d hd ↦ ⟨(hCB hd).2, h.2 d hd⟩, hk⟩, h.1⟩
    · rintro ⟨⟨hCB, hk⟩, hna⟩
      have hcC : c ∉ C := fun hcC ↦ (hCB hcC).2.1 rfl
      exact ⟨⟨fun d hd ↦ ⟨fun h ↦ hcC (h ▸ hd), (hCB hd).1⟩, hk⟩,
        (isNonattacking_insert hcC).2 ⟨hna, fun d hd ↦ (hCB hd).2⟩⟩
  conv_lhs => rw [← insert_erase hc]
  simp only [rookNumber_eq_card_filter, ← hset, card_filter]
  exact sum_powersetCard_succ_insert (notMem_erase c B) k _

/-- The row recurrence: `k + 1` nonattacking rooks on `B` either avoid the row `a`, or consist of a
rook on a cell `c` of `B` in that row and `k` nonattacking rooks on the cells of `B` in neither the
row nor the column of `c`. -/
theorem rookNumber_succ_eq_add_sum_row (B : Finset (α × β)) (a : α) (k : ℕ) :
    B.rookNumber (k + 1) = {d ∈ B | d.1 ≠ a}.rookNumber (k + 1) +
      ∑ c ∈ B with c.1 = a, {d ∈ B | d.1 ≠ a ∧ d.2 ≠ c.2}.rookNumber k := by
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases {c ∈ B | c.1 = a}.eq_empty_or_nonempty with h | ⟨c, hc⟩
    · rw [h, sum_empty, add_zero, filter_true_of_mem (filter_eq_empty_iff.1 h)]
    · obtain ⟨hcB, rfl⟩ := mem_filter.1 hc
      have herase (q : α × β → Prop) [DecidablePred q] :
          {d ∈ B.erase c | d.1 ≠ c.1 ∧ q d} = {d ∈ B | d.1 ≠ c.1 ∧ q d} := by
        rw [filter_erase, erase_eq_of_notMem (by simp)]
      have herase' : {d ∈ B.erase c | d.1 ≠ c.1} = {d ∈ B | d.1 ≠ c.1} := by
        simpa using herase fun _ ↦ True
      rw [rookNumber_succ_eq B hcB, ih _ (erase_ssubset hcB), herase', filter_erase,
        ← add_sum_erase _ _ hc]
      simp only [herase]
      ring

/-- The column recurrence: `k + 1` nonattacking rooks on `B` either avoid the column `b`, or consist
of a rook on a cell `c` of `B` in that column and `k` nonattacking rooks on the cells of `B` in
neither the row nor the column of `c`. -/
theorem rookNumber_succ_eq_add_sum_column (B : Finset (α × β)) (b : β) (k : ℕ) :
    B.rookNumber (k + 1) = {d ∈ B | d.2 ≠ b}.rookNumber (k + 1) +
      ∑ c ∈ B with c.2 = b, {d ∈ B | d.1 ≠ c.1 ∧ d.2 ≠ b}.rookNumber k := by
  rw [← rookNumber_map_prodComm, rookNumber_succ_eq_add_sum_row _ b]
  simp only [filter_map, Function.comp_def, sum_map, rookNumber_map_prodComm,
    Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  exact congrArg _ <| sum_congr rfl fun c _ ↦
    congrArg (rookNumber · k) (filter_congr fun d _ ↦ and_comm)

omit [DecidableEq β] in
/-- Deleting each row in turn: if `s` contains every row that `B` meets, then each placement of `k`
nonattacking rooks on `B` survives the deletion of the `#s - k` rows of `s` that it does not use.
The identity is stated without subtraction. -/
theorem sum_rookNumber_filter_fst_ne_add (B : Finset (α × β)) {s : Finset α}
    (hs : ∀ c ∈ B, c.1 ∈ s) (k : ℕ) :
    ∑ a ∈ s, {d ∈ B | d.1 ≠ a}.rookNumber k + k * B.rookNumber k = #s * B.rookNumber k := by
  classical
  -- Count the pairs of a placement and a row of `s` that it does not use.
  have hrow (a : α) : {d ∈ B | d.1 ≠ a}.rookNumber k =
      ∑ C ∈ B.powersetCard k with C.IsNonattacking, if a ∉ C.image Prod.fst then 1 else 0 := by
    rw [rookNumber_eq_card_filter, ← card_filter, filter_filter]
    congr 1
    ext C
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_image]
    grind
  have hplacement : ∀ C ∈ {C ∈ B.powersetCard k | C.IsNonattacking},
      (∑ a ∈ s, if a ∉ C.image Prod.fst then 1 else 0) + k = #s := by
    intro C hC
    obtain ⟨hC, hna⟩ := mem_filter.1 hC
    obtain ⟨hCB, rfl⟩ := mem_powersetCard.1 hC
    rw [← card_filter, filter_notMem_eq_sdiff, ← card_image_of_injOn hna.injOn_fst]
    exact card_sdiff_add_card_eq_card (image_subset_iff.2 fun c hc ↦ hs c (hCB hc))
  simp only [hrow]
  rw [sum_comm, rookNumber_eq_card_filter, mul_comm k, ← smul_eq_mul, ← sum_const,
    ← sum_add_distrib, sum_congr rfl hplacement, sum_const, smul_eq_mul, mul_comm]

omit [DecidableEq α] in
/-- Deleting each column in turn: if `t` contains every column that `B` meets, then each placement
of `k` nonattacking rooks on `B` survives the deletion of the `#t - k` columns of `t` that it does
not use. The identity is stated without subtraction. -/
theorem sum_rookNumber_filter_snd_ne_add (B : Finset (α × β)) {t : Finset β}
    (ht : ∀ c ∈ B, c.2 ∈ t) (k : ℕ) :
    ∑ b ∈ t, {d ∈ B | d.2 ≠ b}.rookNumber k + k * B.rookNumber k = #t * B.rookNumber k := by
  have h := sum_rookNumber_filter_fst_ne_add (B.map (Equiv.prodComm α β).toEmbedding) (s := t)
    (by simpa using fun b a hab ↦ ht (a, b) hab) k
  have hfilter (b : β) : {d ∈ B.map (Equiv.prodComm α β).toEmbedding | d.1 ≠ b} =
      {d ∈ B | d.2 ≠ b}.map (Equiv.prodComm α β).toEmbedding := by
    ext ⟨b', a'⟩
    simp [and_comm]
  simpa only [hfilter, rookNumber_map_prodComm] using h

/-- The column recurrence for a full column: if the column `b` of `B` has a cell in every row that
`B` meets, then `k` nonattacking rooks outside that column leave all but `k` of its cells free. The
identity is stated without subtraction. -/
theorem rookNumber_succ_add_mul_eq_of_column (B : Finset (α × β)) {b : β}
    (hb : ∀ c ∈ B, (c.1, b) ∈ B) (k : ℕ) :
    B.rookNumber (k + 1) + k * {d ∈ B | d.2 ≠ b}.rookNumber k =
      {d ∈ B | d.2 ≠ b}.rookNumber (k + 1) +
        #(B.image Prod.fst) * {d ∈ B | d.2 ≠ b}.rookNumber k := by
  have hcolumn : {c ∈ B | c.2 = b} = B.image Prod.fst ×ˢ {b} := by
    ext ⟨a, b'⟩
    simp only [mem_filter, mem_product, mem_image, mem_singleton, Prod.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun h ↦ ⟨⟨b', h.1⟩, h.2⟩, fun ⟨⟨b'', h⟩, hb'⟩ ↦ ⟨hb' ▸ hb _ h, hb'⟩⟩
  rw [rookNumber_succ_eq_add_sum_column B b, hcolumn, sum_product, add_assoc,
    ← sum_rookNumber_filter_fst_ne_add {d ∈ B | d.2 ≠ b}
      (fun c hc ↦ mem_image_of_mem _ (mem_filter.1 hc).1)]
  simp only [sum_singleton, filter_filter, and_comm]

/-- The row recurrence for a full row: if the row `a` of `B` has a cell in every column that `B`
meets, then `k` nonattacking rooks outside that row leave all but `k` of its cells free. The
identity is stated without subtraction. -/
theorem rookNumber_succ_add_mul_eq_of_row (B : Finset (α × β)) {a : α}
    (ha : ∀ c ∈ B, (a, c.2) ∈ B) (k : ℕ) :
    B.rookNumber (k + 1) + k * {d ∈ B | d.1 ≠ a}.rookNumber k =
      {d ∈ B | d.1 ≠ a}.rookNumber (k + 1) +
        #(B.image Prod.snd) * {d ∈ B | d.1 ≠ a}.rookNumber k := by
  have h := rookNumber_succ_add_mul_eq_of_column (B.map (Equiv.prodComm α β).toEmbedding) (b := a)
    (by simpa using fun b a' hab ↦ ha (a', b) hab) k
  have hfilter : {d ∈ B.map (Equiv.prodComm α β).toEmbedding | d.2 ≠ a} =
      {d ∈ B | d.1 ≠ a}.map (Equiv.prodComm α β).toEmbedding := by
    ext ⟨b', a'⟩
    simp [and_comm]
  have himage : (B.map (Equiv.prodComm α β).toEmbedding).image Prod.fst = B.image Prod.snd := by
    simp [map_eq_image, image_image, Function.comp_def]
  simpa only [hfilter, himage, rookNumber_map_prodComm] using h

end Recurrence

/-- A rectangle with `m` rows and `n` columns has `C(m, k) C(n, k) k!` nonattacking sets of `k`
cells: there are `k!` of them for each choice of the `k` rows and the `k` columns. -/
@[simp]
theorem rookNumber_product (s : Finset α) (t : Finset β) (k : ℕ) :
    (s ×ˢ t).rookNumber k = (#s).choose k * (#t).choose k * k.factorial := by
  classical
  induction s using Finset.induction_on generalizing t k with
  | empty => cases k <;> simp
  | insert a s ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hrow : {c ∈ insert a s ×ˢ t | c.1 = a} = {a} ×ˢ t := by
        grind
      have hrest : {c ∈ insert a s ×ˢ t | c.1 ≠ a} = s ×ˢ t := by
        grind
      have hminor (b : β) : {c ∈ insert a s ×ˢ t | c.1 ≠ a ∧ c.2 ≠ b} = s ×ˢ t.erase b := by
        grind
      have hsum : ∑ c ∈ ({a} : Finset α) ×ˢ t, (s ×ˢ t.erase c.2).rookNumber k =
          #t * ((#s).choose k * (#t - 1).choose k * k.factorial) := by
        rw [sum_congr rfl fun c hc ↦ by rw [ih, card_erase_of_mem (mem_product.1 hc).2]]
        simp
      have hchoose : #t * (#t - 1).choose k = (#t).choose (k + 1) * (k + 1) := by
        simpa [mul_comm] using (Nat.descFactorial_mul_choose (Nat.succ_pos k) #t).symm
      rw [rookNumber_succ_eq_add_sum_row _ a, hrow, hrest]
      simp only [hminor]
      rw [hsum, ih, card_insert_of_notMem ha, Nat.choose_succ_succ', Nat.factorial_succ]
      linear_combination (#s).choose k * k.factorial * hchoose

/-- The rook numbers of the board of all cells. -/
@[simp]
theorem rookNumber_univ [Fintype α] [Fintype β] (k : ℕ) :
    (univ : Finset (α × β)).rookNumber k =
      (Fintype.card α).choose k * (Fintype.card β).choose k * k.factorial := by
  rw [← univ_product_univ, rookNumber_product, card_univ, card_univ]

/-! ### Rook polynomials -/

section Polynomial

variable (R : Type*) [Semiring R]

/-- The rook polynomial `∑_k r_k(B) x^k` of a board `B`, over a semiring `R`. -/
noncomputable def rookPolynomial (B : Finset (α × β)) : R[X] :=
  ∑ k ∈ range (#B + 1), (B.rookNumber k : R[X]) * X ^ k

theorem rookPolynomial_def (B : Finset (α × β)) :
    B.rookPolynomial R = ∑ k ∈ range (#B + 1), (B.rookNumber k : R[X]) * X ^ k :=
  (rfl)

/-- The coefficients of the rook polynomial are the rook numbers. -/
@[simp]
theorem coeff_rookPolynomial (B : Finset (α × β)) (k : ℕ) :
    (B.rookPolynomial R).coeff k = B.rookNumber k := by
  simp only [rookPolynomial_def, finsetSum_coeff, ← C_eq_natCast, coeff_C_mul_X_pow, sum_ite_eq,
    mem_range, Order.lt_add_one_iff, ite_eq_left_iff, not_le]
  intro hk
  rw [rookNumber_eq_zero_of_card_lt hk, Nat.cast_zero]

@[simp]
theorem rookPolynomial_empty : (∅ : Finset (α × β)).rookPolynomial R = 1 := by
  simp [rookPolynomial_def]

variable {R} in
/-- Rook polynomials over different semirings correspond under change of coefficients. -/
@[simp]
theorem map_rookPolynomial {S : Type*} [Semiring S] (f : R →+* S) (B : Finset (α × β)) :
    (B.rookPolynomial R).map f = B.rookPolynomial S := by
  ext k
  simp

/-- Relabelling the rows and the columns injectively does not change the rook polynomial. -/
@[simp]
theorem rookPolynomial_map_prodMap (f : α ↪ α') (g : β ↪ β') (B : Finset (α × β)) :
    (B.map (f.prodMap g)).rookPolynomial R = B.rookPolynomial R := by
  simp [rookPolynomial_def]

/-- Exchanging rows and columns does not change the rook polynomial. -/
@[simp]
theorem rookPolynomial_map_prodComm (B : Finset (α × β)) :
    (B.map (Equiv.prodComm α β).toEmbedding).rookPolynomial R = B.rookPolynomial R := by
  simp [rookPolynomial_def]

variable [DecidableEq α] [DecidableEq β]

/-- The cell recurrence for rook polynomials, according to whether there is a rook on the cell `c`
of `B`. -/
theorem rookPolynomial_eq_add_X_mul (B : Finset (α × β)) {c : α × β} (hc : c ∈ B) :
    B.rookPolynomial R = (B.erase c).rookPolynomial R +
      X * {d ∈ B | d.1 ≠ c.1 ∧ d.2 ≠ c.2}.rookPolynomial R := by
  ext (_ | k)
  · simp
  · simp [rookNumber_succ_eq B hc]

/-- The rook polynomial is multiplicative on boards which share no row and no column. -/
theorem rookPolynomial_union (B₁ B₂ : Finset (α × β))
    (hrow : Disjoint (B₁.image Prod.fst) (B₂.image Prod.fst))
    (hcol : Disjoint (B₁.image Prod.snd) (B₂.image Prod.snd)) :
    (B₁ ∪ B₂).rookPolynomial R = B₁.rookPolynomial R * B₂.rookPolynomial R := by
  induction B₁ using Finset.strongInduction with
  | H B₁ ih =>
    rcases B₁.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    have hB₂ : ∀ d ∈ B₂, d.1 ≠ c.1 ∧ d.2 ≠ c.2 := fun d hd ↦
      ⟨(disjoint_left.1 hrow (mem_image_of_mem _ hc) <| · ▸ mem_image_of_mem _ hd),
        (disjoint_left.1 hcol (mem_image_of_mem _ hc) <| · ▸ mem_image_of_mem _ hd)⟩
    have hsub {D : Finset (α × β)} (hD : D ⊂ B₁) :=
      ih D hD (disjoint_of_subset_left (image_subset_image hD.1) hrow)
        (disjoint_of_subset_left (image_subset_image hD.1) hcol)
    have herase : (B₁ ∪ B₂).erase c = B₁.erase c ∪ B₂ := by
      rw [erase_union_distrib, erase_eq_of_notMem fun h ↦ (hB₂ c h).1 rfl]
    have hfilter : {d ∈ B₁ ∪ B₂ | d.1 ≠ c.1 ∧ d.2 ≠ c.2} =
        {d ∈ B₁ | d.1 ≠ c.1 ∧ d.2 ≠ c.2} ∪ B₂ := by
      rw [filter_union, filter_true_of_mem hB₂]
    rw [rookPolynomial_eq_add_X_mul R _ (mem_union_left B₂ hc), herase, hfilter,
      hsub (erase_ssubset hc), hsub (filter_ssubset.2 ⟨c, hc, by simp⟩)]
    rw [rookPolynomial_eq_add_X_mul R B₁ hc, add_mul, mul_assoc]

end Polynomial

end Finset
