/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Combinatorics.Enumerative.Records
public import TauCeti.Data.Fin.Tuple.Standardize
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Data.Fin.Tuple.RelativeRank

/-!
# The Lehmer code of a word and the inversion table of a permutation

The **Lehmer code** of a word `w` is the sequence whose entry at a position `i` is the number of
later positions with a smaller letter, `#{j | i < j ∧ w j < w i}`. The **inversion table** of a
permutation `σ` is the code of `σ⁻¹`: its entry at a letter `i` is the number of letters larger than
`i` that stand to the left of `i` in the word `σ 0, σ 1, …`. Both sequences split the inversions
into classes, by their left position and by their smaller letter, so the number of inversions is the
sum of either.

For a word of length `n` the entry at `i` is at most `n - 1 - i`. Every sequence of natural numbers
with these bounds is the code of exactly one permutation of `Fin n`, and the inversion table of
exactly one. The two bijections are `Equiv.Perm.lehmerCodeEquiv` and
`Equiv.Perm.inversionTableEquiv`.

For instance the permutation `2 0 1` has code `(2, 0, 0)` and inversion table `(1, 1, 0)`.

## Main definitions

* `TauCeti.lehmerCode w`: the Lehmer code of a word `w`.
* `Equiv.Perm.inversionTable σ`: the inversion table of a permutation `σ`.
* `Equiv.Perm.lehmerCodeEquiv`, `Equiv.Perm.inversionTableEquiv`: the code and the inversion table
  as bijections from the permutations of `Fin n` onto the sequences `a` with `a i < n - i`.

## Main results

* `TauCeti.card_univ_inversions_eq_sum_lehmerCode`,
  `Equiv.Perm.card_univ_inversions_eq_sum_inversionTable`: the number of inversions is the sum of
  the code, and of the inversion table.
* `TauCeti.lehmerCode_le`, `Equiv.Perm.inversionTable_le`: the entry at `i` is at most `n - 1 - i`.
* `Equiv.Perm.inversionTable_apply_eq_zero_iff_inv_apply_mem_ltrMaxima`: the zeros of the inversion
  table are the letters at left-to-right maxima. `Equiv.Perm.card_filter_inversionTable_eq_zero` is
  the resulting equality of numbers.
* `Equiv.Perm.lehmerCode_le_apply`: the entry at `i` of the code of a permutation `σ` of `Fin n` is
  at most `σ i`.
* `TauCeti.lehmerCode_standardize`: a word and its standardization have the same code.
* `TauCeti.lehmerCode_toDual_comp`: reversing the order of the letters of an injective word replaces
  the entry `c` of its Lehmer code at `i` by `n - 1 - i - c`.
* `Equiv.Perm.existsUnique_lehmerCode_eq`, `Equiv.Perm.existsUnique_inversionTable_eq`: every
  sequence of natural numbers with these bounds is the code of exactly one permutation, and the
  inversion table of exactly one.
* `Equiv.Perm.lehmerCode_injective`, `Equiv.Perm.inversionTable_injective`: a permutation is
  determined by its code, and by its inversion table.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.3, pp. 36–37, and
  Proposition 1.3.12.
* D. E. Knuth, *The Art of Computer Programming*, Volume 3, second edition, §5.1.1.
* The statements for permutations follow the file
  `EnumerativeCombinatorics/Permutation/Inversion.lean` of the Lean library
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa), in particular `inversionTable_mem_inversionTables`,
  `permCode_injective`, `bijOn_inversionTable` and `numInversions_eq_sum_inversionTable`.
-/

public section

open Finset

namespace TauCeti

section LehmerCode

variable {ι α β : Type*} [Fintype ι]

/-- The **Lehmer code** of a word `w`: its entry at the position `i` is the number of positions
`j > i` with a smaller letter, `w j < w i`. -/
def lehmerCode [LT ι] [DecidableLT ι] [LT α] [DecidableLT α] (w : ι → α) (i : ι) : ℕ :=
  #{j | i < j ∧ w j < w i}

/-- The entry of the Lehmer code of `w` at `i` is `#{j | i < j ∧ w j < w i}`. -/
theorem lehmerCode_apply [LT ι] [DecidableLT ι] [LT α] [DecidableLT α] (w : ι → α) (i : ι) :
    lehmerCode w i = #{j | i < j ∧ w j < w i} :=
  (rfl)

/-- The entry of the Lehmer code of `w` at `i` counts the positions `j ∈ Ioi i` with `w j < w i`. -/
theorem lehmerCode_eq_card_filter_Ioi [Preorder ι] [DecidableLT ι] [LocallyFiniteOrderTop ι] [LT α]
    [DecidableLT α] (w : ι → α) (i : ι) : lehmerCode w i = #{j ∈ Ioi i | w j < w i} := by
  rw [lehmerCode_apply]
  congr 1
  ext j
  simp

/-- The entry of the Lehmer code at `i` vanishes exactly when no later letter is smaller than
`w i`. -/
@[simp]
theorem lehmerCode_apply_eq_zero_iff [LT ι] [DecidableLT ι] [LinearOrder α] {w : ι → α} {i : ι} :
    lehmerCode w i = 0 ↔ ∀ j, i < j → w i ≤ w j := by
  simp [lehmerCode_apply, filter_eq_empty_iff]

/-- Relabelling the letters along a strictly monotone map `f` preserves the Lehmer code of a
word. -/
theorem _root_.StrictMono.lehmerCode_comp [LT ι] [DecidableLT ι] [LinearOrder α] [Preorder β]
    [DecidableLT β] {f : α → β} (hf : StrictMono f) (w : ι → α) :
    lehmerCode (f ∘ w) = lehmerCode w := by
  ext i
  simp only [lehmerCode_apply, Function.comp_apply, hf.lt_iff_lt]

/-- **The number of inversions of a word is the sum of its Lehmer code.** -/
theorem card_univ_inversions_eq_sum_lehmerCode [LT ι] [DecidableLT ι] [LT α] [DecidableLT α]
    (w : ι → α) :
    #(univ.inversions w) = ∑ i, lehmerCode w i := by
  simpa only [card_eq_sum_ones, lehmerCode_apply, sum_filter] using
    sum_inversions univ w fun _ _ ↦ 1

end LehmerCode

variable {n : ℕ} {α : Type*}

/-- The entry at `i` of the Lehmer code of a word of length `n` is at most `n - 1 - i`. -/
theorem lehmerCode_le [LT α] [DecidableLT α] (w : Fin n → α) (i : Fin n) :
    lehmerCode w i ≤ n - 1 - i := by
  rw [lehmerCode_eq_card_filter_Ioi, ← Fin.card_Ioi]
  exact card_filter_le _ _

/-- The entry at `i` of the Lehmer code of a word of length `n` is less than `n - i`. -/
theorem lehmerCode_lt [LT α] [DecidableLT α] (w : Fin n → α) (i : Fin n) :
    lehmerCode w i < n - i := by
  have := lehmerCode_le w i
  omega

/-- A word and its standardization have the same Lehmer code. -/
@[simp]
theorem lehmerCode_standardize [LinearOrder α] (w : Fin n → α) :
    lehmerCode (Tuple.standardize w) = lehmerCode w := by
  ext i
  rw [lehmerCode_apply, lehmerCode_apply]
  exact congrArg card <| filter_congr fun j _ ↦
    and_congr_right (Tuple.standardize_lt_standardize_iff_of_lt w)

/-- **Reversing the order of the letters of an injective word complements its Lehmer code**: the
entry `c` at the position `i` becomes `n - 1 - i - c`, since each later letter is either smaller
or larger than `w i`. -/
theorem lehmerCode_toDual_comp [LinearOrder α] {w : Fin n → α} (hw : Function.Injective w)
    (i : Fin n) : lehmerCode (OrderDual.toDual ∘ w) i = n - 1 - i - lehmerCode w i := by
  have hcard := card_filter_add_card_filter_not (s := Ioi i) fun j ↦ w j < w i
  have hcompl : {j ∈ Ioi i | ¬w j < w i} = {j ∈ Ioi i | OrderDual.toDual (w j) <
      OrderDual.toDual (w i)} := filter_congr fun j hj ↦ by
    rw [OrderDual.toDual_lt_toDual, not_lt]
    exact ⟨fun h ↦ h.lt_of_ne (hw.ne (mem_Ioi.mp hj).ne), le_of_lt⟩
  rw [hcompl, Fin.card_Ioi] at hcard
  rw [lehmerCode_eq_card_filter_Ioi, lehmerCode_eq_card_filter_Ioi]
  simp only [Function.comp_apply]
  omega

end TauCeti

namespace Equiv.Perm

open TauCeti

section InversionTable

variable {ι : Type*} [Fintype ι]

/-- The **inversion table** of a permutation `σ`: its entry at the letter `i` is the number of
letters larger than `i` that stand to the left of `i` in the word of `σ`. It is the Lehmer code of
`σ⁻¹`. -/
def inversionTable [LT ι] [DecidableLT ι] (σ : Perm ι) : ι → ℕ :=
  lehmerCode ⇑σ⁻¹

/-- The inversion table of `σ` is the Lehmer code of `σ⁻¹`. -/
theorem inversionTable_def [LT ι] [DecidableLT ι] (σ : Perm ι) :
    σ.inversionTable = lehmerCode ⇑σ⁻¹ :=
  (rfl)

/-- The entry of the inversion table of `σ` at `i` is the number of letters `j > i` whose position
`σ⁻¹ j` is before the position `σ⁻¹ i` of `i`. -/
theorem inversionTable_apply [LT ι] [DecidableLT ι] (σ : Perm ι) (i : ι) :
    σ.inversionTable i = #{j | i < j ∧ σ⁻¹ j < σ⁻¹ i} := by
  rw [inversionTable_def, lehmerCode_apply]

/-- The entry of the inversion table of `σ` at `i` vanishes exactly when no letter larger than `i`
stands to the left of `i`. -/
@[simp]
theorem inversionTable_apply_eq_zero_iff [LinearOrder ι] {σ : Perm ι} {i : ι} :
    σ.inversionTable i = 0 ↔ ∀ j, i < j → σ⁻¹ i ≤ σ⁻¹ j := by
  rw [inversionTable_def, lehmerCode_apply_eq_zero_iff]

/-- The inversion table of `σ⁻¹` is the Lehmer code of `σ`. -/
@[simp]
theorem inversionTable_inv [LT ι] [DecidableLT ι] (σ : Perm ι) :
    σ⁻¹.inversionTable = lehmerCode ⇑σ := by
  rw [inversionTable_def, inv_inv]

/-- **The number of inversions of a permutation is the sum of its inversion table.** -/
theorem card_univ_inversions_eq_sum_inversionTable [LinearOrder ι] (σ : Perm ι) :
    #(univ.inversions σ) = ∑ i, σ.inversionTable i := by
  rw [inversionTable_def, ← card_univ_inversions_eq_sum_lehmerCode]
  simpa only [card_eq_sum_ones] using (sum_inversions_inv σ fun _ _ ↦ 1).symm

end InversionTable

variable {n : ℕ}

/-- The entry at `i` of the inversion table of a permutation of `Fin n` is at most `n - 1 - i`. -/
theorem inversionTable_le (σ : Perm (Fin n)) (i : Fin n) : σ.inversionTable i ≤ n - 1 - i := by
  rw [inversionTable_def]
  exact lehmerCode_le _ i

/-- **The zeros of the inversion table are the letters at left-to-right maxima**: the entry of the
inversion table of `σ` at the letter `i` vanishes exactly when the position `σ⁻¹ i` of `i` is a
left-to-right maximum of the word of `σ`. -/
theorem inversionTable_apply_eq_zero_iff_inv_apply_mem_ltrMaxima {σ : Perm (Fin n)} {i : Fin n} :
    σ.inversionTable i = 0 ↔ σ⁻¹ i ∈ ltrMaxima σ := by
  rw [inversionTable_apply_eq_zero_iff, mem_ltrMaxima, ← σ.forall_congr_right]
  simp only [coe_inv, symm_apply_apply, apply_symm_apply]
  grind

/-- The number of zeros in the inversion table of a permutation is its number of left-to-right
maxima. -/
theorem card_filter_inversionTable_eq_zero (σ : Perm (Fin n)) :
    #{i | σ.inversionTable i = 0} = #(ltrMaxima σ) :=
  card_equiv σ⁻¹ fun i ↦ by
    rw [mem_filter_univ, inversionTable_apply_eq_zero_iff_inv_apply_mem_ltrMaxima]

/-- Reversing both the positions and the letters of a permutation `σ` turns the relative ranks of
`σ`, the numbers of earlier larger letters, into the Lehmer code read backwards. -/
private theorem lehmerCode_permCongr_revPerm (σ : Perm (Fin n)) (i : Fin n) :
    lehmerCode (Fin.revPerm.permCongr σ) i = #{j ∈ Iio i.rev | σ i.rev < σ j} := by
  rw [lehmerCode_apply]
  exact card_equiv Fin.revPerm fun j ↦ by simp

/-- The entry at `i` of the Lehmer code of a permutation `σ` of `Fin n` is at most the letter `σ i`,
the number of letters smaller than `σ i`. -/
theorem lehmerCode_le_apply (σ : Perm (Fin n)) (i : Fin n) : lehmerCode σ i ≤ σ i := by
  rw [lehmerCode_apply, ← Fin.card_Iio]
  exact card_le_card_of_injOn σ (fun j hj ↦ by simp_all) σ.injective.injOn

/-- Every sequence `a` of natural numbers with `a i ≤ n - 1 - i` is the Lehmer code of exactly one
permutation of `Fin n`. -/
theorem existsUnique_lehmerCode_eq {a : Fin n → ℕ} (ha : ∀ i, a i ≤ n - 1 - i) :
    ∃! σ : Perm (Fin n), lehmerCode σ = a := by
  have hr (i : Fin n) : a i.rev ≤ i := by
    have := ha i.rev
    rw [Fin.val_rev] at this
    omega
  -- Transport the bijectivity of the relative ranks along the conjugation by `Fin.revPerm`.
  refine (Fin.revPerm.permCongr.existsUnique_congr fun σ ↦ ?_).1
    (existsUnique_perm_card_filter_Iio_lt_eq hr)
  rw [funext_iff, Fin.rev_surjective.forall]
  simp only [lehmerCode_permCongr_revPerm, Fin.rev_rev]

/-- Every sequence `a` of natural numbers with `a i ≤ n - 1 - i` is the inversion table of exactly
one permutation of `Fin n`. -/
theorem existsUnique_inversionTable_eq {a : Fin n → ℕ} (ha : ∀ i, a i ≤ n - 1 - i) :
    ∃! σ : Perm (Fin n), σ.inversionTable = a :=
  ((Equiv.inv (Perm (Fin n))).existsUnique_congr fun σ ↦ by simp).1 (existsUnique_lehmerCode_eq ha)

/-- **The Lehmer code as a bijection** from the permutations of `Fin n` onto the sequences `a` of
natural numbers with `a i < n - i`, that is, `a i ≤ n - 1 - i`. -/
noncomputable def lehmerCodeEquiv : Perm (Fin n) ≃ ((i : Fin n) → Fin (n - i)) :=
  Equiv.ofBijective (fun σ i ↦ ⟨lehmerCode σ i, lehmerCode_lt σ i⟩) <|
    (Function.bijective_iff_existsUnique _).2 fun a ↦
      (existsUnique_congr fun σ ↦ by simp [funext_iff, Fin.ext_iff]).1 <|
        existsUnique_lehmerCode_eq (a := fun i ↦ a i) fun i ↦ by omega

/-- The entries of `lehmerCodeEquiv σ` are those of the Lehmer code of `σ`. -/
@[simp]
theorem val_lehmerCodeEquiv_apply (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerCodeEquiv σ i : ℕ) = lehmerCode σ i :=
  (rfl)

/-- The Lehmer code of the permutation `lehmerCodeEquiv.symm a` is `a`. -/
@[simp]
theorem lehmerCode_lehmerCodeEquiv_symm (a : (i : Fin n) → Fin (n - i)) (i : Fin n) :
    lehmerCode (lehmerCodeEquiv.symm a) i = a i := by
  rw [← val_lehmerCodeEquiv_apply, Equiv.apply_symm_apply]

/-- A permutation of a finite linear order is determined by its Lehmer code. -/
theorem lehmerCode_injective {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Function.Injective fun σ : Perm ι ↦ lehmerCode σ := by
  -- Transport `σ` along the order isomorphism with `Fin n`, where `lehmerCodeEquiv` applies.
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  have he (σ : Perm ι) (i : ι) : lehmerCode (e.toEquiv.permCongr σ) (e i) = lehmerCode σ i := by
    rw [lehmerCode_apply, lehmerCode_apply]
    exact (card_equiv e.toEquiv fun j ↦ by simp).symm
  refine fun σ τ h ↦ e.toEquiv.permCongr.injective <| lehmerCodeEquiv.injective <|
    funext <| e.surjective.forall.2 fun i ↦ Fin.ext ?_
  simpa only [val_lehmerCodeEquiv_apply, he] using congrFun h i

/-- **The inversion table as a bijection** from the permutations of `Fin n` onto the sequences `a`
of natural numbers with `a i < n - i`, that is, `a i ≤ n - 1 - i`. -/
noncomputable def inversionTableEquiv : Perm (Fin n) ≃ ((i : Fin n) → Fin (n - i)) :=
  (Equiv.inv _).trans lehmerCodeEquiv

/-- The entries of `inversionTableEquiv σ` are those of the inversion table of `σ`. -/
@[simp]
theorem val_inversionTableEquiv_apply (σ : Perm (Fin n)) (i : Fin n) :
    (inversionTableEquiv σ i : ℕ) = σ.inversionTable i := by
  simp [inversionTableEquiv, inversionTable_def]

/-- The inversion table of the permutation `inversionTableEquiv.symm a` is `a`. -/
@[simp]
theorem inversionTable_inversionTableEquiv_symm (a : (i : Fin n) → Fin (n - i)) (i : Fin n) :
    (inversionTableEquiv.symm a).inversionTable i = a i := by
  rw [← val_inversionTableEquiv_apply, Equiv.apply_symm_apply]

/-- A permutation of a finite linear order is determined by its inversion table. -/
theorem inversionTable_injective {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Function.Injective (inversionTable : Perm ι → ι → ℕ) :=
  fun σ τ h ↦ inv_injective <| lehmerCode_injective <| by simpa only [inversionTable_def] using h

end Equiv.Perm
