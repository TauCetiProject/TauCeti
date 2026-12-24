/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Data.Fin.Tuple.Standardize
public import TauCeti.Data.Finset.Inversions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Data.Fin.Tuple.RelativeRank

/-!
# The Lehmer code of a word and the inversion table of a permutation

The **Lehmer code** of a word `w : Fin n → α` records at each position `i` the number
`lehmerCode w i = #{j | i < j ∧ w j < w i}` of later letters smaller than `w i`, which is at most
`n - 1 - i`. These are the inversions of `w` with first position `i`, so the number of inversions
of `w` is the sum of its Lehmer code (`TauCeti.card_univ_inversions_eq_sum_lehmerCode`). For a
permutation it is the code of Stanley's *Enumerative Combinatorics*.

The **inversion table** of a permutation `σ` of `Fin n` is the Lehmer code of `σ⁻¹`
(`Equiv.Perm.inversionTable`): its entry at `i` is the number of letters `j > i` standing to the
left of the letter `i` in the one-line notation `σ 0, σ 1, …, σ (n - 1)`. For the permutation
`2 0 1` the Lehmer code is `(2, 0, 0)`, the inversion table is `(1, 1, 0)`, and there are two
inversions.

Each of the two is a bijection from the permutations of `Fin n` onto the sequences `a` with
`a i ≤ n - 1 - i`, packaged as an equivalence `Equiv.Perm (Fin n) ≃ Π i : Fin n, Fin (n - i)`
(`TauCeti.lehmerCodeEquiv`, `TauCeti.inversionTableEquiv`). Read backwards, with the order of the
letters reversed, the Lehmer code of a permutation is its vector of relative ranks, the numbers of
earlier and larger letters, and the bijection is that of
`TauCeti.existsUnique_perm_card_filter_Iio_lt_eq`.

The Lehmer code only sees the relative order of the letters, with equal letters never compared: it
is unchanged by a strictly monotone relabelling of the letters and by standardization, so a word
and its standardization have equally many inversions (`TauCeti.card_univ_inversions_standardize`).

## Main definitions

* `TauCeti.lehmerCode w`: the Lehmer code `i ↦ #{j | i < j ∧ w j < w i}` of a word `w`.
* `Equiv.Perm.inversionTable σ`: the inversion table `lehmerCode ⇑σ⁻¹` of a permutation `σ`.
* `TauCeti.lehmerCodeEquiv n`, `TauCeti.inversionTableEquiv n`: the Lehmer code and the inversion
  table as equivalences `Equiv.Perm (Fin n) ≃ Π i : Fin n, Fin (n - i)`.

## Main results

* `TauCeti.lehmerCode_le`: `lehmerCode w i ≤ n - 1 - i`.
* `TauCeti.card_univ_inversions_eq_sum_lehmerCode`: the number of inversions of a word is the sum
  of its Lehmer code, and `Equiv.Perm.card_univ_inversions_eq_sum_inversionTable`: the number of
  inversions of a permutation is the sum of its inversion table.
* `StrictMono.lehmerCode_comp`, `TauCeti.lehmerCode_standardize`: the Lehmer code is unchanged by a
  strictly monotone relabelling of the letters and by standardization;
  `TauCeti.card_univ_inversions_standardize`: so is the number of inversions.
* `TauCeti.lehmerCode_toDual_comp`: reversing the order of the letters of an injective word replaces
  the entry `c` of its Lehmer code at `i` by `n - 1 - i - c`.
* `TauCeti.lehmerCode_injective`, `TauCeti.existsUnique_lehmerCode_eq`: a permutation is
  determined by its Lehmer code, and every sequence `a` with `a i ≤ n - 1 - i` is the Lehmer code
  of exactly one permutation; `TauCeti.existsUnique_inversionTable_eq` is the same for inversion
  tables.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §1.3, pp. 36–37: inversion tables (Proposition 1.3.12) and the code of a permutation.
* D. E. Knuth, *The Art of Computer Programming*, Volume 3, second edition, Addison-Wesley, 1998,
  §5.1.1 (inversion tables).
-/

public section

open Finset Function

namespace TauCeti

variable {α : Type*} {n : ℕ}

section LT

variable [LT α] [DecidableLT α]

/-- The **Lehmer code** of a word `w : Fin n → α`: at the position `i`, the number
`#{j | i < j ∧ w j < w i}` of later positions holding a smaller letter. For a permutation `σ`,
`lehmerCode ⇑σ` is the code of `σ` in Stanley's *Enumerative Combinatorics*. -/
def lehmerCode (w : Fin n → α) (i : Fin n) : ℕ :=
  #{j | i < j ∧ w j < w i}

/-- The Lehmer code of `w` at `i` is `#{j | i < j ∧ w j < w i}`. -/
theorem lehmerCode_def (w : Fin n → α) (i : Fin n) :
    lehmerCode w i = #{j | i < j ∧ w j < w i} :=
  (rfl)

/-- The Lehmer code of `w` at `i` counts the positions `j ∈ Ioi i` with `w j < w i`. -/
theorem lehmerCode_eq_card_filter_Ioi (w : Fin n → α) (i : Fin n) :
    lehmerCode w i = #{j ∈ Ioi i | w j < w i} := by
  rw [lehmerCode_def]
  congr 1
  ext j
  simp

/-- The Lehmer code of a word of length `n` at the position `i` is at most `n - 1 - i`. -/
theorem lehmerCode_le (w : Fin n → α) (i : Fin n) : lehmerCode w i ≤ n - 1 - i := by
  rw [lehmerCode_eq_card_filter_Ioi, ← Fin.card_Ioi]
  exact card_filter_le _ _

/-- The Lehmer code of a word of length `n` at the position `i` is less than `n - i`. -/
theorem lehmerCode_lt (w : Fin n → α) (i : Fin n) : lehmerCode w i < n - i := by
  have := lehmerCode_le w i
  have := i.isLt
  omega

end LT

section LinearOrder

variable [LinearOrder α]

/-- **The number of inversions of a word is the sum of its Lehmer code**: the inversions `(i, j)`
of `w` with first position `i` are counted by `lehmerCode w i`. -/
theorem card_univ_inversions_eq_sum_lehmerCode (w : Fin n → α) :
    #(univ.inversions w) = ∑ i, lehmerCode w i := by
  rw [card_eq_sum_ones, sum_univ_inversions w fun _ _ ↦ (1 : ℕ)]
  simp only [lehmerCode_def, card_filter]

/-- Relabelling the letters of a word along a strictly monotone map does not change its Lehmer
code. -/
theorem _root_.StrictMono.lehmerCode_comp {β : Type*} [Preorder β] [DecidableLT β] {f : α → β}
    (hf : StrictMono f) (w : Fin n → α) : lehmerCode (f ∘ w) = lehmerCode w := by
  ext i
  simp only [lehmerCode_def, comp_apply, hf.lt_iff_lt]

/-- **Standardization preserves the Lehmer code**: a later position holds a smaller letter of the
standardization exactly when it holds a smaller letter of the word, since equal letters are ranked
from left to right. -/
@[simp]
theorem lehmerCode_standardize (w : Fin n → α) :
    lehmerCode ⇑(Tuple.standardize w) = lehmerCode w := by
  ext i
  simp only [lehmerCode_def]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, Tuple.standardize_lt_standardize_iff,
    Prod.Lex.toLex_lt_toLex]
  exact ⟨fun ⟨hij, h⟩ ↦ ⟨hij, h.resolve_right fun h' ↦ h'.2.not_gt hij⟩,
    fun ⟨hij, h⟩ ↦ ⟨hij, Or.inl h⟩⟩

/-- A word and its standardization have equally many inversions. -/
@[simp]
theorem card_univ_inversions_standardize (w : Fin n → α) :
    #(univ.inversions ⇑(Tuple.standardize w)) = #(univ.inversions w) := by
  rw [card_univ_inversions_eq_sum_lehmerCode, card_univ_inversions_eq_sum_lehmerCode,
    lehmerCode_standardize]

/-- **Reversing the order of the letters of an injective word complements its Lehmer code**: the
entry `c` at the position `i` becomes `n - 1 - i - c`, since each later letter is either smaller
or larger than `w i`. -/
theorem lehmerCode_toDual_comp {w : Fin n → α} (hw : Injective w) (i : Fin n) :
    lehmerCode (OrderDual.toDual ∘ w) i = n - 1 - i - lehmerCode w i := by
  have hcard := card_filter_add_card_filter_not (s := Ioi i) fun j ↦ w j < w i
  have hcompl : {j ∈ Ioi i | ¬w j < w i} = {j ∈ Ioi i | OrderDual.toDual (w j) <
      OrderDual.toDual (w i)} := filter_congr fun j hj ↦ by
    rw [OrderDual.toDual_lt_toDual, not_lt]
    exact ⟨fun h ↦ h.lt_of_ne (hw.ne (mem_Ioi.mp hj).ne), le_of_lt⟩
  rw [hcompl, Fin.card_Ioi] at hcard
  rw [lehmerCode_eq_card_filter_Ioi, lehmerCode_eq_card_filter_Ioi]
  simp only [comp_apply]
  omega

end LinearOrder

/-! ### The Lehmer code of a permutation -/

section Perm

/-- Conjugating a permutation by the reversal of `Fin n` turns its Lehmer code, read backwards,
into its relative ranks: the relative rank of the conjugate at `k` is the Lehmer code at
`Fin.rev k`. -/
private theorem card_filter_Iio_revPerm_permCongr_lt (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    #{j ∈ Iio k | Fin.revPerm.permCongr σ k < Fin.revPerm.permCongr σ j} =
      lehmerCode σ (Fin.rev k) := by
  rw [lehmerCode_def]
  refine card_equiv Fin.revPerm fun j ↦ ?_
  simp [Fin.rev_lt_rev]

/-- A permutation of `Fin n` is determined by its Lehmer code. -/
theorem lehmerCode_injective : Injective fun σ : Equiv.Perm (Fin n) ↦ lehmerCode σ := by
  intro σ τ (h : lehmerCode σ = lehmerCode τ)
  refine Fin.revPerm.permCongr.injective (perm_eq_of_card_filter_Iio_lt_eq fun k ↦ ?_)
  rw [card_filter_Iio_revPerm_permCongr_lt, card_filter_Iio_revPerm_permCongr_lt, h]

/-- **Permutations by their Lehmer codes**: every sequence `a` with `a i ≤ n - 1 - i` for every
`i` is the Lehmer code of exactly one permutation of `Fin n`. -/
theorem existsUnique_lehmerCode_eq {a : Fin n → ℕ} (ha : ∀ i, a i ≤ n - 1 - i) :
    ∃! σ : Equiv.Perm (Fin n), lehmerCode σ = a := by
  -- Read backwards, the bound `a i ≤ n - 1 - i` becomes the bound on relative ranks.
  obtain ⟨τ, hτ, -⟩ := existsUnique_perm_card_filter_Iio_lt_eq (r := fun k ↦ a (Fin.rev k))
    fun k ↦ by
      have := ha (Fin.rev k)
      rw [Fin.val_rev] at this
      omega
  have hτ' : lehmerCode (Fin.revPerm.permCongr.symm τ) = a := funext fun i ↦ by
    have h := card_filter_Iio_revPerm_permCongr_lt (Fin.revPerm.permCongr.symm τ) (Fin.rev i)
    rw [Equiv.apply_symm_apply, hτ, Fin.rev_rev] at h
    exact h.symm
  exact ⟨_, hτ', fun σ hσ ↦ lehmerCode_injective (hσ.trans hτ'.symm)⟩

/-- **The Lehmer code as an equivalence** from the permutations of `Fin n` onto the sequences
`a` with `a i < n - i`. -/
noncomputable def lehmerCodeEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ ((i : Fin n) → Fin (n - i)) :=
  Equiv.ofBijective (fun σ i ↦ ⟨lehmerCode σ i, lehmerCode_lt σ i⟩)
    ⟨fun σ τ h ↦ lehmerCode_injective (funext fun i ↦ congrArg Fin.val (congrFun h i)),
      fun a ↦ (existsUnique_lehmerCode_eq (a := fun i ↦ a i) fun i ↦ by
        have := (a i).isLt
        omega).exists.imp fun _ hσ ↦ funext fun i ↦ Fin.ext (congrFun hσ i)⟩

/-- The entry of `lehmerCodeEquiv n σ` at `i` is the Lehmer code of `σ` at `i`. -/
@[simp]
theorem coe_lehmerCodeEquiv_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (lehmerCodeEquiv n σ i : ℕ) = lehmerCode σ i :=
  (rfl)

/-- The permutation `(lehmerCodeEquiv n).symm a` has the Lehmer code `a`. -/
@[simp]
theorem lehmerCode_lehmerCodeEquiv_symm_apply (a : (i : Fin n) → Fin (n - i)) (i : Fin n) :
    lehmerCode ((lehmerCodeEquiv n).symm a) i = a i := by
  rw [← coe_lehmerCodeEquiv_apply, Equiv.apply_symm_apply]

end Perm

end TauCeti

/-! ### The inversion table of a permutation -/

namespace Equiv.Perm

open TauCeti

variable {n : ℕ}

/-- The **inversion table** of a permutation `σ` of `Fin n`: at `i`, the number of letters `j > i`
standing to the left of the letter `i` in the one-line notation `σ 0, σ 1, …, σ (n - 1)`. It is the
Lehmer code of `σ⁻¹`. -/
def inversionTable (σ : Perm (Fin n)) : Fin n → ℕ :=
  lehmerCode ⇑σ⁻¹

/-- The inversion table of `σ` is the Lehmer code of `σ⁻¹`. -/
theorem inversionTable_def (σ : Perm (Fin n)) : σ.inversionTable = lehmerCode ⇑σ⁻¹ :=
  (rfl)

/-- The inversion table of `σ` at `i` counts the letters `j > i` placed before `i` by `σ`. -/
theorem inversionTable_apply (σ : Perm (Fin n)) (i : Fin n) :
    σ.inversionTable i = #{j | i < j ∧ σ⁻¹ j < σ⁻¹ i} :=
  (rfl)

/-- The inversion table of a permutation of `Fin n` at `i` is at most `n - 1 - i`. -/
theorem inversionTable_le (σ : Perm (Fin n)) (i : Fin n) : σ.inversionTable i ≤ n - 1 - i :=
  lehmerCode_le _ i

/-- A permutation of `Fin n` is determined by its inversion table. -/
theorem inversionTable_injective : Injective (inversionTable : Perm (Fin n) → Fin n → ℕ) :=
  fun _ _ h ↦ inv_injective (lehmerCode_injective h)

/-- **The number of inversions of a permutation is the sum of its inversion table.** -/
theorem card_univ_inversions_eq_sum_inversionTable (σ : Perm (Fin n)) :
    #(univ.inversions ⇑σ) = ∑ i, σ.inversionTable i := by
  have h := sum_inversions_inv σ fun _ _ ↦ (1 : ℕ)
  simp only [← card_eq_sum_ones] at h
  rw [← h, inversionTable_def, card_univ_inversions_eq_sum_lehmerCode]

end Equiv.Perm

namespace TauCeti

variable {n : ℕ}

/-- **Permutations by their inversion tables**: every sequence `a` with `a i ≤ n - 1 - i` for
every `i` is the inversion table of exactly one permutation of `Fin n`. -/
theorem existsUnique_inversionTable_eq {a : Fin n → ℕ} (ha : ∀ i, a i ≤ n - 1 - i) :
    ∃! σ : Equiv.Perm (Fin n), σ.inversionTable = a := by
  obtain ⟨τ, hτ, hτu⟩ := existsUnique_lehmerCode_eq ha
  refine ⟨τ⁻¹, ?_, fun σ (hσ : σ.inversionTable = a) ↦ ?_⟩
  · beta_reduce
    rwa [Equiv.Perm.inversionTable_def, inv_inv]
  · rw [← hτu σ⁻¹ hσ, inv_inv]

/-- **The inversion table as an equivalence** from the permutations of `Fin n` onto the sequences
`a` with `a i < n - i`. -/
noncomputable def inversionTableEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ ((i : Fin n) → Fin (n - i)) :=
  (Equiv.inv _).trans (lehmerCodeEquiv n)

/-- The entry of `inversionTableEquiv n σ` at `i` is the inversion table of `σ` at `i`. -/
@[simp]
theorem coe_inversionTableEquiv_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (inversionTableEquiv n σ i : ℕ) = σ.inversionTable i :=
  (rfl)

/-- The permutation `(inversionTableEquiv n).symm a` has the inversion table `a`. -/
@[simp]
theorem inversionTable_inversionTableEquiv_symm_apply (a : (i : Fin n) → Fin (n - i))
    (i : Fin n) : ((inversionTableEquiv n).symm a).inversionTable i = a i := by
  rw [← coe_inversionTableEquiv_apply, Equiv.apply_symm_apply]

end TauCeti
