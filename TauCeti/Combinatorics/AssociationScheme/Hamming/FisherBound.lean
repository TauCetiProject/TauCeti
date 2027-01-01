/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.FisherBound
public import TauCeti.Combinatorics.AssociationScheme.Hamming.Eigenmatrices
import TauCeti.Combinatorics.AssociationScheme.Hamming.Cometric

/-!
# The Fisher-type bound in the Hamming scheme

In the Hamming scheme `H(n, q)` the multiplicity of the `j`th primitive idempotent is the number
`C(n, j) (q - 1)^j` of words of weight `j`. The Fisher-type bound for cometric schemes therefore
says that a nonempty Delsarte `2e`-design in `H(n, q)` has at least
`∑_(j ≤ e) C(n, j) (q - 1)^j` words. The Delsarte designs of `H(n, q)` are the orthogonal arrays,
and for them this is Rao's bound.

## Main results

* `TauCeti.sum_choose_mul_pow_le_card_of_isDesign_hamming`: a nonempty Delsarte `2e`-design in
  `H(n, q)` has at least `∑_(j ≤ e) C(n, j) (q - 1)^j` words.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), Chapters 4 and 5.
* C. R. Rao, *Factorial experiments derivable from combinatorial arrangements of arrays*, J. Roy.
  Statist. Soc. Suppl. 9 (1947), 128–139.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **The Fisher-type bound in the Hamming scheme.** A nonempty Delsarte `2e`-design `Y` in the
Hamming scheme on the words `ι → α`, with the idempotents `TauCeti.hammingIdempotent`, has at
least `∑_(j ≤ e) C(n, j) (q - 1)^j` words, where `n = |ι|` and `q = |α|`. -/
theorem sum_choose_mul_pow_le_card_of_isDesign_hamming {e : ℕ} {Y : Finset (ι → α)}
    (hY : Y.Nonempty) (hdes : IsDesign hammingRel hammingIdempotent (2 * e) Y) :
    ∑ j ∈ range (e + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j ≤ #Y := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- with at most one letter only the term `j = 0` survives
    rw [Fintype.card_le_one_iff_subsingleton.2 hα |> Nat.sub_eq_zero_of_le, sum_range_succ']
    simpa using hY.card_pos
  have h := isAssocScheme_hammingRel (ι := ι) (α := α)
  have hle := sum_trace_le_card_of_isDesign h isPrimitiveIdempotents_hammingIdempotent
    isCometric_hamming hY hdes
  -- the multiplicity of `E_j` is `Q_0j = K_j(0) = C(n, j) (q - 1)^j`
  simp_rw [← dualEigenmatrix_apply_zero_left h, dualEigenmatrix_hammingRel, Fin.val_zero,
    krawtchouk_zero_right] at hle
  rw [← Nat.cast_pred Fintype.card_pos] at hle
  -- the terms with `j > n` vanish, so both sums run over the `j ≤ min e n`
  have hsum : ∑ j ∈ range (e + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j =
      ∑ j ∈ univ.filter (fun j : Fin (Fintype.card ι + 1) ↦ (j : ℕ) ≤ e),
        (Fintype.card α - 1) ^ (j : ℕ) * (Fintype.card ι).choose j := by
    simp only [mul_comm _ ((Fintype.card ι).choose _)]
    rw [sum_filter, Fin.sum_univ_eq_sum_range
        (fun j ↦ if j ≤ e then (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j else 0),
      ← sum_filter, ← sum_filter_of_ne (p := fun j ↦ j ≤ Fintype.card ι) fun j _ hj ↦ by
        by_contra hn
        exact hj (by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul])]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hsum]
  exact_mod_cast hle

end TauCeti
