/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Design
public import TauCeti.Combinatorics.AssociationScheme.Hamming.Eigenmatrices
import TauCeti.InformationTheory.Hamming.OrthogonalArray

/-!
# Delsarte designs in the Hamming scheme are orthogonal arrays

A set `Y` of words `ι → α` is an *orthogonal array of strength `t`* when, for every set `S` of `t`
coordinates, every pattern of letters on `S` occurs in the same number of words of `Y`. This file
proves Delsarte's theorem that, for `t` at most the word length, these are exactly the Delsarte
`t`-designs of the Hamming scheme with its primitive idempotents `TauCeti.hammingIdempotent` in the
standard (Krawtchouk) order.

The proof combines three facts: a `t`-design is a set on which every function in the column space
of `E_0 + ⋯ + E_t` has the right average (`TauCeti.isDesign_iff_forall_sum_eq`); that column space
is the span of the functions depending on at most `t` coordinates
(`TauCeti.range_sum_hammingIdempotent`); and averaging these correctly amounts to uniform pattern
counts (`TauCeti.sum_eq_card_div_card_mul_sum_of_mem_juntaSpan_iff`). An alphabet with fewer than
two letters is treated separately: there the idempotents of positive index vanish and every
pattern count is the same, so both sides hold.

## Main results

* `TauCeti.isDesign_hamming_iff`: for `t ≤ |ι|`, a set of words is a Delsarte `t`-design of the
  Hamming scheme exactly when it is an orthogonal array of strength `t`.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), §4.1.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, Example 5.2.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- Over an alphabet with at most one letter, the Hamming idempotents of positive index vanish:
there is at most one word, and the Krawtchouk value `K_j(0) = (q - 1)^j C(n, j)` is zero. -/
private theorem hammingIdempotent_eq_zero_of_subsingleton [Subsingleton α]
    {j : Fin (Fintype.card ι + 1)} (hj : j ≠ 0) :
    hammingIdempotent (ι := ι) (α := α) j = 0 := by
  ext x y
  obtain rfl : x = y := Subsingleton.elim x y
  have hj' : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hj
  rw [hammingIdempotent_apply, hammingDist_self, krawtchouk_zero_right, Matrix.zero_apply]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Fintype.card_le_one_iff_subsingleton.mpr ‹_›)
    with h0 | h1
  · -- An empty alphabet with a word `x` forces an empty index type, so `j` cannot be positive.
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have : IsEmpty ι := ⟨fun i ↦ isEmptyElim (x i)⟩
    have := j.isLt
    simp only [Fintype.card_of_isEmpty] at this
    omega
  · simp [h1, hj']

variable [DecidableEq ι]

/-- **Delsarte designs in the Hamming scheme are the orthogonal arrays.** For `t` at most the
word length `|ι|`, a set `Y` of words is a Delsarte `t`-design of the Hamming scheme, with its
primitive idempotents in the standard order `TauCeti.hammingIdempotent`, exactly when it is an
orthogonal array of strength `t`: for every set `S` of `t` coordinates, any two patterns of
letters on `S` occur in the same number of words of `Y`.

Patterns on `S` are given as words `u v : ι → α`, of which only the letters on `S` matter. -/
theorem isDesign_hamming_iff {t : ℕ} (ht : t ≤ Fintype.card ι) (Y : Finset (ι → α)) :
    IsDesign hammingRel hammingIdempotent t Y ↔
      ∀ S : Finset ι, #S = t → ∀ u v : ι → α,
        #{y ∈ Y | ∀ i ∈ S, y i = u i} = #{y ∈ Y | ∀ i ∈ S, y i = v i} := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- With at most one letter, both conditions hold for every `Y`.
    refine iff_of_true ((isDesign_def _ _ _ _).mpr fun j hj _ ↦ ?_)
      fun S _ u v ↦ by rw [Subsingleton.elim u v]
    have hj0 : j ≠ 0 := Fin.val_ne_zero_iff.mp (Nat.one_le_iff_ne_zero.mp hj)
    simp only [dualEigenmatrix_apply, hammingIdempotent_eq_zero_of_subsingleton hj0,
      Matrix.zero_apply, mul_zero, sum_const_zero, zero_div]
  · rw [isDesign_iff_forall_sum_eq isAssocScheme_hammingRel
      isPrimitiveIdempotents_hammingIdempotent ht, range_sum_hammingIdempotent]
    exact sum_eq_card_div_card_mul_sum_of_mem_juntaSpan_iff ht Y

end TauCeti
