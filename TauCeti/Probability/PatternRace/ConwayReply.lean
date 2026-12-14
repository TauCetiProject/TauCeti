/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Correlation

/-!
# Conway's reply in Penney's game

Two players choose binary words of the same length and watch fair coin tosses; the word that
appears first wins. Against the word `A = a₁ a₂ … a_m`, Conway's reply is the word
`conwayReply A = ā₂ a₁ a₂ … a_{m-1}`, which starts with the letter other than `a₂` and continues
with all letters of `A` but the last.

This file proves the combinatorial inequality behind the second player's advantage: for a fair
coin, the correlations of `A` and `B = conwayReply A` satisfy
`AA + BA − BB − AB ≥ 2 ^ (m − 3)` when `m ≥ 3`. Since by Conway's formula the odds that `B`
comes before `A` are `AA − AB` to `BB − BA`, this inequality is what makes `B` come first with
probability greater than `1/2`.

The fair coin is the uniform law `uniformOn Set.univ` on `Bool`, under which every word `w` has
fair payoff `2 ^ w.length`.

## Main definitions

* `TauCeti.Probability.PatternRace.conwayReply`: Conway's reply to a binary word.

## Main statements

* `TauCeti.Probability.PatternRace.correlation_uniformOn_bool_add_two_le`: for a fair coin,
  `correlation u v + 2 ≤ 2 ^ (v.length + 1)`.
* `TauCeti.Probability.PatternRace.conwayReply_margin`: for a binary word `A` of length `m ≥ 3`
  and `B = conwayReply A`, the fair-coin correlations satisfy `AA + BA − BB − AB ≥ 2 ^ (m − 3)`.

## References

* J. B. Miller, *Penney's game odds from no-arbitrage*, arXiv:1904.09888v3 (31 May 2026),
  https://arxiv.org/abs/1904.09888v3, §1 and §2 (Penney's game and Conway's reply; p. 9 gives the
  case `m = 3`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability.PatternRace

/-- Conway's reply to the binary word `a₁ a₂ … a_m`: the word `ā₂ a₁ a₂ … a_{m-1}`, which starts
with the letter other than `a₂` and continues with all letters of the word but the last. For a
word of length at most one, `a₂` is read as `false`. -/
def conwayReply (A : List Bool) : List Bool :=
  (!(A.getD 1 false)) :: A.dropLast

/-- Unfolding lemma for `conwayReply`. -/
theorem conwayReply_def (A : List Bool) :
    conwayReply A = (!(A.getD 1 false)) :: A.dropLast :=
  (rfl)

/-- Conway's reply to `a :: b :: w` is `(!b) :: a :: (b :: w).dropLast`. -/
@[simp]
theorem conwayReply_cons_cons (a b : Bool) (w : List Bool) :
    conwayReply (a :: b :: w) = (!b) :: a :: (b :: w).dropLast := by
  simp [conwayReply_def]

/-- Conway's reply to a nonempty word has the same length as the word. -/
@[simp]
theorem length_conwayReply {A : List Bool} (hA : A ≠ []) :
    (conwayReply A).length = A.length := by
  have := List.length_pos_iff.2 hA
  rw [conwayReply_def, List.length_cons, List.length_dropLast]
  omega

/-- Conway's reply to a word of length at least two differs from the word. -/
theorem conwayReply_ne_self {A : List Bool} (hA : 2 ≤ A.length) : conwayReply A ≠ A := by
  match A, hA with
  | a :: b :: w, _ => cases a <;> cases b <;> simp

/-- For a fair coin, the correlation of `u` with `v` is at most `2 + 4 + ⋯ + 2 ^ v.length`, the
sum of the fair payoffs of the nonempty prefixes of `v`. -/
theorem correlation_uniformOn_bool_add_two_le (u v : List Bool) :
    correlation (uniformOn Set.univ) u v + 2 ≤ 2 ^ (v.length + 1) := by
  suffices h : ∀ j ≤ v.length, correlation (uniformOn Set.univ) u (v.take j) + 2 ≤ 2 ^ (j + 1) by
    simpa using h v.length le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    rw [correlation_take_add_one _ u (by omega), chainPayoff_uniformOn_univ, List.length_take,
      min_eq_left hj, pow_succ _ (j + 1)]
    split_ifs
    · simp only [Fintype.card_bool, Nat.cast_ofNat]
      linarith
    · linarith [pow_pos (two_pos (α := ℝ)) (j + 1)]

/-- Conway's reply to `(a :: b :: T) ++ [z]` is `(!b) :: a :: b :: T`. -/
private theorem conwayReply_cons_cons_append_singleton (a b z : Bool) (T : List Bool) :
    conwayReply ((a :: b :: T) ++ [z]) = (!b) :: a :: b :: T := by
  rw [conwayReply_def, List.dropLast_concat]
  simp

/-- First half of the margin: for `A = a b … z` of length `m = T.length + 3` and
`B = conwayReply A`, `AB + 3 · 2 ^ (m - 2) ≤ AA`. -/
private theorem correlation_conwayReply_right_add_le (a b z : Bool) (T : List Bool) :
    correlation (uniformOn Set.univ) ((a :: b :: T) ++ [z]) (conwayReply ((a :: b :: T) ++ [z])) +
        3 * 2 ^ (T.length + 1) ≤
      correlation (uniformOn Set.univ) ((a :: b :: T) ++ [z]) ((a :: b :: T) ++ [z]) := by
  set A := (a :: b :: T) ++ [z] with hA_def
  set n := T.length
  have hAlen : A.length = n + 3 := by simp [hA_def, n]
  rw [conwayReply_cons_cons_append_singleton]
  set B := (!b) :: a :: b :: T with hB_def
  have hBlen : B.length = n + 3 := by simp [hB_def, n]
  -- `AB`: the terms of lengths `m` and `m - 1` vanish, and `B.take (m - 2) = (!b) :: A.take n`.
  have hAB : correlation (uniformOn Set.univ) A B ≤
      2 * (1 + correlation (uniformOn Set.univ) A (A.take n)) := by
    have h1 := correlation_take_add_one (uniformOn Set.univ) A (v := B) (j := n + 2) (by omega)
    have h2 := correlation_take_add_one (uniformOn Set.univ) A (v := B) (j := n + 1) (by omega)
    have hB1 : ¬ B <:+ A := fun h ↦ by
      have := h.eq_of_length (by rw [hAlen, hBlen])
      cases a <;> cases b <;> simp [hA_def, hB_def] at this
    have hB2 : ¬ B.take (n + 2) <:+ A := fun h ↦ by
      rw [List.suffix_iff_eq_drop, hAlen, List.length_take, hBlen] at h
      simp [hA_def, hB_def, n] at h
    have hB3 : B.take (n + 1) = (!b) :: A.take n := by
      rw [hB_def, hA_def, List.take_succ_cons,
        List.take_append_of_le_length (by simp only [List.length_cons, n]; omega)]
    rw [← hBlen, List.take_length] at h1
    rw [h1, h2]
    simp only [hB1, hB2, ↓reduceIte, add_zero, hB3]
    have h := correlation_cons_right_le (uniformOn Set.univ) A (A.take n) (!b)
    rw [← chainPayoff_singleton, chainPayoff_uniformOn_univ] at h
    simpa using h
  -- `AA`: the term of length `m` is `2 ^ m`, and the others contain those of `A.take n`.
  have hAA : correlation (uniformOn Set.univ) A (A.take n) + 2 ^ (n + 3) ≤
      correlation (uniformOn Set.univ) A A := by
    have h1 := correlation_take_add_one (uniformOn Set.univ) A (v := A) (j := n + 2) (by omega)
    rw [← hAlen, List.take_length, chainPayoff_uniformOn_univ] at h1
    simp only [List.suffix_rfl, ↓reduceIte] at h1
    rw [h1, hAlen]
    simpa using monotone_correlation_take (uniformOn Set.univ) A A (by omega : n ≤ n + 2)
  have hY := correlation_uniformOn_bool_add_two_le A (A.take n)
  rw [List.length_take, hAlen, min_eq_left (by omega)] at hY
  rw [pow_succ] at hY ⊢
  rw [show n + 3 = n + 1 + 2 by omega, pow_add, pow_succ] at hAA
  linarith

/-- The self-correlation of `B = conwayReply A` for `A = a b … z` of length `m = n + 3`, with
`n = T.length`: the term of length `m` is `2 ^ m`, and the terms of lengths `m - 1` and `m - 2`
vanish, since they would force `a = b` and `b = !b`. -/
private theorem correlation_conwayReply_self_eq (a b : Bool) (T : List Bool) :
    correlation (uniformOn Set.univ) ((!b) :: a :: b :: T) ((!b) :: a :: b :: T) =
      correlation (uniformOn Set.univ) ((!b) :: a :: b :: T)
        (((!b) :: a :: b :: T).take T.length) + 2 ^ (T.length + 3) := by
  set B := (!b) :: a :: b :: T with hB_def
  set n := T.length
  have hBlen : B.length = n + 3 := by simp [hB_def, n]
  have h1 := correlation_take_add_one (uniformOn Set.univ) B (v := B) (j := n + 2) (by omega)
  have h2 := correlation_take_add_one (uniformOn Set.univ) B (v := B) (j := n + 1) (by omega)
  have h3 := correlation_take_add_one (uniformOn Set.univ) B (v := B) (j := n) (by omega)
  have hB2 : ¬ B.take (n + 2) <:+ B := fun h ↦ by
    rw [List.suffix_iff_eq_drop, List.length_take, hBlen] at h
    cases a <;> cases b <;> simp [hB_def, n] at h
  have hB1 : ¬ B.take (n + 1) <:+ B := fun h ↦ by
    rw [List.suffix_iff_eq_drop, List.length_take, hBlen] at h
    cases b <;> simp [hB_def, n] at h
  rw [← hBlen, List.take_length, chainPayoff_uniformOn_univ] at h1
  rw [h1, h2, h3]
  simp [hB1, hB2, hBlen]

/-- The correlation of `B = conwayReply A` with `A = a b … z` of length `m = n + 3`, with
`n = T.length`: the term of length `m` vanishes, that of length `m - 1` is `2 ^ (m - 1)`, and the
others contain those of the first `n - 1` letters of `A`. -/
private theorem correlation_conwayReply_left_ge (a b z : Bool) (T : List Bool) :
    correlation (uniformOn Set.univ) ((!b) :: a :: b :: T) ((a :: b :: T).take (T.length - 1)) +
        2 ^ (T.length + 2) ≤
      correlation (uniformOn Set.univ) ((!b) :: a :: b :: T) ((a :: b :: T) ++ [z]) := by
  set A' := a :: b :: T with hA'_def
  set A := A' ++ [z] with hA_def
  set B := (!b) :: A' with hB_def
  set n := T.length
  have hA'len : A'.length = n + 2 := by simp [hA'_def, n]
  have hAlen : A.length = n + 3 := by simp [hA_def, hA'len]
  have hBlen : B.length = n + 3 := by simp [hB_def, hA'len]
  have h1 := correlation_take_add_one (uniformOn Set.univ) B (v := A) (j := n + 2) (by omega)
  have h2 := correlation_take_add_one (uniformOn Set.univ) B (v := A') (j := n + 1) (by omega)
  have hAB : ¬ A <:+ B := fun h ↦ by
    have := h.eq_of_length (by rw [hAlen, hBlen])
    cases a <;> cases b <;> simp [hA_def, hB_def, hA'_def] at this
  have hAA' : A.take (n + 2) = A' := by
    rw [hA_def, List.take_append_of_le_length hA'len.ge, ← hA'len, List.take_length]
  rw [← hAlen, List.take_length, hAA'] at h1
  rw [← hA'len, List.take_length, chainPayoff_uniformOn_univ, hA'len] at h2
  rw [h1, h2]
  have hA'B : A' <:+ B := List.suffix_cons _ _
  simp only [hAB, hA'B, ↓reduceIte, add_zero, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  exact monotone_correlation_take (uniformOn Set.univ) B A' (by omega)

/-- Second half of the margin: for `A = a b … z` of length `m = T.length + 3` and
`B = conwayReply A`, `BB ≤ BA + 2 ^ (m - 1) + 2 ^ (m - 3)`. -/
private theorem correlation_conwayReply_self_le (a b z : Bool) (T : List Bool) :
    correlation (uniformOn Set.univ) (conwayReply ((a :: b :: T) ++ [z]))
        (conwayReply ((a :: b :: T) ++ [z])) ≤
      correlation (uniformOn Set.univ) (conwayReply ((a :: b :: T) ++ [z])) ((a :: b :: T) ++ [z]) +
        2 ^ (T.length + 2) + 2 ^ T.length := by
  rw [conwayReply_cons_cons_append_singleton, correlation_conwayReply_self_eq]
  have hBA := correlation_conwayReply_left_ge a b z T
  set A' := a :: b :: T
  set B := (!b) :: A' with hB_def
  set n := T.length
  -- `B.take n = (!b) :: A'.take (n - 1)` for `n ≥ 1`, and the term `2` of its first letter is
  -- absorbed by the bound on the correlation with `A'.take (n - 1)`.
  have hW : correlation (uniformOn Set.univ) B (B.take n) ≤
      correlation (uniformOn Set.univ) B (A'.take (n - 1)) + 2 ^ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, List.take_zero, correlation_nil_right, pow_zero]
      linarith [correlation_nonneg (uniformOn Set.univ) B (A'.take (0 - 1))]
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hBk : B.take n = (!b) :: A'.take (n - 1) := by
        rw [hk, hB_def, List.take_succ_cons, Nat.add_sub_cancel]
      have hle := correlation_uniformOn_bool_add_two_le B (A'.take (n - 1))
      have hcons := correlation_cons_right_le (uniformOn Set.univ) B (A'.take (n - 1)) (!b)
      rw [← chainPayoff_singleton, chainPayoff_uniformOn_univ] at hcons
      have hpow : (2 : ℝ) ^ ((A'.take (n - 1)).length + 1) ≤ 2 ^ n :=
        pow_le_pow_right₀ one_le_two (by rw [List.length_take]; omega)
      rw [hBk]
      simp only [Fintype.card_bool, Nat.cast_ofNat, List.length_singleton, pow_one] at hcons
      linarith
  rw [show n + 3 = n + 2 + 1 by omega, pow_succ]
  rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ] at hBA ⊢
  linarith

/-- **The margin of Conway's reply.** For a binary word `A` of length `m ≥ 3` and its Conway reply
`B = conwayReply A`, the fair-coin correlations satisfy `AA + BA − BB − AB ≥ 2 ^ (m − 3)`. -/
theorem conwayReply_margin (A : List Bool) (hA : 3 ≤ A.length) :
    (2 : ℝ) ^ (A.length - 3) ≤
      correlation (uniformOn Set.univ) A A + correlation (uniformOn Set.univ) (conwayReply A) A -
        correlation (uniformOn Set.univ) (conwayReply A) (conwayReply A) -
        correlation (uniformOn Set.univ) A (conwayReply A) := by
  obtain ⟨a, b, T, z, rfl⟩ : ∃ a b T z, A = (a :: b :: T) ++ [z] := by
    match A, hA with
    | a :: b :: c :: T', _ =>
      exact ⟨a, b, (c :: T').dropLast, (c :: T').getLast (List.cons_ne_nil _ _),
        by simp [List.dropLast_append_getLast]⟩
  have h1 := correlation_conwayReply_right_add_le a b z T
  have h2 := correlation_conwayReply_self_le a b z T
  have hlen : ((a :: b :: T) ++ [z]).length - 3 = T.length := by simp
  rw [hlen]
  rw [pow_succ] at h1
  rw [pow_succ, pow_succ] at h2
  linarith

end TauCeti.Probability.PatternRace
