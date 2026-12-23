/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Shuffles of one letter past a longer block

The `(n + 1, 1)`-shuffles, the minimal left coset representatives of `S_(n+1) × S_1` in
`S_(n+2)`, are the permutations moving the last letter to some position and keeping the other
letters in order. Apart from the identity, each of them crosses the last two letters first: it
is `(x ⊕ 1) s_n` for a unique `(n, 1)`-shuffle `x` of the first `n + 1` letters, where `s_n` is
the adjacent transposition of the last two letters, and the length adds. So a reduced word of
such a shuffle is a reduced word of `x` followed by `s_n`.

This is the double coset decomposition `S_(n+2) = S_(n+1) ⊔ S_(n+1) s_n S_(n+1)` read on minimal
coset representatives. It is the combinatorial input to the Mackey decomposition of the quiver
Hecke algebra on `n + 2` strands between two last-strand idempotents.

## Main statements

* `Equiv.Perm.permCoxeterSystem_length_finSumPerm_mul_transposition`: `ℓ((x ⊕ 1) s_n) = ℓ(x) + 1`.
* `TauCeti.isMinimalCosetRep_blockParabolicSet_finSumPerm_mul_transposition`: `(x ⊕ 1) s_n` is an
  `(n + 1, 1)`-shuffle when `x` is an `(n, 1)`-shuffle.
* `TauCeti.exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet`: every
  `(n + 1, 1)`-shuffle other than the identity is of this form.
* `CoxeterSystem.IsReduced.map_append_singleton_finSumPerm`: a reduced word of `x` followed by
  `s_n` is a reduced word of `(x ⊕ 1) s_n`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
-/

public section

namespace TauCeti

open BraidGroup Equiv Equiv.Perm

variable {n : ℕ}

/-- **Crossing the last two letters after a permutation of the first `n + 1` letters adds one
to the length**: `ℓ((x ⊕ 1) s_n) = ℓ(x) + 1`. -/
theorem _root_.Equiv.Perm.permCoxeterSystem_length_finSumPerm_mul_transposition
    (x : Perm (Fin (n + 1))) :
    (permCoxeterSystem (n + 1 + 1)).length (B := Fin (n + 1 + 1 - 1))
        (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩) =
      (permCoxeterSystem (n + 1)).length (B := Fin (n + 1 - 1)) x + 1 := by
  have hnd : ¬ (permCoxeterSystem (n + 1 + 1)).IsRightDescent (finSumPerm x (1 : Perm (Fin 1)))
      ⟨n, by omega⟩ := by
    rw [isRightDescent_permCoxeterSystem_iff, not_lt, Fin.le_def]
    have hlast : (strandSucc (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) : Fin (n + 1 + 1)) =
        Fin.last (n + 1) := Fin.ext (by simp)
    rw [hlast, finSumPerm_one_apply_last, finSumPerm_apply_of_lt x 1 _ (by simp)]
    simp only [Fin.val_last, Fin.val_castAdd]
    exact (x _).isLt.le
  rw [← permCoxeterSystem_simple, (permCoxeterSystem _).not_isRightDescent_iff.mp hnd,
    permCoxeterSystem_length_finSumPerm, (permCoxeterSystem _).length_one, add_zero]

/-- The value of `(x ⊕ 1) s_n` on the first `n + 1` letters: it is `x` on the first `n` letters
and sends the letter `n` to the last letter. -/
private theorem val_finSumPerm_mul_transposition_castAdd (x : Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    (finSumPerm x (1 : Perm (Fin 1))
        (transposition (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) (Fin.castAdd 1 i)) : ℕ) =
      if h : (i : ℕ) < n then (x ⟨i, Nat.lt_succ_of_lt h⟩ : ℕ) else n + 1 := by
  rw [transposition_eq_swap]
  split_ifs with h
  · rw [swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), finSumPerm_apply_of_lt x 1 _ (by simp; omega)]
    rfl
  · have hi : Fin.castAdd 1 i = strand (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) :=
      Fin.ext (by simp; omega)
    have hlast : (strandSucc (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) : Fin (n + 1 + 1)) =
        Fin.last (n + 1) := Fin.ext (by simp)
    rw [hi, swap_apply_left, hlast, finSumPerm_one_apply_last, Fin.val_last]

/-- **Crossing the last two letters after an `(n, 1)`-shuffle gives an `(n + 1, 1)`-shuffle.** -/
theorem isMinimalCosetRep_blockParabolicSet_finSumPerm_mul_transposition
    {x : Perm (Fin (n + 1))}
    (hx : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x) :
    (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1)
      (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩) := by
  have hmono := (isMinimalCosetRep_blockParabolicSet_iff.mp hx).1
  refine isMinimalCosetRep_blockParabolicSet_iff.mpr
    ⟨fun a b hab ↦ ?_, fun a b hab ↦ absurd hab (by simp [Subsingleton.elim a b])⟩
  beta_reduce
  rw [Fin.lt_def, Perm.mul_apply, Perm.mul_apply, val_finSumPerm_mul_transposition_castAdd,
    val_finSumPerm_mul_transposition_castAdd]
  have hab' : (a : ℕ) < b := hab
  split_ifs with ha hb hb
  · exact Fin.lt_def.mp (hmono (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab')
  · exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (x _).isLt)
  · omega
  · omega

/-- A nonidentity shuffle sends the last letter of its first block to the last position. -/
private theorem apply_castAdd_last_of_isMinimalCosetRep_blockParabolicSet
    {u : Perm (Fin (n + 1 + 1))}
    (hu : (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u)
    (hne : u ≠ 1) : u (Fin.castAdd 1 (Fin.last n)) = Fin.last (n + 1) := by
  have hmono := (isMinimalCosetRep_blockParabolicSet_iff.mp hu).1
  set a := u.symm (Fin.last (n + 1))
  have hua : u a = Fin.last (n + 1) := u.apply_symm_apply _
  by_cases hal : (a : ℕ) < n + 1
  · rcases (Nat.le_of_lt_succ hal).lt_or_eq with hlt | heq
    · have : u (Fin.castAdd 1 ⟨a, hal⟩) < u (Fin.castAdd 1 (Fin.last n)) :=
        hmono (a := ⟨a, hal⟩) (b := Fin.last n) (Fin.lt_def.mpr (by simpa using hlt))
      have hcast : Fin.castAdd 1 (⟨a, hal⟩ : Fin (n + 1)) = a := Fin.ext rfl
      rw [hcast, hua] at this
      exact absurd this (not_lt.mpr (Fin.le_last _))
    · have hcast : Fin.castAdd 1 (Fin.last n) = a := Fin.ext (by simp [heq])
      rw [hcast, hua]
  · have hal' : a = Fin.last (n + 1) := Fin.ext (by have := a.isLt; simp; omega)
    refine absurd ?_ hne
    have hmem : u ∈ (permCoxeterSystem (n + 1 + 1)).parabolic (blockParabolicSet (n + 1) 1) := by
      rw [permCoxeterSystem_parabolic_blockParabolicSet]
      exact mem_range_finSumPermHom_of_apply_last (hal' ▸ hua)
    exact CoxeterSystem.IsMinimalCosetRep.eq_of_inv_mul_mem (permCoxeterSystem _) hu
      ((permCoxeterSystem _).isMinimalCosetRep_one _) (by simpa using inv_mem hmem)

/-- **Every `(n + 1, 1)`-shuffle other than the identity crosses the last two letters first.**
It is `(x ⊕ 1) s_n` for an `(n, 1)`-shuffle `x`. -/
theorem exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet
    {u : Perm (Fin (n + 1 + 1))}
    (hu : (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u)
    (hne : u ≠ 1) :
    ∃ x, (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x ∧
      u = finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩ := by
  have hmono := (isMinimalCosetRep_blockParabolicSet_iff.mp hu).1
  set t : Perm (Fin (n + 1 + 1)) := transposition ⟨n, by omega⟩ with ht
  have hlast : (strandSucc (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) : Fin (n + 1 + 1)) =
      Fin.last (n + 1) := Fin.ext (by simp)
  have hstrand : (strand (⟨n, by omega⟩ : Fin (n + 1 + 1 - 1)) : Fin (n + 1 + 1)) =
      Fin.castAdd 1 (Fin.last n) := Fin.ext (by simp)
  have hn := apply_castAdd_last_of_isMinimalCosetRep_blockParabolicSet hu hne
  -- So `u s_n` fixes the last letter and is a block permutation `x ⊕ 1`.
  have hfix : (u * t) (Fin.last (n + 1)) = Fin.last (n + 1) := by
    rw [Perm.mul_apply, ht, transposition_eq_swap, ← hlast, swap_apply_right, hstrand, hn, hlast]
  have hrange := mem_range_finSumPermHom_of_apply_last hfix
  obtain ⟨⟨x, τ⟩, hxτ⟩ := hrange
  rw [finSumPermHom_apply, Subsingleton.elim τ 1] at hxτ
  have hut : u = finSumPerm x 1 * t := by
    rw [hxτ, mul_assoc, ht, ← permCoxeterSystem_simple, CoxeterSystem.simple_mul_simple_self,
      mul_one]
  refine ⟨x, isMinimalCosetRep_blockParabolicSet_iff.mpr
    ⟨fun a b hab ↦ ?_, fun a b hab ↦ absurd hab (by simp [Subsingleton.elim a b])⟩, hut⟩
  have hval (i : Fin n) : (x (Fin.castAdd 1 i) : ℕ) = u (Fin.castAdd 1 (Fin.castAdd 1 i)) := by
    rw [hut, Perm.mul_apply, val_finSumPerm_mul_transposition_castAdd]
    simp only [Fin.val_castAdd, Fin.is_lt, dite_true]
    rfl
  rw [Fin.lt_def, hval, hval]
  exact Fin.lt_def.mp (hmono (Fin.strictMono_castAdd 1 hab))

/-- A word of `S_(n+1)` placed on the first `n + 1` letters and followed by `s_n` spells
`(x ⊕ 1) s_n`, where `x` is the permutation spelled by the word. -/
theorem permCoxeterSystem_wordProd_map_append_singleton (ω : List (Fin (n + 1 - 1))) :
    (permCoxeterSystem (n + 1 + 1)).wordProd
        (ω.map (fun r : Fin (n + 1 - 1) ↦ (⟨r, by omega⟩ : Fin (n + 1 + 1 - 1))) ++
          [⟨n, by omega⟩]) =
      finSumPerm ((permCoxeterSystem (n + 1)).wordProd ω) (1 : Perm (Fin 1)) *
        transposition ⟨n, by omega⟩ := by
  have h := permCoxeterSystem_wordProd_append_map (k := n + 1) (l := 1) ω []
  rw [List.map_nil, List.append_nil, CoxeterSystem.wordProd_nil] at h
  rw [CoxeterSystem.wordProd_append, h, CoxeterSystem.wordProd_singleton, permCoxeterSystem_simple]

/-- A reduced word of `S_(n+1)` placed on the first `n + 1` letters and followed by `s_n` is
reduced. -/
theorem _root_.CoxeterSystem.IsReduced.map_append_singleton_finSumPerm {ω : List (Fin (n + 1 - 1))}
    (hω : (permCoxeterSystem (n + 1)).IsReduced ω) :
    (permCoxeterSystem (n + 1 + 1)).IsReduced
      (ω.map (fun r : Fin (n + 1 - 1) ↦ (⟨r, by omega⟩ : Fin (n + 1 + 1 - 1))) ++
        [⟨n, by omega⟩]) := by
  rw [CoxeterSystem.IsReduced, permCoxeterSystem_wordProd_map_append_singleton,
    permCoxeterSystem_length_finSumPerm_mul_transposition, hω.eq, List.length_append,
    List.length_map, List.length_singleton]


noncomputable section

variable (n)

/-- The `(n + 1, 1)`-shuffles other than the identity: the permutations `(x ⊕ 1) s_n` with `x`
an `(n, 1)`-shuffle. -/
abbrev IsLastLetterCrossingShuffle (u : Perm (Fin (n + 1 + 1))) : Prop :=
  ∃ x, (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x ∧
    u = finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩

/-- Crossing shuffles are exactly the nonidentity minimal representatives for the last block. -/
theorem isLastLetterCrossingShuffle_iff {u : Perm (Fin (n + 1 + 1))} :
    IsLastLetterCrossingShuffle n u ↔
      (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u ∧
        u ≠ 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨isMinimalCosetRep_blockParabolicSet_finSumPerm_mul_transposition hx, ?_⟩
    intro heq
    have hlen := permCoxeterSystem_length_finSumPerm_mul_transposition x
    rw [heq, CoxeterSystem.length_one] at hlen
    omega
  · rintro ⟨hu, hne⟩
    exact exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet hu hne

open Classical in
/-- Reduced words for the `(n + 1, 1)`-shuffles: on `(x ⊕ 1) s_n`, the chosen reduced word of `x`
followed by `s_n`. -/
def lastLetterShuffleWord (u : Perm (Fin (n + 1 + 1))) : List (Fin (n + 1 + 1 - 1)) :=
  if h : IsLastLetterCrossingShuffle n u then
    ((permCoxeterSystem (n + 1)).reducedWord h.choose).map
      (fun r : Fin (n + 1 - 1) ↦ (⟨r, by omega⟩ : Fin (n + 1 + 1 - 1))) ++ [⟨n, by omega⟩]
  else (permCoxeterSystem (n + 1 + 1)).reducedWord u

/-- Outside the crossing shuffles, use the chosen reduced word of the permutation. -/
theorem lastLetterShuffleWord_eq_reducedWord_of_not_isLastLetterCrossingShuffle
    {u : Perm (Fin (n + 1 + 1))} (h : ¬ IsLastLetterCrossingShuffle n u) :
    lastLetterShuffleWord n u = (permCoxeterSystem (n + 1 + 1)).reducedWord u := by
  rw [lastLetterShuffleWord, dite_eq_right h]

/-- The chosen last-letter shuffle word is reduced. -/
theorem isReduced_lastLetterShuffleWord (u : Perm (Fin (n + 1 + 1))) :
    (permCoxeterSystem (n + 1 + 1)).IsReduced (lastLetterShuffleWord n u) := by
  unfold lastLetterShuffleWord
  split_ifs with h
  · exact CoxeterSystem.IsReduced.map_append_singleton_finSumPerm
      ((permCoxeterSystem (n + 1)).isReduced_reducedWord _)
  · exact (permCoxeterSystem _).isReduced_reducedWord u

/-- The chosen last-letter shuffle word represents its permutation. -/
@[simp↓]
theorem wordProd_lastLetterShuffleWord (u : Perm (Fin (n + 1 + 1))) :
    (permCoxeterSystem (n + 1 + 1)).wordProd (lastLetterShuffleWord n u) = u := by
  unfold lastLetterShuffleWord
  split_ifs with h
  · rw [permCoxeterSystem_wordProd_map_append_singleton,
      CoxeterSystem.wordProd_reducedWord, ← h.choose_spec.2]
  · exact (permCoxeterSystem _).wordProd_reducedWord u

/-- A shuffle without a last crossing has the empty word. -/
theorem lastLetterShuffleWord_eq_nil_of_isMinimalCosetRep_of_not_isLastLetterCrossingShuffle
    {u : Perm (Fin (n + 1 + 1))}
    (hu : (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u)
    (h : ¬ IsLastLetterCrossingShuffle n u) : lastLetterShuffleWord n u = [] := by
  have hu1 : u = 1 := by
    by_contra hne
    exact h (exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet hu hne)
  rw [lastLetterShuffleWord, dite_eq_right_of_eq_false (eq_false h), hu1,
    CoxeterSystem.reducedWord_one]

/-- Two crossing shuffles `(x ⊕ 1) s_n` determine `x`. -/
theorem isLastLetterCrossingShuffle_choose_eq {x : Perm (Fin (n + 1))}
    (h : IsLastLetterCrossingShuffle n
      (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩)) :
    h.choose = x := by
  have h' : finSumPermHom (n + 1) 1 (h.choose, 1) = finSumPermHom (n + 1) 1 (x, 1) := by
    rw [finSumPermHom_apply, finSumPermHom_apply]
    exact (mul_left_inj _).mp h.choose_spec.2.symm
  exact congrArg Prod.fst (finSumPermHom_injective _ _ h')

/-- On `(x ⊕ 1) s_n`, the shuffle word appends the last transposition to the reduced word of `x`. -/
theorem lastLetterShuffleWord_finSumPerm_mul_transposition {x : Perm (Fin (n + 1))}
    (hx : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x) :
    lastLetterShuffleWord n
        (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩) =
      ((permCoxeterSystem (n + 1)).reducedWord x).map
        (fun r : Fin (n + 1 - 1) ↦ (⟨r, by omega⟩ : Fin (n + 1 + 1 - 1))) ++
          [⟨n, by omega⟩] := by
  have h : IsLastLetterCrossingShuffle n
      (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩) := ⟨x, hx, rfl⟩
  rw [lastLetterShuffleWord, dite_eq_left h, isLastLetterCrossingShuffle_choose_eq n h]

end

end TauCeti
