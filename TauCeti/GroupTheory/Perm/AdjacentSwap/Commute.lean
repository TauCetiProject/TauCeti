/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Basic

/-!
# Commutation of adjacent transpositions

The adjacent transpositions `(i i+1)` and `(i+1 i+2)` of `Fin (n + 1)` do not commute: their two
products are the two three-cycles on `i`, `i+1`, `i+2`, which `TauCeti.swap_mul_swap_apply_left`
and `TauCeti.swap_mul_swap_apply_right` tell apart at the point `i`.

It follows that the noncommutation graph of the adjacent transpositions, which joins two of them
when they do not commute, is connected: a set `J` of indices such that every `(i i+1)` with
`i ∈ J` commutes with every `(j j+1)` with `j ∉ J` is empty or everything. This is the statement
that the Coxeter graph of type `A` is a path, and it is the combinatorial input to the
irreducibility of the Weyl groups of type `A`.

## Main results

* `TauCeti.eq_empty_or_eq_univ_of_swap_castSucc_succ_mul_comm`: a set of indices whose adjacent
  transpositions commute with those of its complement is empty or everything.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter IV, §1.9.
-/

public section

namespace TauCeti

open Equiv

/-- **The noncommutation graph of the adjacent transpositions is connected**: the Coxeter graph of
type `A` is a path. A set `J` of indices such that every adjacent transposition `(i i+1)` with
`i ∈ J` commutes with every adjacent transposition `(j j+1)` with `j ∉ J` is empty or
everything. -/
theorem eq_empty_or_eq_univ_of_swap_castSucc_succ_mul_comm {n : ℕ} (J : Set (Fin n))
    (hJ : ∀ i ∈ J, ∀ j ∉ J, swap i.castSucc i.succ * swap j.castSucc j.succ =
      swap j.castSucc j.succ * swap i.castSucc i.succ) :
    J = ∅ ∨ J = Set.univ := by
  cases n with
  | zero => exact Or.inl (Set.eq_empty_of_isEmpty J)
  | succ n =>
    -- The adjacent transpositions of neighbouring indices `i` and `i + 1` do not commute.
    have hne (i : Fin n) : swap i.castSucc.castSucc i.castSucc.succ *
        swap i.succ.castSucc i.succ.succ ≠
          swap i.succ.castSucc i.succ.succ * swap i.castSucc.castSucc i.castSucc.succ := by
      have hlt : i.castSucc.succ < i.succ.succ := Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ
      rw [← Fin.succ_castSucc]
      intro h
      -- One product carries `i` to `i + 1`, the other carries it to `i + 2`.
      have h' := Equiv.congr_fun h i.castSucc.castSucc
      rw [swap_mul_swap_apply_left Fin.castSucc_lt_succ.ne (Fin.castSucc_lt_succ.trans hlt).ne',
        swap_comm _ i.succ.succ, swap_comm i.castSucc.castSucc, swap_mul_swap_apply_right] at h'
      exact hlt.ne h'
    -- Hence membership in `J` passes between neighbours, and so between any two indices.
    have hstep (i : Fin n) : (i.castSucc ∈ J) = (i.succ ∈ J) :=
      propext ⟨fun hi ↦ by_contra fun hj ↦ hne i (hJ _ hi _ hj),
        fun hj ↦ by_contra fun hi ↦ hne i (hJ _ hj _ hi).symm⟩
    have hlt {i j : Fin (n + 1)} (hij : i < j) : (i ∈ J) = (j ∈ J) :=
      (Fin.liftFun_iff_succ (· = ·)).mpr hstep hij
    refine J.eq_empty_or_nonempty.imp_right fun ⟨i₀, hi₀⟩ ↦ Set.eq_univ_of_forall fun j ↦ ?_
    rcases lt_trichotomy i₀ j with h | rfl | h
    · exact hlt h ▸ hi₀
    · exact hi₀
    · exact hlt h ▸ hi₀

end TauCeti
