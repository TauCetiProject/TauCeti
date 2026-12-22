/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Cyclic contractions of matrix entries

Let `Y` be a multiplicative family of square matrices over a commutative semiring. A permutation
`σ` of a finite type contracts the entries `Y (w l) (i (σ l)) (i l)` along the cycles of `σ`: the
sum over all index tuples `i` is a product of traces of products of the matrices `Y (w l)`, by
`Matrix.sum_prod_apply_perm_eq_prod_trace_list_ofFn_orbit`. This file proves the consequence that
is used to express cycle-trace functions through traces of words: the contraction lies in every
subsemiring that contains the traces of the family.

## Main results

* `Matrix.sum_prod_apply_perm_mem`: for a multiplicative family `Y` of matrices, the sum over index
  tuples `i : κ → ι` of `∏ l, Y (w l) (i (σ l)) (i l)` lies in every subsemiring that
  contains `trace (Y a)` for all `a`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11 (Remark 11.8).
-/

public section

open Equiv

namespace Matrix

/-- The product of a nonempty list of members of a multiplicative family is a member. -/
private theorem exists_list_ofFn_prod_eq {H M : Type*} [Mul H] [Monoid M] (Y : H → M)
    (hm : ∀ a b, Y (a * b) = Y a * Y b) {n : ℕ} (v : Fin (n + 1) → H) :
    ∃ h, (List.ofFn fun t ↦ Y (v t)).prod = Y h := by
  induction n with
  | zero => exact ⟨v 0, by simp⟩
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih fun t ↦ v t.succ
    exact ⟨v 0 * h, by rw [List.ofFn_succ, List.prod_cons, hh, hm]⟩

/-- For a multiplicative family `Y` of matrices, the sum over index tuples of the entries
`Y (w l) (i (σ l)) (i l)` contracted along a permutation `σ` lies in every subsemiring that
contains the traces of the matrices `Y a`. -/
theorem sum_prod_apply_perm_mem {ι κ R H : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] [Mul H] (Y : H → Matrix ι ι R) (hm : ∀ a b, Y (a * b) = Y a * Y b)
    (S : Subsemiring R) (ht : ∀ a, (Y a).trace ∈ S) (w : κ → H) (σ : Perm κ) :
    ∑ i : κ → ι, ∏ l, Y (w l) (i (σ l)) (i l) ∈ S := by
  classical
  -- The orbit decomposition is stated with the classical decidable equality.
  obtain rfl := Subsingleton.elim ‹DecidableEq κ› fun a b ↦ Classical.propDecidable (a = b)
  -- Put `l = σ⁻¹ m`. Then the contraction is a product of traces over the orbits of `σ⁻¹`.
  have hσ : ∑ i : κ → ι, ∏ l, Y (w l) (i (σ l)) (i l) =
      ∑ i : κ → ι, ∏ m, Y (w (σ⁻¹ m)) (i m) (i (σ⁻¹ m)) :=
    Finset.sum_congr rfl fun i _ ↦ Fintype.prod_equiv σ _ _ fun l ↦ by simp
  rw [hσ, sum_prod_apply_perm_eq_prod_trace_list_ofFn_orbit σ⁻¹ fun m ↦ Y (w (σ⁻¹ m))]
  refine S.prod_mem fun ω _ ↦ ?_
  -- Each orbit is nonempty, so the product along it is a member of the family.
  have hpos := MulAction.period_pos_of_orderOf_pos (orderOf_pos σ⁻¹) ω.out
  rw [MulAction.period_eq_minimalPeriod] at hpos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨h, hh⟩ := exists_list_ofFn_prod_eq Y hm fun t : Fin (n + 1) ↦
    w (σ⁻¹ ((σ⁻¹ ^ (t : ℕ)) ω.out))
  have key : (List.ofFn fun t : Fin (Function.minimalPeriod (σ⁻¹ • ·) ω.out) ↦
      Y (w (σ⁻¹ ((σ⁻¹ ^ (t : ℕ)) ω.out)))).prod = Y h :=
    (congrArg List.prod (List.ofFn_congr hn _)).trans hh
  rw [key]
  exact ht h

end Matrix
