/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Factorization
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Multiplicities of primes in multinomial coefficients, and fiber counts

Successively choosing the parts of a multinomial coefficient lets us apply the binomial
multiplicity bound from Kummer's theorem to each choice. The resulting size bound is useful
for clearing multinomial denominators in a local ring.

By comparing coefficients in `(∑ j : α, X j) ^ Fintype.card ι`, the number of functions
`e : ι → α` whose fiber cardinalities equal a given tuple `k` with `∑ j, k j = Fintype.card ι`
is `Nat.multinomial Finset.univ k` (`Finset.card_filter_count_eq_multinomial`).
-/

public section

namespace Finset

/-- The multiplicity of `p` in a multinomial coefficient for `s.card` parts is bounded by
`s.card - 1` times the base-`p` logarithm of the sum of the parts. -/
theorem factorization_multinomial_le_mul_log {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (Nat.multinomial s a).factorization p ≤ (s.card - 1) * Nat.log p (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hcard : 1 ≤ s.card := hs.card_pos
    rw [Nat.multinomial_cons hi, Nat.factorization_mul
      (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos s a).ne', Finsupp.add_apply,
      sum_cons, card_cons, Nat.add_sub_cancel]
    calc
      _ ≤ Nat.log p (a i + ∑ j ∈ s, a j) + (s.card - 1) * Nat.log p (a i + ∑ j ∈ s, a j) :=
        add_le_add Nat.factorization_choose_le_log
          (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.le_add_left _ _))))
      _ = _ := by rw [← one_add_mul, Nat.add_comm 1, Nat.sub_add_cancel hcard]

/-- The number of functions `e : ι → α` whose fiber cardinalities `j ↦ #{i | e i = j}` equal a
given tuple `k ∈ piAntidiag Finset.univ (Fintype.card ι)` is `Nat.multinomial Finset.univ k`. -/
theorem card_filter_count_eq_multinomial {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {k : α → ℕ}
    (hk : k ∈ piAntidiag (univ : Finset α) (Fintype.card ι)) :
    #{e : ι → α | (fun j : α => #{i : ι | e i = j}) = k} = Nat.multinomial univ k := by
  classical
  let c (e : ι → α) : α → ℕ := fun j => #{i : ι | e i = j}
  have hmul_prod (e : ι → α) :
      (∏ i : ι, (MvPolynomial.X (e i) : MvPolynomial α ℕ)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (c e)) 1 := by
    have h1 := MvPolynomial.prod_X_comp_pow (A := ℕ) e (fun _ => 1) (univ : Finset ι)
    simp only [pow_one] at h1
    rw [h1]
    refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℕ)) ?_
    ext j
    rw [Finset.sum_apply']
    simp only [c, Finsupp.single_apply, sum_boole, Nat.cast_id]
    simp
  have hpow_lhs : ((∑ j : α, (MvPolynomial.X j : MvPolynomial α ℕ)) ^ Fintype.card ι) =
      ∑ e : ι → α, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (c e)) 1 := by
    have hprod_const : (∑ j : α, (MvPolynomial.X j : MvPolynomial α ℕ)) ^ Fintype.card ι =
        ∏ _i : ι, ∑ j : α, MvPolynomial.X j := by simp
    rw [hprod_const, Fintype.prod_sum]
    exact sum_congr rfl fun e _ => hmul_prod e
  have hpow_rhs : ((∑ j : α, (MvPolynomial.X j : MvPolynomial α ℕ)) ^ Fintype.card ι) =
      ∑ m ∈ piAntidiag (univ : Finset α) (Fintype.card ι),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (Nat.multinomial univ m) := by
    rw [sum_pow_eq_sum_piAntidiag univ (fun j => (MvPolynomial.X j : MvPolynomial α ℕ))
      (Fintype.card ι)]
    refine sum_congr rfl fun m _ => ?_
    have hterm : (∏ j : α, (MvPolynomial.X j : MvPolynomial α ℕ) ^ m j) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
      have hsub := MvPolynomial.prod_X_comp_pow (A := ℕ) (id : α → α) m (univ : Finset α)
      simp only [id_eq] at hsub
      rw [hsub]
      refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℕ)) ?_
      ext j
      rw [Finset.sum_apply']
      simp [Finsupp.single_apply]
    rw [hterm, ← nsmul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hcoeff := congrArg (fun p : MvPolynomial α ℕ =>
      p.coeff (Finsupp.equivFunOnFinite.symm k)) (hpow_lhs.symm.trans hpow_rhs)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finsupp.equivFunOnFinite.symm.injective.eq_iff] at hcoeff
  simpa [c, sum_boole, hk] using hcoeff

end Finset
