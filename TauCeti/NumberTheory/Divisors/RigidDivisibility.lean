/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Data.Nat.ExactDivisor

/-!
# Rigid divisibility over divisor products

A sequence `c : ℕ → ℕ` of positive integers is rigidly divisible when every prime `p` dividing
some `c n` has an index `m` such that the exponent of `p` in `c n` is the exponent of `p` in
`c m` when `m ∣ n`, and `0` otherwise. Such a sequence is `c n = ∏ d ∣ n, b d` for a pairwise
coprime sequence `b`, since each prime divides exactly one `b m`. For integer sequences, the signs
of such a factorization can be restored recursively, one index at a time.

## Main results

* `TauCeti.exists_prod_divisors_eq_coprime_of_rigid`: a rigidly divisible sequence is the
  product over divisors of a pairwise coprime sequence.
* `TauCeti.exists_prod_divisors_eq_of_prod_divisors_eq_natAbs`: restoring the signs.

## References

* M. Stoll, *Galois groups over ℚ of some iterated polynomials*, Arch. Math. (Basel) 59 (1992),
  239–244, Lemma 1.1 and its proof.
* R. Jones, *Galois representations from pre-image trees: an arboreal survey*, arXiv:1402.6018v1,
  §2.2, p. 11, for rigid divisibility sequences and their primitive parts.
-/

public section

namespace TauCeti

/-- **Divisor products of selected prime powers.** Suppose that every prime occurring in `c` at a
positive index satisfies `P` at a unique index,
and that `P p m` means that the exponent of `p` in `c n`, `n ≥ 1`, is its exponent in `c m` when
`m ∣ n` and `0` otherwise. Then multiplying the selected parts at the divisors of `n` gives
`c n`. -/
private theorem prod_divisors_prodPrimePow {c : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    [∀ p n, Decidable (P p n)]
    (hP : ∀ p m, P p m → ∀ n, 0 < n →
      (c n).factorization p = if m ∣ n then (c m).factorization p else 0)
    (hrigid : ∀ p, p.Prime → (∃ n, 0 < n ∧ p ∣ c n) → ∃ m, P p m)
    (huniq : ∀ p m m', P p m → P p m' → m = m')
    {n : ℕ} (hn : 0 < n) (hc : c n ≠ 0) :
    ∏ d ∈ n.divisors, Nat.prodPrimePow (c d) ((c d).primeFactors.filter (P · d)) = c n := by
  classical
  have hb0 (d : ℕ) : Nat.prodPrimePow (c d) ((c d).primeFactors.filter (P · d)) ≠ 0 :=
    Nat.isExactDivisor_prodPrimePow.pos.ne'
  refine Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.2 fun d _ ↦ hb0 d) hc
    fun p ↦ ?_
  rw [Nat.factorization_prod fun d _ ↦ hb0 d]
  simp only [FunLike.coe_sum, Finset.sum_apply, TauCeti.Nat.factorization_prodPrimePow_filter]
  rcases em (∃ m, P p m) with ⟨m, hm⟩ | hex
  · have hiff (d : ℕ) : P p d ↔ d = m := ⟨fun h ↦ huniq p d m h hm, fun h ↦ h ▸ hm⟩
    simp only [hiff, Finset.sum_ite_eq', Nat.mem_divisors, ne_eq, hn.ne',
      not_false_eq_true, and_true]
    exact (hP p m hm n hn).symm
  · simp only [not_exists] at hex
    rw [Finset.sum_eq_zero fun d _ ↦ by simp only [hex d, ↓reduceIte], eq_comm]
    by_contra h0
    have hp : p.Prime := by_contra fun hp ↦ h0 (Nat.factorization_eq_zero_of_not_prime _ hp)
    obtain ⟨m, hm⟩ := hrigid p hp ⟨n, hn, Nat.dvd_of_factorization_pos h0⟩
    exact hex m hm

/-- A sequence of positive integers in which every prime first appears at an index `m`, and then
with the same exponent exactly at the multiples of `m`, is the product over divisors of a
pairwise coprime sequence. -/
theorem exists_prod_divisors_eq_coprime_of_rigid {c : ℕ → ℕ} (hc : ∀ n, 0 < n → c n ≠ 0)
    (hrigid : ∀ p, p.Prime → (∃ n, 0 < n ∧ p ∣ c n) → ∃ m, 0 < m ∧ 0 < (c m).factorization p ∧
      ∀ n, 0 < n → (c n).factorization p = if m ∣ n then (c m).factorization p else 0) :
    ∃ b : ℕ → ℕ, (∀ n, 0 < n → ∏ d ∈ n.divisors, b d = c n) ∧
      ∀ m n, m ≠ n → (b m).Coprime (b n) := by
  classical
  -- `P p m` says that `m` is the index of the prime `p`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ p m, P p m ↔ 0 < m ∧ 0 < (c m).factorization p ∧
      ∀ n, 0 < n → (c n).factorization p = if m ∣ n then (c m).factorization p else 0 :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩ -- by definition
  have hdvd : ∀ p m m', P p m → P p m' → m ∣ m' := fun p m m' h h' ↦ by
    rw [hP] at h h'
    by_contra hd
    simpa [hd, h'.2.1.ne'] using h.2.2 m' h'.1
  have huniq : ∀ p m m', P p m → P p m' → m = m' :=
    fun p m m' h h' ↦ Nat.dvd_antisymm (hdvd p m m' h h') (hdvd p m' m h' h)
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ n,
      b n = Nat.prodPrimePow (c n) ((c n).primeFactors.filter (P · n)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hb0 : ∀ n, b n ≠ 0 := fun n ↦ by
    rw [hb]
    exact Nat.isExactDivisor_prodPrimePow.pos.ne'
  have hfac : ∀ n q, (b n).factorization q = if P q n then (c n).factorization q else 0 :=
    fun n q ↦ by rw [hb, TauCeti.Nat.factorization_prodPrimePow_filter]
  refine ⟨b, fun n hn ↦ ?_, fun m n hmn ↦ ?_⟩
  · simp only [hb]
    exact prod_divisors_prodPrimePow
      (fun p m h ↦ ((hP p m).1 h).2.2)
      (fun p hp h ↦ let ⟨m, hm⟩ := hrigid p hp h; ⟨m, (hP p m).2 hm⟩) huniq hn (hc n hn)
  · refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ hmn ?_
    have key : ∀ k, p ∣ b k → P p k := fun k hk ↦ by
      by_contra h
      simpa [hfac, h] using hp.factorization_pos_of_dvd (hb0 k) hk
    exact huniq p m n (key m hpm) (key n hpn)

/-- If the absolute values of an integer sequence are divisor products of a natural sequence
`c`, then the integer sequence itself is a divisor product of signed values of `c`. -/
theorem exists_prod_divisors_eq_of_prod_divisors_eq_natAbs {x : ℕ → ℤ} {c : ℕ → ℕ}
    (hc : ∀ n, 0 < n → ∏ d ∈ n.divisors, c d = (x n).natAbs) :
    ∃ b : ℕ → ℤ, (∀ n, (b n).natAbs = c n) ∧ ∀ n, 0 < n → ∏ d ∈ n.divisors, b d = x n := by
  let step (n : ℕ) (previous : ∀ d : ℕ, d < n → ℤ) : ℤ :=
    let P := ∏ d ∈ n.properDivisors.attach,
      previous d.val (Nat.mem_properDivisors.mp d.property).right
    if x n = (c n : ℤ) * P then (c n : ℤ) else -(c n : ℤ)
  let b : ℕ → ℤ := Nat.lt_wfRel.wf.fix step
  have hb (n : ℕ) :
      b n = if x n = (c n : ℤ) * ∏ d ∈ n.properDivisors, b d then (c n : ℤ) else -(c n : ℤ) := by
    -- Expose one recursive step of the local definition `b` on the left.
    change Nat.lt_wfRel.wf.fix step n = _
    rw [WellFounded.fix_eq]
    simp only [step, Finset.prod_attach, b]
  have hnat (n : ℕ) : (b n).natAbs = c n := by
    rw [hb]
    split_ifs <;> simp
  refine ⟨b, hnat, fun n hn ↦ ?_⟩
  have hAbs : (x n).natAbs = ((c n : ℤ) * ∏ d ∈ n.properDivisors, b d).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_prod]
    simp_rw [hnat]
    rw [← Finset.prod_insert Nat.self_notMem_properDivisors, Nat.insert_self_properDivisors hn.ne']
    exact (hc n hn).symm
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.prod_insert Nat.self_notMem_properDivisors]
  conv_lhs => rw [hb n]
  split_ifs with h
  · exact h.symm
  · rcases Int.natAbs_eq_natAbs_iff.mp hAbs with he | he
    · exact (h he).elim
    · simpa only [neg_mul] using he.symm

end TauCeti
