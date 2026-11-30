/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Data.Nat.Prime.Finset
import TauCeti.Data.Nat.Squarefree

/-!
# Selberg pseudocharacters

For a multiplicative arithmetic function `f`, the function `n ↦ f (gcd r n)` retains the
local factors of `f` at the primes of a squarefree modulus `r`, without their exponents.
Products of two such functions have a finite divisor-sum expansion. For `f = μ · φ` the
reciprocally weighted correlation coefficients vanish off the diagonal and give the totient
on the diagonal. This is the cancellation in the pseudocharacter large-sieve argument.

The definitions and correlation identities follow M. Jutila, *On Linnik's constant*,
Math. Scand. 41 (1977), 45–62, (1.2) and Lemmas 2–3.
-/

public section

open Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The Selberg pseudocharacter of `f` at modulus `r`. For multiplicative `f` and squarefree
`r`, this is the product of `f p` over the primes dividing both `r` and the input. -/
def selbergPseudocharacter {R : Type*} [Zero R] (f : ArithmeticFunction R) (r : ℕ) : ℕ → R :=
  fun n ↦ f (r.gcd n)

/-- The value of the pseudocharacter at an integer is given by the corresponding gcd. -/
theorem selbergPseudocharacter_apply {R : Type*} [Zero R] (f : ArithmeticFunction R) (r n : ℕ) :
    f.selbergPseudocharacter r n = f (r.gcd n) := (rfl)

/-- A Selberg pseudocharacter is periodic modulo its defining modulus. -/
theorem periodic_selbergPseudocharacter {R : Type*} [Zero R] (f : ArithmeticFunction R) (r : ℕ) :
    Function.Periodic (f.selbergPseudocharacter r) r :=
  (Nat.periodic_gcd r).comp f

/-- A Selberg pseudocharacter takes the value `f 1` at inputs coprime to its modulus. -/
theorem selbergPseudocharacter_of_coprime {R : Type*} [Zero R] (f : ArithmeticFunction R)
    {r n : ℕ} (h : r.Coprime n) : f.selbergPseudocharacter r n = f 1 := by
  rw [selbergPseudocharacter_apply, h.gcd_eq_one]

/-- At a prime, the pseudocharacter retains `f p` if the prime divides the modulus. -/
theorem selbergPseudocharacter_apply_prime {R : Type*} [Zero R] (f : ArithmeticFunction R)
    (r : ℕ) {p : ℕ} (hp : p.Prime) :
    f.selbergPseudocharacter r p = if p ∣ r then f p else f 1 := by
  split_ifs with h
  · rw [selbergPseudocharacter_apply, Nat.gcd_eq_right h]
  · exact f.selbergPseudocharacter_of_coprime (hp.coprime_iff_not_dvd.mpr h).symm

/-- Selberg pseudocharacters of multiplicative functions multiply on coprime inputs. -/
theorem IsMultiplicative.selbergPseudocharacter_mul {R : Type*} [MonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) (r : ℕ) {m n : ℕ} (h : m.Coprime n) :
    f.selbergPseudocharacter r (m * n) =
      f.selbergPseudocharacter r m * f.selbergPseudocharacter r n := by
  simp only [selbergPseudocharacter_apply, h.gcd_mul r]
  exact hf.map_mul_of_coprime (h.coprime_dvd_left (Nat.gcd_dvd_right ..) |>.coprime_dvd_right
    (Nat.gcd_dvd_right ..))

/-- For a squarefree modulus, the pseudocharacter is the product of its values at the
prime factors of the input. The input need not itself be squarefree. -/
theorem IsMultiplicative.prod_selbergPseudocharacter_primeFactors {R : Type*} [CommMonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) {r n : ℕ} (hr : Squarefree r)
    (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, f.selbergPseudocharacter r p) = f.selbergPseudocharacter r n := by
  have hg := hr.squarefree_of_dvd (Nat.gcd_dvd_left r n)
  rw [selbergPseudocharacter_apply, ← hf.prod_primeFactors hg,
    Nat.primeFactors_gcd hr.ne_zero hn, inter_comm r.primeFactors]
  rw [← Finset.prod_ite_mem]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [f.selbergPseudocharacter_apply_prime r (prime_of_mem_primeFactors hp), hf.map_one]
    simp [Nat.mem_primeFactors, hr.ne_zero, prime_of_mem_primeFactors hp]

/-- The local correlation coefficients of two Selberg pseudocharacters. For squarefree
`r` and `t` they give the finite divisor-sum expansion of their pointwise product. -/
def selbergCorrelationCoeff {R : Type*} [CommRing R] (f : ArithmeticFunction R) (r t : ℕ) :
    ArithmeticFunction R where
  toFun d := if d ∈ (r.lcm t).divisors then
    ∏ p ∈ d.primeFactors, (f.selbergPseudocharacter r p * f.selbergPseudocharacter t p - 1)
    else 0
  map_zero' := ite_eq_right fun h ↦
    (Nat.mem_divisors.mp h).2 (Nat.zero_dvd.mp (Nat.dvd_of_mem_divisors h))

/-- The correlation coefficients are given by their local factors on the divisors
of the least common multiple, and vanish elsewhere. -/
theorem selbergCorrelationCoeff_apply {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    (r t d : ℕ) : f.selbergCorrelationCoeff r t d = if d ∈ (r.lcm t).divisors then
      ∏ p ∈ d.primeFactors, (f.selbergPseudocharacter r p * f.selbergPseudocharacter t p - 1)
      else 0 := (rfl)

/-- The finite Euler factorization of the correlation coefficients weighted by a product of
local weights. A sum over any squarefree divisor of the common modulus is allowed. -/
theorem sum_selbergCorrelationCoeff_mul_prod_primeFactors {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) {r t m : ℕ} (hm : Squarefree m)
    (hmt : m ∈ (r.lcm t).divisors) (w : ℕ → R) :
    ∑ d ∈ m.divisors, f.selbergCorrelationCoeff r t d * (∏ p ∈ d.primeFactors, w p) =
      ∏ p ∈ m.primeFactors,
        (1 + (f.selbergPseudocharacter r p * f.selbergPseudocharacter t p - 1) * w p) := by
  let c p := (f.selbergPseudocharacter r p * f.selbergPseudocharacter t p - 1) * w p
  have hc := (isMultiplicative_zeta.natCast (R := R)).prodPrimeFactors_add_of_squarefree
    (IsMultiplicative.prodPrimeFactors c) hm
  rw [prodPrimeFactors_apply hm.ne_zero, mul_comm, coe_mul_zeta_apply] at hc
  refine (sum_congr rfl ?_).trans (hc.symm.trans (prod_congr rfl ?_))
  · intro d hd
    have hdl : d ∈ (r.lcm t).divisors := Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hmt),
        Nat.ne_zero_of_mem_divisors hmt⟩
    have hd₀ := (Nat.pos_of_mem_divisors hd).ne'
    rw [selbergCorrelationCoeff_apply, ite_eq_left hdl, prodPrimeFactors_apply hd₀,
      ← Finset.prod_mul_distrib]
  · intro p hp
    have hp' := prime_of_mem_primeFactors hp
    simp [c, zeta_apply_ne hp'.ne_zero, hp'.ne_zero, hp'.primeFactors]

/-- The product of two pseudocharacters is the divisor sum of their correlation coefficients.
At `n = 0` the gcd formulation still gives the correct sum over the whole common modulus. -/
theorem IsMultiplicative.selbergPseudocharacter_mul_eq_sum {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) {r t : ℕ}
    (hr : Squarefree r) (ht : Squarefree t) (n : ℕ) :
    f.selbergPseudocharacter r n * f.selbergPseudocharacter t n =
      ∑ d ∈ ((r.lcm t).gcd n).divisors, f.selbergCorrelationCoeff r t d := by
  let m := (r.lcm t).gcd n
  have hrt := hr.nat_lcm ht
  have hm := hrt.squarefree_of_dvd (Nat.gcd_dvd_left (r.lcm t) n)
  have hmd : m ∈ (r.lcm t).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hrt.ne_zero⟩
  have h := f.sum_selbergCorrelationCoeff_mul_prod_primeFactors hm hmd (fun _ ↦ 1)
  simp only [Finset.prod_const_one, mul_one, add_sub_cancel, Finset.prod_mul_distrib] at h
  rw [hf.prod_selbergPseudocharacter_primeFactors hr hm.ne_zero,
    hf.prod_selbergPseudocharacter_primeFactors ht hm.ne_zero] at h
  simpa only [m, selbergPseudocharacter_apply, ← Nat.gcd_assoc,
    Nat.gcd_eq_left (Nat.dvd_lcm_left r t), Nat.gcd_eq_left (Nat.dvd_lcm_right r t)] using h.symm

/-- The multiplicative weight used for Selberg's orthogonality identity, `n ↦ μ(n) φ(n)`. -/
def moebiusTotient : ArithmeticFunction ℤ :=
  moebius.pmul ⟨fun n ↦ n.totient, by simp⟩

/-- The Möbius–totient weight is the pointwise product of its two factors. -/
@[simp]
theorem moebiusTotient_apply (n : ℕ) : moebiusTotient n = μ n * n.totient := (rfl)

/-- The Möbius–totient weight is multiplicative. -/
theorem isMultiplicative_moebiusTotient : moebiusTotient.IsMultiplicative := by
  unfold moebiusTotient
  exact isMultiplicative_moebius.pmul ⟨by simp, fun {m n} h ↦ by simp [Nat.totient_mul h]⟩

/-- The prime value of the Möbius–totient weight is `1 - p`. -/
theorem moebiusTotient_apply_prime {p : ℕ} (hp : p.Prime) :
    moebiusTotient p = 1 - (p : ℤ) := by
  simp only [moebiusTotient_apply, moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le]
  ring

open scoped Nat in
/-- The Möbius–totient pseudocharacters are orthogonal: the reciprocal sum of the
correlation coefficients is zero off the diagonal and is `φ(r)` on the diagonal. -/
theorem sum_selbergCorrelationCoeff_moebiusTotient_div {K : Type*} [Field K] [CharZero K]
    {r t : ℕ} (hr : Squarefree r) (ht : Squarefree t) :
    (∑ d ∈ (r.lcm t).divisors,
      (moebiusTotient : ArithmeticFunction K).selbergCorrelationCoeff r t d / (d : K)) =
        if r = t then (φ r : K) else 0 := by
  have hrt := hr.nat_lcm ht
  let f : ArithmeticFunction K := moebiusTotient
  have hf : f.IsMultiplicative := isMultiplicative_moebiusTotient.intCast
  have hfp (p : ℕ) (hp : p.Prime) : f p = 1 - (p : K) := by
    simp [f, moebiusTotient_apply_prime hp]
  calc
    _ = ∏ p ∈ (r.lcm t).primeFactors,
        (1 + (f.selbergPseudocharacter r p * f.selbergPseudocharacter t p - 1) * (p : K)⁻¹) := by
      rw [← f.sum_selbergCorrelationCoeff_mul_prod_primeFactors hrt
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hrt.ne_zero⟩)]
      exact sum_congr rfl fun d hd ↦ by
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (hrt.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)),
          div_eq_mul_inv]
    _ = _ := by
      -- On the diagonal each local factor is φ(p); off it a prime in just one modulus cancels.
      rw [Nat.primeFactors_lcm hr.ne_zero ht.ne_zero]
      split_ifs with h
      · subst t
        rw [Finset.union_self, Nat.totient_eq_div_primeFactors_mul,
          Nat.prod_primeFactors_of_squarefree hr, Nat.div_self (Nat.pos_of_ne_zero hr.ne_zero),
          one_mul, Nat.cast_prod]
        refine prod_congr rfl fun p hp ↦ ?_
        have hprime := prime_of_mem_primeFactors hp
        rw [f.selbergPseudocharacter_apply_prime _ hprime, ite_eq_left (dvd_of_mem_primeFactors hp),
          hfp _ hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
        have hp₀ : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
        field_simp; ring
      · have hne : r.primeFactors ≠ t.primeFactors := fun he ↦ h <| by
          simpa only [prod_primeFactors_of_squarefree hr, prod_primeFactors_of_squarefree ht]
            using (congrArg (fun s : Finset ℕ ↦ ∏ p ∈ s, p) he)
        obtain ⟨p, hp⟩ : ∃ p ∈ r.primeFactors ∪ t.primeFactors,
            ¬ (p ∈ r.primeFactors ∧ p ∈ t.primeFactors) := by
          by_contra! hboth
          exact hne (Finset.ext fun p ↦ ⟨fun hp ↦ (hboth p (Finset.mem_union_left _ hp)).2,
            fun hp ↦ (hboth p (Finset.mem_union_right _ hp)).1⟩)
        apply Finset.prod_eq_zero hp.1
        have hprime : p.Prime := (Finset.mem_union.mp hp.1).elim
          prime_of_mem_primeFactors prime_of_mem_primeFactors
        have hp₀ : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
        simp only [f.selbergPseudocharacter_apply_prime _ hprime, hf.map_one, hfp _ hprime]
        have hdiv := (Finset.mem_union.mp hp.1).imp dvd_of_mem_primeFactors dvd_of_mem_primeFactors
        have hnot : ¬ (p ∣ r ∧ p ∣ t) := by
          simpa only [mem_primeFactors_of_ne_zero hr.ne_zero,
            mem_primeFactors_of_ne_zero ht.ne_zero, hprime, true_and] using hp.2
        rcases hdiv with hpr | hpt
        · rw [ite_eq_left hpr, ite_eq_right (fun hpt ↦ hnot ⟨hpr, hpt⟩)]
          field_simp; ring
        · rw [ite_eq_left hpt, ite_eq_right (fun hpr ↦ hnot ⟨hpr, hpt⟩)]
          field_simp; ring

/-- The total absolute mass of the Möbius–totient correlation coefficients is bounded by
one factor `p + 1` for each occurrence of a prime in the two moduli. -/
theorem sum_abs_selbergCorrelationCoeff_moebiusTotient_le {r t : ℕ}
    (hr : Squarefree r) (ht : Squarefree t) :
    (∑ d ∈ (r.lcm t).divisors, |moebiusTotient.selbergCorrelationCoeff r t d|) ≤
      (∏ p ∈ r.primeFactors, ((p : ℤ) + 1)) * (∏ p ∈ t.primeFactors, ((p : ℤ) + 1)) := by
  let v p := |moebiusTotient.selbergPseudocharacter r p *
    moebiusTotient.selbergPseudocharacter t p - 1|
  have hrt := hr.nat_lcm ht
  have hv := (isMultiplicative_zeta.natCast (R := ℤ)).prodPrimeFactors_add_of_squarefree
    (IsMultiplicative.prodPrimeFactors v) hrt
  rw [prodPrimeFactors_apply hrt.ne_zero, mul_comm, coe_mul_zeta_apply] at hv
  calc
    _ = ∑ d ∈ (r.lcm t).divisors, prodPrimeFactors v d := by
      exact sum_congr rfl fun d hd ↦ by
        rw [selbergCorrelationCoeff_apply, ite_eq_left hd, Finset.abs_prod,
          prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne']
    _ = ∏ p ∈ (r.lcm t).primeFactors, (1 + v p) := hv.symm.trans (prod_congr rfl fun p hp ↦ by
      have hprime := prime_of_mem_primeFactors hp
      simp [hprime.ne_zero, hprime.primeFactors, zeta_apply_ne hprime.ne_zero])
    _ ≤ ∏ p ∈ (r.lcm t).primeFactors,
        ((p : ℤ) + 1) * (if p ∈ (r.gcd t).primeFactors then (p : ℤ) + 1 else 1) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
      have hprime := prime_of_mem_primeFactors hp
      have hp₀ : (2 : ℤ) ≤ p := by exact_mod_cast hprime.two_le
      have hmem : p ∈ (r.gcd t).primeFactors ↔ p ∣ r ∧ p ∣ t := by
        rw [Nat.mem_primeFactors, Nat.dvd_gcd_iff]
        simp [hprime, Nat.gcd_ne_zero_left hr.ne_zero]
      simp only [v, hmem, moebiusTotient.selbergPseudocharacter_apply_prime _ hprime,
        moebiusTotient_apply_prime hprime, isMultiplicative_moebiusTotient.map_one]
      by_cases hpr : p ∣ r <;> by_cases hpt : p ∣ t <;>
        simp only [hpr, hpt, true_and, false_and, and_false, ite_true, ite_false, one_mul, mul_one,
          sub_self, abs_zero, add_zero] <;>
        first | omega | (rw [← le_sub_iff_add_le', abs_le]; constructor <;>
          nlinarith [sq_nonneg (1 - (p : ℤ))])
    _ = _ := by
      have hsub := Nat.primeFactors_mono
        ((Nat.gcd_dvd_left r t).trans (Nat.dvd_lcm_left r t)) hrt.ne_zero
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub,
        Nat.primeFactors_lcm hr.ne_zero ht.ne_zero, Nat.primeFactors_gcd hr.ne_zero ht.ne_zero,
        Finset.prod_union_inter]

end ArithmeticFunction
