/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Removing prime-power factors

For a natural number `n`, `n.minFac` lies in `n.primeFactors` exactly when `1 < n` (at `n = 1`,
`Nat.minFac` returns `1`, which is not prime). Removing the full multiplicity of `p` makes `n`
strictly smaller exactly when `p ∈ n.primeFactors`. This is prime-factor membership, not prime
divisibility: `Nat.primeFactors 0` is empty, and `ordCompl[p] 0 = 0` although every prime divides
`0`. The `p`-part and the `p`-free part are always coprime (`Nat.coprime_ordProj_ordCompl`).
Removing the `p`-part erases `p` from the prime factors, and coprimality excludes prime factors
of one number from dividing the other. These facts support induction by successively removing
prime-power blocks. For a divisor `n ∣ m`, the `p`-free parts are related by
`m / n * ordCompl[p] n = ordCompl[p] m * p ^ (v_p(m) - v_p(n))`, which is how a power map
`x ↦ x ^ (m / n)` between groups of roots of unity acts on their `p`-primary parts. For a prime `p`,
a divisor of `p * k` with the same `p`-free part as `k` either divides `k` or is `p * k`, and a
divisor of `n` that does not divide `n / p` is divisible by the full `p`-part `p ^ v_p(n)` of `n`.
For a divisor `m` of `M ≠ 0`, `p` divides `M / m` exactly when `m` is not divisible by
`p ^ v_p(M)` (`Nat.Prime.dvd_div_iff_not_ordProj_dvd`). If also `p ∣ M`, the same condition says
that `m` divides `M / p` (`Nat.Prime.dvd_div_prime_iff_not_ordProj_dvd`).
At a prime `p`, the exponent `n.factorization p` is the `p`-adic valuation `padicValNat p n`
(`Nat.factorization_eq_padicValNat`).
The product of any set of prime factors of `n` divides `n`, and for `n ≠ 0` a number is coprime to
the product of all the prime factors of `n` exactly when it is coprime to `n`. Monomial products of
an injective family of primes (or fixed positive powers of their casts in characteristic zero) are
injective on finitely supported exponent tuples. Multiplying `m ≠ 0` by a prime power `p ^ k` adds
`k` to the exponent of `p` and leaves the other exponents unchanged
(`Nat.Prime.factorization_pow_mul_apply`); in particular `p ^ k * m` has `p`-exponent `k` when `p`
does not divide `m` (`Nat.Prime.factorization_pow_mul_of_not_dvd`), and `a * p` has `p`-exponent
one more than `a` (`Nat.Prime.factorization_mul_self_apply`). A product `∏ p ∈ s, p ^ e p` over a
finite set of primes has exponent `e q` at `q ∈ s` and `0` elsewhere
(`Nat.factorization_prod_pow_apply`).
Summing `m.factorization p` over a finite set of positive naturals below `p ^ k` (in particular, an
interval `[a, b)` with `0 < a` and `b ≤ p ^ k`) counts the multiples of `p ^ i` for `1 ≤ i < k`
(`Nat.sum_factorization_eq_sum_card_filter_pow_dvd`,
`Nat.sum_Ico_factorization_eq_sum_card_filter_pow_dvd`), and summing `c.factorization p` over
`c ∈ [1, n]` gives `(n !).factorization p` (`Nat.sum_Icc_factorization_eq_factorization_factorial`).

Every `p`-part `p ^ v_p(n)` of `n` is nonzero (`Nat.neZero_ordProj`), so it is a nonzero modulus.

For `n ≠ 0`, the primes dividing `n` form the set of prime factors of `n`
(`Nat.setOf_prime_and_dvd`). Conversely, a nonzero `n` is coprime to `q` once no prime factor of
`n` divides `q`. Thus, for a set `S`, the nonzero `n` all of whose prime factors lie in `S` (the
`S`-factored numbers) are all nonzero `n` when `S` contains every prime, only `1` when `S = ∅`,
and the `n` coprime to `q` when `S = {p | ¬ p ∣ q}`.

In a commutative monoid, a product `n.factorization.prod f` over the factorization splits over
coprime factors, because their factorizations have disjoint supports
(`TauCeti.Nat.factorization_prod_mul_of_coprime`).

## Provenance

`Nat.coprime_prod_primeFactors_right_iff` restates `coprime_prod_primeFactors_iff_coprime` of
AINTLIB's `LeanModularForms` project (Chris Birkbeck, <https://github.com/CBirkbeck/AINTLIB>,
Apache-2.0, commit `2baa76f742bdb4fb8ee323fabba41203bd390e08`, file `StrongMultiplicityOne.lean`).
-/

public section

namespace Nat

/-- The `p`-part `p ^ v_p(n)` of `n` is nonzero, for every `n` and `p`, so it is a nonzero
modulus for `ZMod`. -/
instance neZero_ordProj (n p : ℕ) : NeZero (ordProj[p] n) :=
  ⟨(ordProj_pos n p).ne'⟩

/-- The product of a set of prime factors of `n` divides `n`. -/
theorem prod_dvd_of_subset_primeFactors {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.primeFactors) :
    ∏ p ∈ s, p ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ id h).trans (prod_primeFactors_dvd n)

/-- **Coprimality only sees the prime factors.** For nonzero `L`, a number is coprime to the
product of the prime factors of `L` exactly when it is coprime to `L`. -/
@[simp]
theorem coprime_prod_primeFactors_right_iff {n L : ℕ} (hL : L ≠ 0) :
    Coprime n (∏ p ∈ L.primeFactors, p) ↔ Coprime n L :=
  ⟨fun h ↦ (h.pow_right L).coprime_dvd_right (dvd_prod_primeFactors_pow_self hL),
    fun h ↦ h.coprime_dvd_right (prod_primeFactors_dvd L)⟩

/-- **Coprimality only sees the prime factors.** For nonzero `L`, the product of the prime factors
of `L` is coprime to a number exactly when `L` is. -/
@[simp]
theorem coprime_prod_primeFactors_left_iff {n L : ℕ} (hL : L ≠ 0) :
    Coprime (∏ p ∈ L.primeFactors, p) n ↔ Coprime L n := by
  rw [coprime_comm, coprime_prod_primeFactors_right_iff hL, coprime_comm]

/-- Removing the `p`-part of a natural number removes `p` from its prime factors. -/
@[simp]
theorem primeFactors_ordCompl (n p : ℕ) :
    (ordCompl[p] n).primeFactors = n.primeFactors.erase p := by
  rw [← support_factorization, factorization_ordCompl, Finsupp.support_erase,
    support_factorization]

/-- The `p`-part and the `p`-free part of a natural number are coprime, for every `p` and `n`:
if `p` is not prime or `n = 0`, the `p`-part is `1`. -/
theorem coprime_ordProj_ordCompl (n p : ℕ) : (ordProj[p] n).Coprime (ordCompl[p] n) := by
  by_cases hp : p.Prime
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact (coprime_ordCompl hp hn).pow_left _
  · rw [ordProj_of_not_prime n p hp]
    exact coprime_one_left _

/-- For a divisor `n ∣ m`, the cofactor `m / n` times the `p`-free part of `n` is the `p`-free
part of `m` times the power of `p` by which the `p`-parts of `m` and `n` differ. -/
theorem div_mul_ordCompl_of_dvd {m n : ℕ} (p : ℕ) (h : n ∣ m) :
    m / n * ordCompl[p] n = ordCompl[p] m * p ^ (m.factorization p - n.factorization p) :=
  calc m / n * ordCompl[p] n
      = ordProj[p] (m / n) * ordCompl[p] (m / n) * ordCompl[p] n :=
        congrArg (· * ordCompl[p] n) (ordProj_mul_ordCompl_eq_self (m / n) p).symm
    _ = ordCompl[p] (m / n * n) * ordProj[p] (m / n) := by rw [ordCompl_mul]; ac_rfl
    _ = ordCompl[p] m * p ^ (m.factorization p - n.factorization p) := by
        rw [Nat.div_mul_cancel h, factorization_div h, Finsupp.tsub_apply]

/-- For a prime `p`, a divisor `d` of `p * k` with the same `p`-free part as `k` that does not
divide `k` is `p * k`. -/
theorem Prime.eq_mul_of_dvd_mul_of_not_dvd_of_ordCompl_eq {p d k : ℕ} (hp : p.Prime)
    (hd : d ∣ p * k) (hdk : ¬d ∣ k) (h : ordCompl[p] d = ordCompl[p] k) : d = p * k := by
  have hk : k ≠ 0 := fun hk ↦ hdk (hk ▸ dvd_zero d)
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hp.ne_zero hk) hd
  have hle : d.factorization p ≤ k.factorization p + 1 := by
    simpa [factorization_mul hp.ne_zero hk, hp.factorization_self, add_comm] using
      (factorization_le_iff_dvd hd0 (mul_ne_zero hp.ne_zero hk)).2 hd p
  -- If the `p`-part of `d` were at most that of `k`, then `d` would divide `k`.
  have hlt : k.factorization p < d.factorization p := by
    by_contra hge
    refine hdk ?_
    rw [← ordProj_mul_ordCompl_eq_self d p, ← ordProj_mul_ordCompl_eq_self k p, h]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow p (not_lt.1 hge)) _
  -- So the `p`-part of `d` is `p` times that of `k`, while the `p`-free parts agree.
  have hdp : d.factorization p = k.factorization p + 1 := by omega
  rw [← ordProj_mul_ordCompl_eq_self d p, h, hdp, pow_succ', mul_assoc,
    ordProj_mul_ordCompl_eq_self]

/-- For a prime `p`, a divisor `d` of `n` that does not divide `n / p` is divisible by
`p ^ v_p(n)`. -/
theorem Prime.pow_multiplicity_dvd_of_dvd_of_not_dvd_div {p n d : ℕ} (hp : p.Prime) (hd : d ∣ n)
    (hdp : ¬d ∣ n / p) : p ^ multiplicity p n ∣ d := by
  obtain ⟨c, rfl⟩ := hd
  have hc : ¬p ∣ c := by
    rintro ⟨c', rfl⟩
    exact hdp ⟨c', by rw [mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]⟩
  exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hc)).dvd_of_dvd_mul_right
    (pow_multiplicity_dvd p (d * c))

/-- For a prime `p` and a divisor `m` of `M ≠ 0`, `p` divides the cofactor `M / m` exactly when
`m` does not contain the full power of `p` in `M`. -/
theorem Prime.dvd_div_iff_not_ordProj_dvd {p M m : ℕ} (hp : p.Prime) (hM : M ≠ 0) (hm : m ∣ M) :
    p ∣ M / m ↔ ¬p ^ M.factorization p ∣ m := by
  obtain ⟨c, hc⟩ := hm
  have hm0 : m ≠ 0 := by rintro rfl; exact hM (by simpa using hc)
  rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
  refine ⟨fun hpc h => Nat.pow_succ_factorization_not_dvd hM hp ?_, fun h => ?_⟩
  · have := Nat.mul_dvd_mul h hpc
    rwa [← pow_succ, ← hc] at this
  · by_contra hpc
    refine h (Nat.Coprime.dvd_of_dvd_mul_right ((hp.coprime_iff_not_dvd.2 hpc).pow_left _) ?_)
    rw [← hc]
    exact Nat.ordProj_dvd M p

/-- For a prime `p` dividing `M ≠ 0` and a divisor `m` of `M`, `m` divides `M / p` exactly when
`m` does not contain the full power of `p` in `M`. -/
theorem Prime.dvd_div_prime_iff_not_ordProj_dvd {p M m : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (hpM : p ∣ M) (hm : m ∣ M) : m ∣ M / p ↔ ¬p ^ M.factorization p ∣ m := by
  refine ⟨fun hd h => Nat.pow_succ_factorization_not_dvd hM hp ?_, fun h => ?_⟩
  · rw [pow_succ', ← Nat.dvd_div_iff_mul_dvd hpM]
    exact h.trans hd
  · by_contra hd
    refine h ?_
    rw [← Nat.multiplicity_eq_factorization hp]
    exact hp.pow_multiplicity_dvd_of_dvd_of_not_dvd_div hm hd

/-- No prime factor of `n` divides `p` when `n` and `p` are coprime. -/
theorem Coprime.not_dvd_of_mem_primeFactors {n p q : ℕ} (hcop : n.Coprime p)
    (hq : q ∈ n.primeFactors) : ¬ q ∣ p :=
  (prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (dvd_of_mem_primeFactors hq))

/-- A natural number `n > 1` coprime to `p` has a prime factor not dividing `p`. -/
theorem Coprime.exists_mem_primeFactors_not_dvd {n p : ℕ} (hcop : n.Coprime p) (hn : 1 < n) :
    ∃ q ∈ n.primeFactors, ¬ q ∣ p :=
  let ⟨q, hq⟩ := nonempty_primeFactors.2 hn
  ⟨q, hq, hcop.not_dvd_of_mem_primeFactors hq⟩

/-- A nonzero `n` is coprime to `q` exactly when no prime factor of `n` divides `q`: the nonzero
`n` coprime to `q` are those all of whose prime factors lie in `{p | ¬ p ∣ q}`. -/
theorem coprime_iff_forall_mem_primeFactors_not_dvd {n q : ℕ} (hn : n ≠ 0) :
    n.Coprime q ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ q :=
  ⟨fun h _ hp ↦ h.not_dvd_of_mem_primeFactors hp,
    fun h ↦ coprime_of_dvd fun p hp hpn ↦ h p (mem_primeFactors.2 ⟨hp, hpn, hn⟩)⟩

/-- For `n ≠ 0`, the primes dividing `n` are exactly the prime factors of `n`. -/
theorem setOf_prime_and_dvd {n : ℕ} (hn : n ≠ 0) :
    {p : ℕ | p.Prime ∧ p ∣ n} = n.primeFactors := by
  ext p
  simp [hn]

/-- If `S` contains every prime, every prime factor of every `n` lies in `S`. -/
theorem forall_mem_primeFactors_mem_of_setOf_prime_subset {S : Set ℕ}
    (hS : {p : ℕ | p.Prime} ⊆ S) (n : ℕ) : ∀ p ∈ n.primeFactors, p ∈ S :=
  fun _ hp ↦ hS (prime_of_mem_primeFactors hp)

/-- A nonzero `n` has all of its prime factors in `∅` exactly when `n = 1`. -/
theorem forall_mem_primeFactors_mem_empty_iff {n : ℕ} (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, p ∈ (∅ : Set ℕ)) ↔ n = 1 := by
  simp only [Set.mem_empty_iff_false, imp_false, ← Finset.eq_empty_iff_forall_notMem,
    primeFactors_eq_empty]
  omega

/-- At a prime `p`, the exponent of `p` in the factorization of `n` is the `p`-adic valuation of
`n`. -/
theorem factorization_eq_padicValNat (n : ℕ) {p : ℕ} (hp : p.Prime) :
    n.factorization p = padicValNat p n :=
  (factorization_def n hp).trans padicValNat_def.symm

/-- For a prime `p` and `m ≠ 0`, the exponent of `q` in `p ^ k * m` is that of `q` in `m`, plus
`k` when `q = p`. -/
theorem Prime.factorization_pow_mul_apply {p : ℕ} (hp : p.Prime) (k : ℕ) {m : ℕ} (hm : m ≠ 0)
    (q : ℕ) : (p ^ k * m).factorization q = (if p = q then k else 0) + m.factorization q := by
  rw [factorization_mul (pow_ne_zero k hp.ne_zero) hm, add_apply, hp.factorization_pow,
    Finsupp.single_apply, if_congr eq_comm rfl rfl]

/-- For a prime `p` and `m` not divisible by `p`, the exponent of `p` in `p ^ k * m` is `k`. -/
theorem Prime.factorization_pow_mul_of_not_dvd {p m : ℕ} (hp : p.Prime) (k : ℕ) (hm : ¬ p ∣ m) :
    (p ^ k * m).factorization p = k := by
  rw [hp.factorization_pow_mul_apply k (by rintro rfl; exact hm (dvd_zero p)),
    factorization_eq_zero_of_not_dvd hm]
  simp

/-- For a prime `p` and `a ≠ 0`, the exponent of `p` in `a * p` is that of `p` in `a`, plus `1`. -/
theorem Prime.factorization_mul_self_apply {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    (a * p).factorization p = a.factorization p + 1 := by
  rw [factorization_mul ha hp.ne_zero, add_apply, hp.factorization_self]

/-- A product `∏ p ∈ s, p ^ e p` over a finite set `s` of primes has exponent `e q` at each
`q ∈ s` and `0` elsewhere. -/
theorem factorization_prod_pow_apply {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ)
    (q : ℕ) : (∏ p ∈ s, p ^ e p).factorization q = if q ∈ s then e q else 0 := by
  rw [factorization_prod fun p hp ↦ pow_ne_zero _ (hs p hp).ne_zero, sum_apply,
    Finset.sum_congr rfl fun p hp ↦ by rw [(hs p hp).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq]

/-- For a finite set `s` of positive naturals below `p ^ k` with `p` prime, the sum of
`m.factorization p` over `s` equals the sum over `1 ≤ i < k` of the number of multiples of `p ^ i`
in `s`. -/
theorem sum_factorization_eq_sum_card_filter_pow_dvd {s : Finset ℕ} {p k : ℕ} (hp : p.Prime)
    (hs : ∀ m ∈ s, 0 < m ∧ m < p ^ k) :
    ∑ m ∈ s, m.factorization p = ∑ i ∈ Finset.Ico 1 k, (s.filter (p ^ i ∣ ·)).card := by
  trans ∑ m ∈ s, ∑ i ∈ Finset.Ico 1 k, if p ^ i ∣ m then 1 else 0
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [factorization_eq_card_pow_dvd_of_lt hp (hs m hm).1 (hs m hm).2, Finset.card_filter]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm

/-- For a positive interval `[a, b)` with `b ≤ p ^ k` and `p` prime, the sum of `m.factorization p`
over `m ∈ [a, b)` equals the sum over `1 ≤ i < k` of the number of multiples of `p ^ i` in
`[a, b)`. -/
theorem sum_Ico_factorization_eq_sum_card_filter_pow_dvd {a b p k : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hb : b ≤ p ^ k) :
    ∑ m ∈ Finset.Ico a b, m.factorization p =
      ∑ i ∈ Finset.Ico 1 k, ((Finset.Ico a b).filter (p ^ i ∣ ·)).card :=
  sum_factorization_eq_sum_card_filter_pow_dvd hp fun _ hm ↦
    ⟨ha.trans_le (Finset.mem_Ico.1 hm).1, (Finset.mem_Ico.1 hm).2.trans_le hb⟩

/-- The sum of `c.factorization p` over `c ∈ [1, n]` equals `(n !).factorization p`. -/
theorem sum_Icc_factorization_eq_factorization_factorial (n p : ℕ) :
    ∑ c ∈ Finset.Icc 1 n, c.factorization p = (n !).factorization p := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, ← Finset.prod_Ico_id_eq_factorial,
    factorization_prod_apply fun c hc ↦ Nat.one_le_iff_ne_zero.1 (Finset.mem_Ico.1 hc).1]

end Nat

namespace TauCeti

/-- `n.minFac` lies in `n.primeFactors` exactly when `1 < n`. At `n = 1`, `Nat.minFac` returns `1`,
which is not prime, and `Nat.primeFactors 0` is empty. -/
theorem minFac_mem_primeFactors_iff {n : ℕ} : n.minFac ∈ n.primeFactors ↔ 1 < n := by
  rw [Nat.mem_primeFactors, Nat.minFac_prime_iff]
  simp only [Nat.minFac_dvd, true_and]
  omega

/-- Removing the `p`-part of `n` makes `n` strictly smaller exactly when `p ∈ n.primeFactors`.
This is stronger than `p` being a prime divisor of `n`: every prime divides `0`, but
`ordCompl[p] 0 = 0` and `Nat.primeFactors 0` is empty. -/
@[simp]
theorem ordCompl_lt_self_iff {n p : ℕ} : ordCompl[p] n < n ↔ p ∈ n.primeFactors := by
  by_cases hp : p.Prime
  · rw [(Nat.ordCompl_le n p).lt_iff_ne, Ne, Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hp,
      Nat.mem_primeFactors]
    tauto
  · rw [Nat.ordCompl_of_not_prime n p hp]
    simp [hp]

/-- Monomial products of an injective family of prime natural numbers are injective on finitely
supported exponent tuples. -/
theorem finsuppProd_prime_pow_injective {ι : Type*} {p : ι → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    Function.Injective fun d : ι →₀ ℕ ↦ d.prod fun i k ↦ p i ^ k := by
  classical
  intro d₁ d₂ h
  have hmap (d : ι →₀ ℕ) : (d.prod fun i k ↦ p i ^ k).factorization = d.mapDomain p := by
    rw [← Finsupp.prod_mapDomain_index_inj hinj]
    exact Nat.factorization_prod_pow_eq_self fun q hq ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
      exact hp i
  exact Finsupp.mapDomain_injective hinj
    ((hmap d₁).symm.trans ((congrArg Nat.factorization h).trans (hmap d₂)))

/-- In a characteristic-zero commutative semiring `R`, monomial products of fixed positive powers
`(p i : R) ^ m` (`m ≠ 0`) of an injective family of primes are injective on finitely supported
exponent tuples. -/
theorem finsuppProd_natCast_prime_pow_injective {R ι : Type*} [CommSemiring R] [CharZero R]
    {p : ι → ℕ} (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) {m : ℕ}
    (hm : m ≠ 0) :
    Function.Injective fun d : ι →₀ ℕ ↦ d.prod fun i k ↦ ((p i : R) ^ m) ^ k := by
  have hcast (d : ι →₀ ℕ) :
      (d.prod fun i k ↦ ((p i : R) ^ m) ^ k) =
        (((d.mapRange (m * ·) (mul_zero m)).prod fun i k ↦ p i ^ k : ℕ) : R) := by
    rw [Finsupp.prod_mapRange_index (fun _ ↦ rfl), Nat.cast_finsuppProd]
    exact Finsupp.prod_congr fun i _ ↦ by simp [pow_mul]
  intro d₁ d₂ h
  exact Finsupp.mapRange_injective (m * ·) (mul_zero m) (mul_right_injective₀ hm)
    (finsuppProd_prime_pow_injective hp hinj
      (Nat.cast_injective ((hcast d₁).symm.trans (h.trans (hcast d₂)))))

/-- **A factorization product splits over coprime arguments**: for coprime `m` and `n`, the
product of the blocks `f p (v_p(m n))` is the product over `m` times the product over `n`. -/
theorem Nat.factorization_prod_mul_of_coprime {M : Type*} [CommMonoid M] (f : ℕ → ℕ → M)
    {m n : ℕ} (hmn : m.Coprime n) :
    (m * n).factorization.prod f = m.factorization.prod f * n.factorization.prod f := by
  rw [Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

end TauCeti
