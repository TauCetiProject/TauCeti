/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import TauCeti.NumberTheory.Chebotarev.PrimesWithoutRoots
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# Prime divisors of the values of a polynomial

A prime `p` is a **prime divisor** of a polynomial `f ∈ ℚ[X]` if `p` divides some value `f(n)`,
`n ∈ ℤ`, that is a nonzero integer (`Polynomial.primeDivisors`). For an integer polynomial these are
exactly the primes modulo which it has a root (`Polynomial.mem_primeDivisors_map_iff`). An integer
polynomial of degree at least two that is irreducible over `ℚ` misses infinitely many primes
(`Polynomial.infinite_setOf_notMem_primeDivisors`): this is the case `K = ℚ` of
`TauCeti.infinite_setOf_forall_eval_notMem`, which rests on Jordan's lemma and the Chebotarev
density theorem.

## Main definitions

* `Polynomial.primeDivisors f`: the prime divisors of `f ∈ ℚ[X]`.

## Main results

* `Polynomial.mem_primeDivisors_map_iff_exists_eval`: for `f ∈ ℤ[X]`, `p` is a prime divisor
  exactly when `p ∣ f(n) ≠ 0` for some `n ∈ ℤ`.
* `Polynomial.mem_primeDivisors_map_iff`: for `0 ≠ f ∈ ℤ[X]`, `p` is a prime divisor exactly when
  `f` has a root modulo `p`.
* `Polynomial.primeDivisors_intCast`, `Polynomial.primeDivisors_C`: the prime divisors of a
  constant integer `c` are the prime factors of `c`; a constant `0`, and a constant that is not an
  integer, have none.
* `Polynomial.primeDivisors_neg`, `Polynomial.primeDivisors_pow`: negation and nonzero powers do
  not change the prime divisors.
* `Polynomial.primeDivisors_map_subset_of_dvd`, `Polynomial.primeDivisors_map_mul`: for nonzero
  integer polynomials, the prime divisors are monotone under divisibility, and those of a product
  are those of the factors.
* `Polynomial.infinite_setOf_notMem_primeDivisors`: an integer polynomial of degree at least two,
  irreducible over `ℚ`, has infinitely many primes that are not prime divisors.

The characterisation by values is adapted from `POLY/IntegerPolynomial/PrimeDivisors.lean` of
B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>).

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer, 1976, Part VIII,
  introduction to Problem 98, p. 130, Problem 100, p. 131, and the solutions, pp. 322–323.
-/

public section

open IsDedekindDomain TauCeti
open scoped NumberField

namespace Polynomial

/-- The **prime divisors** of `f ∈ ℚ[X]`: the primes `p` dividing some value `f(n)`, `n ∈ ℤ`,
that is a nonzero integer. -/
def primeDivisors (f : ℚ[X]) : Set ℕ :=
  {p | p.Prime ∧ ∃ n z : ℤ, f.eval (n : ℚ) = z ∧ z ≠ 0 ∧ (p : ℤ) ∣ z}

/-- Membership in the set of prime divisors. -/
@[simp]
theorem mem_primeDivisors {f : ℚ[X]} {p : ℕ} :
    p ∈ primeDivisors f ↔ p.Prime ∧ ∃ n z : ℤ, f.eval (n : ℚ) = z ∧ z ≠ 0 ∧ (p : ℤ) ∣ z :=
  Iff.rfl

/-- A prime divisor is prime. -/
theorem prime_of_mem_primeDivisors {f : ℚ[X]} {p : ℕ} (hp : p ∈ primeDivisors f) : p.Prime :=
  hp.1

/-- Negating a polynomial does not change its prime divisors. -/
@[simp]
theorem primeDivisors_neg (f : ℚ[X]) : primeDivisors (-f) = primeDivisors f := by
  ext p
  simp only [mem_primeDivisors, eval_neg]
  refine and_congr_right fun _ ↦ ⟨fun ⟨n, z, hz, hz0, hp⟩ ↦ ⟨n, -z, ?_, neg_ne_zero.2 hz0,
    dvd_neg.2 hp⟩, fun ⟨n, z, hz, hz0, hp⟩ ↦ ⟨n, -z, ?_, neg_ne_zero.2 hz0, dvd_neg.2 hp⟩⟩
  · rw [Int.cast_neg, ← hz, neg_neg]
  · rw [Int.cast_neg, hz]

/-- A nonzero power of a polynomial has the same prime divisors: a rational number whose power is
an integer is an integer, since `ℤ` is integrally closed. -/
theorem primeDivisors_pow (f : ℚ[X]) {k : ℕ} (hk : k ≠ 0) :
    primeDivisors (f ^ k) = primeDivisors f := by
  ext p
  simp only [mem_primeDivisors, eval_pow]
  refine and_congr_right fun hp ↦ ⟨fun ⟨n, z, hz, hz0, hpz⟩ ↦ ?_,
    fun ⟨n, z, hz, hz0, hpz⟩ ↦ ⟨n, z ^ k, by rw [hz, Int.cast_pow], pow_ne_zero _ hz0,
      dvd_pow hpz hk⟩⟩
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℤ) (K := ℚ)
    (Nat.pos_of_ne_zero hk) (by rw [hz]; simpa using isIntegral_algebraMap (A := ℚ) (x := z))
  rw [algebraMap_int_eq, eq_intCast] at hm
  have hmz : m ^ k = z := by rw [← hm] at hz; exact_mod_cast hz
  refine ⟨n, m, hm.symm, fun h0 ↦ hz0 (by rw [← hmz, h0, zero_pow hk]), ?_⟩
  exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (hmz ▸ hpz)

/-- For `f ∈ ℤ[X]`, a prime `p` is a prime divisor of `f` exactly when `p ∣ f(n)` for some
`n ∈ ℤ` with `f(n) ≠ 0`. -/
theorem mem_primeDivisors_map_iff_exists_eval {f : ℤ[X]} {p : ℕ} :
    p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) ↔
      p.Prime ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ (p : ℤ) ∣ f.eval n := by
  rw [mem_primeDivisors]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, z, hz, hz0, hp⟩
    have : f.eval n = z := by
      exact_mod_cast (by simpa [eval_map] using hz : ((f.eval n : ℤ) : ℚ) = z)
    exact ⟨n, this ▸ ⟨hz0, hp⟩⟩
  · rintro ⟨n, hn, hp⟩
    exact ⟨n, f.eval n, by simp [eval_map], hn, hp⟩

/-- **Roots modulo `p`**: for a nonzero `f ∈ ℤ[X]`, a prime `p` is a prime divisor of `f` exactly
when `f` has a root modulo `p`. A root `a` modulo `p` gives values `f(n)`, `n ≡ a (mod p)`, that
are divisible by `p`, and nonzero for all but finitely many `n`. -/
theorem mem_primeDivisors_map_iff {f : ℤ[X]} (hf : f ≠ 0) {p : ℕ} :
    p ∈ primeDivisors (f.map (Int.castRingHom ℚ)) ↔
      p.Prime ∧ ∃ a : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot a := by
  have hev (n : ℤ) :
      (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((f.eval n : ℤ) : ZMod p) := by
    rw [← Int.coe_castRingHom]
    exact eval_map_apply _ _
  rw [mem_primeDivisors_map_iff_exists_eval]
  refine and_congr_right fun hp ↦ ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  · rwa [IsRoot.def, hev, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · -- The integers `n ≡ a (mod p)` form an infinite set, and `f` has finitely many roots.
    have hinf : (Set.range fun k : ℤ ↦ (a.val : ℤ) + p * k).Infinite :=
      Set.infinite_range_of_injective fun k l hkl ↦ by
        simpa [hp.ne_zero] using hkl
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hf)).nonempty
    have hcast : (((a.val : ℤ) + p * k : ℤ) : ZMod p) = a := by
      have : NeZero p := ⟨hp.ne_zero⟩
      simp
    refine ⟨(a.val : ℤ) + p * k, by simpa using hk, ?_⟩
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hev, hcast]

/-- For nonzero `f`, `g ∈ ℤ[X]`, a prime divisor of `f` is a prime divisor of every multiple
`g` of `f`. -/
theorem primeDivisors_map_subset_of_dvd {f g : ℤ[X]} (hg : g ≠ 0) (hfg : f ∣ g) :
    primeDivisors (f.map (Int.castRingHom ℚ)) ⊆ primeDivisors (g.map (Int.castRingHom ℚ)) := by
  intro p hp
  have hf : f ≠ 0 := by
    rintro rfl
    exact hg (zero_dvd_iff.1 hfg)
  obtain ⟨hp, a, ha⟩ := (mem_primeDivisors_map_iff hf).1 hp
  refine (mem_primeDivisors_map_iff hg).2 ⟨hp, a, ?_⟩
  obtain ⟨h, rfl⟩ := hfg
  simp [IsRoot.def, Polynomial.map_mul, ha.eq_zero]

/-- The prime divisors of a product of nonzero integer polynomials are those of the factors. -/
theorem primeDivisors_map_mul {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    primeDivisors (f.map (Int.castRingHom ℚ) * g.map (Int.castRingHom ℚ)) =
      primeDivisors (f.map (Int.castRingHom ℚ)) ∪ primeDivisors (g.map (Int.castRingHom ℚ)) := by
  rw [← Polynomial.map_mul]
  refine subset_antisymm (fun p hp ↦ ?_) (Set.union_subset
    (primeDivisors_map_subset_of_dvd (mul_ne_zero hf hg) (dvd_mul_right f g))
    (primeDivisors_map_subset_of_dvd (mul_ne_zero hf hg) (dvd_mul_left g f)))
  obtain ⟨hp, a, ha⟩ := (mem_primeDivisors_map_iff (mul_ne_zero hf hg)).1 hp
  have : Fact p.Prime := ⟨hp⟩
  rw [IsRoot.def, Polynomial.map_mul, eval_mul, mul_eq_zero] at ha
  rcases ha with ha | ha
  · exact Or.inl ((mem_primeDivisors_map_iff hf).2 ⟨hp, a, ha⟩)
  · exact Or.inr ((mem_primeDivisors_map_iff hg).2 ⟨hp, a, ha⟩)

/-- The prime divisors of a constant integer `c` are the prime factors of `c`; in particular a
constant `0` has no prime divisor. -/
@[simp]
theorem primeDivisors_intCast (c : ℤ) : primeDivisors (c : ℚ[X]) = c.natAbs.primeFactors := by
  ext p
  simp only [mem_primeDivisors, eval_intCast, Int.cast_inj, exists_eq_left', exists_const,
    Finset.mem_coe, Nat.mem_primeFactors, Int.natCast_dvd, ne_eq, Int.natAbs_eq_zero]
  tauto

/-- The prime divisors of a natural number are its prime factors. -/
@[simp]
theorem primeDivisors_natCast (n : ℕ) : primeDivisors (n : ℚ[X]) = n.primeFactors := by
  simpa only [Int.cast_natCast, Int.natAbs_natCast] using primeDivisors_intCast n

/-- The zero polynomial has no nonzero values. -/
@[simp]
theorem primeDivisors_zero : primeDivisors 0 = ∅ := by
  simpa using primeDivisors_natCast 0

/-- The constant one has no prime divisors. -/
@[simp]
theorem primeDivisors_one : primeDivisors 1 = ∅ := by
  simpa using primeDivisors_natCast 1

/-- Simplify the prime divisors of a numeral to its prime factors. -/
@[simp]
theorem primeDivisors_ofNat (n : ℕ) [n.AtLeastTwo] :
    primeDivisors ofNat(n) = (ofNat(n) : ℕ).primeFactors :=
  primeDivisors_natCast n

/-- The prime divisors of a rational constant `q` are the prime factors of `q` if `q` is an
integer, and there are none otherwise. -/
theorem primeDivisors_C (q : ℚ) :
    primeDivisors (C q) = if q.den = 1 then q.num.natAbs.primeFactors else ∅ := by
  split_ifs with hq
  · have hC : C q = ((q.num : ℤ) : ℚ[X]) := by
      rw [← map_intCast (C : ℚ →+* ℚ[X]), Rat.intCast_num_of_den_eq_one hq]
    rw [hC]
    exact primeDivisors_intCast q.num
  · ext p
    simp only [mem_primeDivisors, eval_C, Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, z, rfl, -⟩
    simp at hq

/-- **Primes that are not prime divisors** (Pólya–Szegő, Part VIII, Problem 100, for degree two,
and the remark in its solution for every degree): an integer polynomial of degree at least two
that is irreducible over `ℚ` has infinitely many primes that are not prime divisors. -/
theorem infinite_setOf_notMem_primeDivisors {f : ℤ[X]}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : 2 ≤ f.natDegree) :
    {p : ℕ | p.Prime ∧ p ∉ primeDivisors (f.map (Int.castRingHom ℚ))}.Infinite := by
  set g := f.map (Int.castRingHom (𝓞 ℚ))
  have hg : g.map (algebraMap (𝓞 ℚ) ℚ) = f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_map]
    exact congrArg f.map (RingHom.ext_int _ _)
  have hS := infinite_setOf_forall_eval_notMem (f := g) (hg ▸ hirr) (by
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    omega)
  -- A height-one prime `𝔭` of `𝓞 ℚ` is generated by its rational prime, which is injective in `𝔭`.
  refine Set.infinite_of_injOn_mapsTo (Rat.HeightOneSpectrum.natGenerator_injective
    (R := 𝓞 ℚ)).injOn (fun 𝔭 h𝔭 ↦ ⟨Rat.HeightOneSpectrum.prime_natGenerator 𝔭, fun hdiv ↦ ?_⟩) hS
  obtain ⟨n, -, k, hk⟩ := (mem_primeDivisors_map_iff_exists_eval.1 hdiv).2
  refine h𝔭 n ?_
  rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, Ideal.mem_span_singleton,
    eval_intCast_map, Int.coe_castRingHom, Int.cast_id, hk, Int.cast_mul, Int.cast_natCast]
  exact dvd_mul_right _ _

end Polynomial
