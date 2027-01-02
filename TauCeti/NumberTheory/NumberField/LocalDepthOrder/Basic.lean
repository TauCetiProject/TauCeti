/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Algebra.Order.Floor.Ring
public import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic
import TauCeti.RingTheory.RamificationInertia.Basic

/-!
# The truncated local-depth order of a level in a number field

Let `F` be a number field with `m = |μ(F)|` roots of unity and let `I` be a nonzero ideal of
`𝓞 F`. For a prime `p`, the **truncated local-depth exponent** of `I` at `p` is

`j(I, p) = min_{P ∣ p} min(ord_p m, max(0, ⌊ord_P(I) / e(P | p) - 1 / (p - 1)⌋))`,

the minimum running over all primes `P` of `𝓞 F` above `p`, including those not dividing `I`,
where `e(P | p) = ord_P(p)` is the ramification index. The **local-depth order** of `I` is

`r(I) = ∏_{p ∣ m} p ^ j(I, p)`,

a divisor of `m`. Bass, Milnor and Serre prove that for a totally imaginary `F` the universal
Mennicke group of level `I` is the cyclic group `μ_{r(I)}` of `r(I)`-th roots of unity, the
`r(I)`-th power residue symbol being the universal Mennicke symbol; it is trivial at the unit
ideal and equals `μ(F)` at sufficiently deep levels. This file sets up the numerical invariant
and its arithmetic.

The quantity `ord_P(I) / e(P | p) - 1 / (p - 1)` is the depth of the level `I` at `P`, measured
in the normalization of the `p`-adic valuation and shifted by the depth `1 / (p - 1)` of the
`p`-th roots of unity; the `p`-primary part of `μ(F)` which survives at level `I` is cut out by
the shallowest prime above `p`.

## Main definitions

* `TauCeti.NumberField.localDepthExponent F I p`: the exponent `j(I, p)`.
* `TauCeti.NumberField.localDepthOrder F I`: the order `r(I) = ∏_{p ∣ m} p ^ j(I, p)`.

## Main results

* `TauCeti.NumberField.le_localDepthExponent_iff`: `k ≤ j(I, p)` exactly when `k ≤ ord_p m` and
  `k` is at most the truncated depth at every prime above `p`.
* `TauCeti.NumberField.le_localDepthExponent_iff_ramificationIdx_mul_le`: the same for `k ≠ 0`
  as an inequality of natural numbers, `e(P | p) (k (p - 1) + 1) ≤ (p - 1) ord_P(I)`.
* `TauCeti.NumberField.ramificationIdx_mul_localDepthExponent_le_count`:
  `e(P | p) j(I, p) ≤ ord_P(I)` at every prime `P` above `p`.
* `TauCeti.NumberField.localDepthExponent_eq_zero_of_not_le`: `j(I, p) = 0` as soon as some
  prime above `p` does not divide `I`.
* `TauCeti.NumberField.factorization_localDepthOrder`: `j(I, p)` is the `p`-adic valuation of
  `r(I)`.
* `TauCeti.NumberField.pow_localDepthExponent_dvd_localDepthOrder`: `p ^ j(I, p) ∣ r(I)`.
* `TauCeti.NumberField.localDepthOrder_dvd_torsionOrder`: `r(I) ∣ m`.
* `TauCeti.NumberField.localDepthOrder_top`: `r(𝓞 F) = 1`.
* `TauCeti.NumberField.le_span_localDepthOrder`: `I ≤ (r(I))`.
* `TauCeti.NumberField.localDepthOrder_dvd_of_le`: `r(I) ∣ r(J)` for nonzero `J ≤ I`.
* `TauCeti.NumberField.localDepthOrder_eq_torsionOrder`: the full-depth criterion, `r(I) = m`
  when `ord_P(I) ≥ e(P | p) (ord_p m + 1 / (p - 1))` for every `p ∣ m` and every `P` above `p`.
* `TauCeti.NumberField.localDepthOrder_span_torsionOrder_sq`: `r((m ^ 2)) = m`.

## Implementation notes

The minimum over the primes above `p` is a fold of `min` over Mathlib's
`IsDedekindDomain.primesOverFinset`, started at `ord_p m`; it does not depend on an enumeration
of these primes, and `le_localDepthExponent_iff` characterizes it in terms of
`Ideal.primesOver`. The order `ord_P(I)` is the multiplicity of `P` in the normalized
factorization of `I`. The definitions make sense for every ideal and every natural number `p`:
`j(I, p) = 0` unless `p` is a prime dividing `m`, and the zero ideal, which has no factorization,
gets the junk value `r(⊥) = 1`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), (3.3) and Theorem 3.6.
-/

public section

open Ideal UniqueFactorizationMonoid IsDedekindDomain NumberField NumberField.Units

namespace TauCeti.NumberField

variable (F : Type*) [Field F] [NumberField F]

/-- The **truncated local-depth exponent** `j(I, p)` of an ideal `I` of `𝓞 F` at `p`: the
minimum, over all primes `P` of `𝓞 F` above `p`, of
`min(ord_p m, max(0, ⌊ord_P(I) / e(P | p) - 1 / (p - 1)⌋))`, where `m` is the number of roots of
unity of `F` and `e(P | p)` is the ramification index. It vanishes unless `p` is a prime dividing
`m`. -/
noncomputable def localDepthExponent (I : Ideal (𝓞 F)) (p : ℕ) : ℕ :=
  (primesOverFinset (span {(p : ℤ)}) (𝓞 F)).fold min ((torsionOrder F).factorization p)
    fun P ↦ ⌊((normalizedFactors I).count P : ℚ) / P.ramificationIdx ℤ - 1 / ((p : ℚ) - 1)⌋.toNat

/-- The **local-depth order** `r(I) = ∏_{p ∣ m} p ^ j(I, p)` of an ideal `I` of `𝓞 F`, where `m`
is the number of roots of unity of `F` and `j(I, p)` is the truncated local-depth exponent. It is a
divisor of `m`, equal to `1` at the unit ideal and to `m` at sufficiently deep levels. -/
noncomputable def localDepthOrder (I : Ideal (𝓞 F)) : ℕ :=
  ∏ p ∈ (torsionOrder F).primeFactors, p ^ localDepthExponent F I p

variable {F} {I J : Ideal (𝓞 F)} {p : ℕ}

/-- The truncated local-depth exponent at `p` is at most the `p`-adic valuation `ord_p m` of the
number `m` of roots of unity. -/
theorem localDepthExponent_le_factorization (I : Ideal (𝓞 F)) (p : ℕ) :
    localDepthExponent F I p ≤ (torsionOrder F).factorization p :=
  (Finset.fold_min_le _).2 (.inl le_rfl)

/-- The truncated local-depth exponent at `p` vanishes unless `p` is a prime dividing the number
`m` of roots of unity. -/
theorem localDepthExponent_eq_zero_of_notMem_primeFactors (I : Ideal (𝓞 F))
    (hp : p ∉ (torsionOrder F).primeFactors) : localDepthExponent F I p = 0 :=
  Nat.le_zero.1 <| (localDepthExponent_le_factorization I p).trans_eq <| by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]

/-- The truncated local-depth exponent at `p` is at most the truncated depth at any prime in the
finite set `IsDedekindDomain.primesOverFinset` of prime factors of `p`. -/
private theorem localDepthExponent_le_of_mem_primesOverFinset {P : Ideal (𝓞 F)}
    (hP : P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 F)) :
    localDepthExponent F I p ≤
      ⌊((normalizedFactors I).count P : ℚ) / P.ramificationIdx ℤ - 1 / ((p : ℚ) - 1)⌋.toNat :=
  (Finset.fold_min_le _).2 (.inr ⟨P, hP, le_rfl⟩)

/-- **Characterization of the truncated local-depth exponent.** A natural number `k` is at most
`j(I, p)` exactly when `k ≤ ord_p m` and `k` is at most `⌊ord_P(I) / e(P | p) - 1 / (p - 1)⌋` at
every prime `P` above `p`. -/
theorem le_localDepthExponent_iff {k : ℕ} :
    k ≤ localDepthExponent F I p ↔ k ≤ (torsionOrder F).factorization p ∧
      ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 F),
        k ≤ ⌊((normalizedFactors I).count P : ℚ) / P.ramificationIdx ℤ -
          1 / ((p : ℚ) - 1)⌋.toNat := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
    simp only [localDepthExponent, Finset.le_fold_min, mem_primesOverFinset_iff hp0 (𝓞 F)]
  · -- both sides say `k = 0`, since `ord_p m = 0`
    have h0 := Nat.factorization_eq_zero_of_not_prime (torsionOrder F) hp
    rw [localDepthExponent_eq_zero_of_notMem_primeFactors I
      fun h ↦ hp (Nat.prime_of_mem_primeFactors h), h0]
    exact ⟨fun hk ↦ ⟨hk, fun _ _ ↦ (Nat.le_zero.1 hk).trans_le (Nat.zero_le _)⟩, And.left⟩

/-- **The local-depth exponent without denominators.** For `k ≠ 0`, `k ≤ j(I, p)` exactly when
`k ≤ ord_p m` and `e(P | p) (k (p - 1) + 1) ≤ (p - 1) ord_P(I)` at every prime `P` above `p`. For
`k = 0` the left side always holds, while the inequality can fail. -/
theorem le_localDepthExponent_iff_ramificationIdx_mul_le {k : ℕ} (hk : k ≠ 0) :
    k ≤ localDepthExponent F I p ↔ k ≤ (torsionOrder F).factorization p ∧
      ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 F),
        P.ramificationIdx ℤ * (k * (p - 1) + 1) ≤ (p - 1) * (normalizedFactors I).count P := by
  refine le_localDepthExponent_iff.trans (and_congr_right fun hkp ↦ forall₂_congr fun P hP ↦ ?_)
  have hp : p.Prime := by
    by_contra hp
    exact hk (Nat.le_zero.1 (hkp.trans_eq (Nat.factorization_eq_zero_of_not_prime _ hp)))
  have : P.IsPrime := hP.1
  have he : (0 : ℚ) < P.ramificationIdx ℤ := mod_cast ramificationIdx_pos ℤ P
  have hp1 : (0 : ℚ) < p - 1 := sub_pos.2 (mod_cast hp.one_lt)
  rw [Int.floor_toNat, Nat.le_floor_iff' hk, ← Nat.cast_le (α := ℚ),
    le_sub_iff_add_le, le_div_iff₀ he, ← mul_le_mul_iff_right₀ hp1]
  push_cast [hp.one_lt.le]
  field_simp

/-- The truncated local-depth exponent at `p` is at most the truncated depth at every prime
above `p`. -/
theorem localDepthExponent_le {P : Ideal (𝓞 F)} (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 F)) :
    localDepthExponent F I p ≤
      ⌊((normalizedFactors I).count P : ℚ) / P.ramificationIdx ℤ - 1 / ((p : ℚ) - 1)⌋.toNat :=
  (le_localDepthExponent_iff.1 le_rfl).2 P hP

/-- The truncated local-depth exponent bounds the multiplicity of the level from below:
`e(P | p) j(I, p) ≤ ord_P(I)` at every prime `P` above `p`. -/
theorem ramificationIdx_mul_localDepthExponent_le_count {P : Ideal (𝓞 F)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 F)) :
    P.ramificationIdx ℤ * localDepthExponent F I p ≤ (normalizedFactors I).count P := by
  rcases eq_or_ne (localDepthExponent F I p) 0 with hj | hj
  · rw [hj, mul_zero]
    exact Nat.zero_le _
  have hp : p.Prime := by
    by_contra hp
    exact hj (localDepthExponent_eq_zero_of_notMem_primeFactors I
      fun h ↦ hp (Nat.prime_of_mem_primeFactors h))
  have h := ((le_localDepthExponent_iff_ramificationIdx_mul_le hj).1 le_rfl).2 P hP
  refine Nat.le_of_mul_le_mul_left (le_trans ?_ h) (Nat.sub_pos_of_lt hp.one_lt)
  nlinarith

private theorem localDepthExponent_eq_zero_of_count_eq_zero {P : Ideal (𝓞 F)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 F)) (hcount : (normalizedFactors I).count P = 0) :
    localDepthExponent F I p = 0 := by
  have : P.IsPrime := hP.1
  simpa [hcount, (ramificationIdx_pos ℤ P).ne'] using
    ramificationIdx_mul_localDepthExponent_le_count (I := I) hP

/-- The truncated local-depth exponent vanishes as soon as some prime above `p` does not divide
the level: the shallowest prime above `p` decides. -/
theorem localDepthExponent_eq_zero_of_not_le {P : Ideal (𝓞 F)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 F)) (hIP : ¬I ≤ P) :
    localDepthExponent F I p = 0 :=
  localDepthExponent_eq_zero_of_count_eq_zero hP <|
    Multiset.count_eq_zero.2 fun h ↦ hIP (dvd_iff_le.1 (dvd_of_mem_normalizedFactors h))

/-- The truncated local-depth exponent of the unit ideal vanishes. -/
@[simp]
theorem localDepthExponent_top (p : ℕ) : localDepthExponent F ⊤ p = 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := nonempty_primesOver (S := 𝓞 F) (span {(p : ℤ)})
    exact localDepthExponent_eq_zero_of_not_le hP fun h ↦ hP.1.ne_top (top_le_iff.1 h)
  · exact localDepthExponent_eq_zero_of_notMem_primeFactors ⊤
      fun h ↦ hp (Nat.prime_of_mem_primeFactors h)

/-- The truncated local-depth exponent of the zero ideal, which has no factorization, vanishes. -/
@[simp]
theorem localDepthExponent_bot (p : ℕ) : localDepthExponent F ⊥ p = 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := nonempty_primesOver (S := 𝓞 F) (span {(p : ℤ)})
    exact localDepthExponent_eq_zero_of_count_eq_zero hP <| by
      rw [← zero_eq_bot, normalizedFactors_zero, Multiset.count_zero]
  · exact localDepthExponent_eq_zero_of_notMem_primeFactors ⊥
      fun h ↦ hp (Nat.prime_of_mem_primeFactors h)

/-- The truncated local-depth exponent grows with the depth of the level: a nonzero ideal `J ≤ I`
has `j(I, p) ≤ j(J, p)`. -/
theorem localDepthExponent_le_of_le (hJ : J ≠ ⊥) (hJI : J ≤ I) (p : ℕ) :
    localDepthExponent F I p ≤ localDepthExponent F J p := by
  have hle : normalizedFactors I ≤ normalizedFactors J :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (ne_bot_of_le_ne_bot hJ hJI) hJ).1
      (dvd_iff_le.2 hJI)
  refine (Finset.le_fold_min _).2 ⟨localDepthExponent_le_factorization I p, fun P hP ↦ ?_⟩
  refine (localDepthExponent_le_of_mem_primesOverFinset hP).trans
    (Int.toNat_le_toNat (Int.floor_mono ?_))
  gcongr

/-- **The full-depth criterion at one prime.** If `ord_P(I) ≥ e(P | p) (ord_p m + 1 / (p - 1))`
at every prime `P` above `p`, then `j(I, p) = ord_p m`. -/
theorem localDepthExponent_eq_factorization
    (h : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 F),
      (P.ramificationIdx ℤ : ℚ) * ((torsionOrder F).factorization p + 1 / ((p : ℚ) - 1)) ≤
        (normalizedFactors I).count P) :
    localDepthExponent F I p = (torsionOrder F).factorization p := by
  refine le_antisymm (localDepthExponent_le_factorization I p)
    (le_localDepthExponent_iff.2 ⟨le_rfl, fun P hP ↦ ?_⟩)
  have : P.IsPrime := hP.1
  have he : (0 : ℚ) < P.ramificationIdx ℤ := mod_cast ramificationIdx_pos ℤ P
  have hle : ((torsionOrder F).factorization p : ℚ) ≤
      (normalizedFactors I).count P / P.ramificationIdx ℤ - 1 / ((p : ℚ) - 1) := by
    rw [le_sub_iff_add_le, le_div_iff₀ he, mul_comm]
    exact h P hP
  rw [← Int.toNat_natCast ((torsionOrder F).factorization p)]
  exact Int.toNat_le_toNat (Int.le_floor.2 (mod_cast hle))

/-- The local-depth order is positive. -/
theorem localDepthOrder_pos (I : Ideal (𝓞 F)) : 0 < localDepthOrder F I :=
  Finset.prod_pos fun _ hq ↦ pow_pos (Nat.pos_of_mem_primeFactors hq) _

instance (I : Ideal (𝓞 F)) : NeZero (localDepthOrder F I) :=
  ⟨(localDepthOrder_pos I).ne'⟩

/-- The `p`-adic valuation of the local-depth order `r(I)` is the truncated local-depth exponent
`j(I, p)`, for every `p`. -/
@[simp]
theorem factorization_localDepthOrder (I : Ideal (𝓞 F)) (p : ℕ) :
    (localDepthOrder F I).factorization p = localDepthExponent F I p := by
  rw [localDepthOrder, Nat.factorization_prod fun q hq ↦
    pow_ne_zero _ (Nat.pos_of_mem_primeFactors hq).ne', sum_apply]
  by_cases hp : p ∈ (torsionOrder F).primeFactors
  · rw [Finset.sum_eq_single p (fun q hq hqp ↦ ?_) (absurd hp),
      (Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
  · refine (Finset.sum_eq_zero fun q hq ↦ ?_).trans
      (localDepthExponent_eq_zero_of_notMem_primeFactors I hp).symm
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
      Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hq hp).symm]

/-- The `p`-part `p ^ j(I, p)` of the local-depth order divides `r(I)`. -/
theorem pow_localDepthExponent_dvd_localDepthOrder (I : Ideal (𝓞 F)) (p : ℕ) :
    p ^ localDepthExponent F I p ∣ localDepthOrder F I := by
  rw [← factorization_localDepthOrder]
  exact Nat.ordProj_dvd _ _

/-- The local-depth order `r(I)` divides the number `m` of roots of unity of `F`. -/
theorem localDepthOrder_dvd_torsionOrder (I : Ideal (𝓞 F)) :
    localDepthOrder F I ∣ torsionOrder F :=
  (Nat.factorization_le_iff_dvd (localDepthOrder_pos I).ne' (torsionOrder_ne_zero F)).1
    fun p ↦ by simpa using localDepthExponent_le_factorization I p

/-- The field `F` contains the roots of unity of order `r(I)`, since `r(I)` divides the number of
roots of unity of `F`. -/
instance hasEnoughRootsOfUnity_localDepthOrder (I : Ideal (𝓞 F)) :
    HasEnoughRootsOfUnity F (localDepthOrder F I) :=
  .of_dvd F (localDepthOrder_dvd_torsionOrder I)

/-- The local-depth order of the unit ideal is `1`. -/
@[simp]
theorem localDepthOrder_top : localDepthOrder F ⊤ = 1 :=
  Finset.prod_eq_one fun p _ ↦ by rw [localDepthExponent_top, pow_zero]

/-- The local-depth order of the zero ideal is the junk value `1`. -/
@[simp]
theorem localDepthOrder_bot : localDepthOrder F ⊥ = 1 :=
  Finset.prod_eq_one fun p _ ↦ by rw [localDepthExponent_bot, pow_zero]

variable (I p) in
/-- The `p`-primary part `p ^ j(I, p)` of the local-depth order divides the level `I`. -/
private theorem span_pow_localDepthExponent_dvd :
    span {(p : 𝓞 F)} ^ localDepthExponent F I p ∣ I := by
  by_cases hp : p.Prime
  swap
  · rw [localDepthExponent_eq_zero_of_notMem_primeFactors I
      fun h ↦ hp (Nat.prime_of_mem_primeFactors h), pow_zero]
    exact one_dvd I
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact dvd_zero _
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine (dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero _ (by simpa using hp0)) hI).2 (Multiset.le_iff_count.2 fun P ↦ ?_)
  rw [normalizedFactors_pow, Multiset.count_nsmul]
  by_cases hP : P ∈ normalizedFactors (span {(p : 𝓞 F)})
  swap
  · rw [Multiset.count_eq_zero.2 hP, mul_zero]
    exact Nat.zero_le _
  have hP' : P.IsPrime := isPrime_of_prime (prime_of_normalized_factor P hP)
  have : P.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff hP'.ne_top (Nat.prime_iff_prime_int.1 hp)).2
      (by simpa using dvd_span_singleton.1 (dvd_of_mem_normalizedFactors hP))
  rw [← ramificationIdx_eq_count_normalizedFactors_span_natCast P hp0, mul_comm]
  exact ramificationIdx_mul_localDepthExponent_le_count ⟨hP', this⟩

/-- **The local-depth order divides the level**: `I ≤ (r(I))`. -/
theorem le_span_localDepthOrder (I : Ideal (𝓞 F)) : I ≤ span {(localDepthOrder F I : 𝓞 F)} := by
  rw [← dvd_iff_le, localDepthOrder, Nat.cast_prod, ← prod_span_singleton]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ ?_) fun p _ ↦ ?_
  · exact (isCoprime_span_singleton_iff _ _).2 (Nat.Coprime.cast (Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq)))
  · rw [Nat.cast_pow, ← span_singleton_pow]
    exact span_pow_localDepthExponent_dvd I p

/-- The local-depth order grows with the depth of the level: `r(I) ∣ r(J)` for a nonzero ideal
`J ≤ I`. -/
theorem localDepthOrder_dvd_of_le (hJ : J ≠ ⊥) (hJI : J ≤ I) :
    localDepthOrder F I ∣ localDepthOrder F J :=
  Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (localDepthExponent_le_of_le hJ hJI p)

/-- For a nonzero ideal `J ≤ I`, the `p`-part `p ^ j(I, p)` of `r(I)` divides `r(J)`. -/
theorem pow_localDepthExponent_dvd_localDepthOrder_of_le (hJ : J ≠ ⊥) (hJI : J ≤ I) (p : ℕ) :
    p ^ localDepthExponent F I p ∣ localDepthOrder F J :=
  (pow_localDepthExponent_dvd_localDepthOrder I p).trans (localDepthOrder_dvd_of_le hJ hJI)

/-- **The full-depth criterion.** If `ord_P(I) ≥ e(P | p) (ord_p m + 1 / (p - 1))` for every prime
`p` dividing the number `m` of roots of unity of `F` and every prime `P` above `p`, then the
local-depth order of `I` is `m`. -/
theorem localDepthOrder_eq_torsionOrder
    (h : ∀ p ∈ (torsionOrder F).primeFactors, ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 F),
      (P.ramificationIdx ℤ : ℚ) * ((torsionOrder F).factorization p + 1 / ((p : ℚ) - 1)) ≤
        (normalizedFactors I).count P) :
    localDepthOrder F I = torsionOrder F := by
  rw [localDepthOrder, Finset.prod_congr rfl fun p hp ↦ by
      rw [localDepthExponent_eq_factorization (h p hp)],
    ← Nat.prod_primeFactors_pow_factorization (torsionOrder_ne_zero F)]

/-- **An explicit level of full depth.** With `m` the number of roots of unity of `F`, the
local-depth order of the ideal `(m ^ 2)` is `m`. -/
theorem localDepthOrder_span_torsionOrder_sq :
    localDepthOrder F (span {(torsionOrder F : 𝓞 F) ^ 2}) = torsionOrder F := by
  refine localDepthOrder_eq_torsionOrder fun p hp P ⟨_, _⟩ ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ (torsionOrder F).factorization p :=
    (hp'.dvd_iff_one_le_factorization (torsionOrder_ne_zero F)).1 (Nat.dvd_of_mem_primeFactors hp)
  -- `p ^ (ord_p m)` divides `m`, so `P` occurs in `(m)` at least `e (ord_p m)` times
  have hcount : (torsionOrder F).factorization p * P.ramificationIdx ℤ ≤
      (normalizedFactors (span {(torsionOrder F : 𝓞 F)})).count P := by
    have hdvd : span {(p : 𝓞 F)} ^ (torsionOrder F).factorization p ∣
        span {(torsionOrder F : 𝓞 F)} := by
      rw [span_singleton_pow, span_singleton_dvd_span_singleton_iff_dvd]
      exact_mod_cast Nat.cast_dvd_cast (Nat.ordProj_dvd _ _)
    have hle := Multiset.count_le_of_le P <| (dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ (by simpa using hp'.ne_zero)) (by simp [torsionOrder_ne_zero])).1 hdvd
    rwa [normalizedFactors_pow, Multiset.count_nsmul,
      ← ramificationIdx_eq_count_normalizedFactors_span_natCast P (by simpa using hp'.ne_zero)]
      at hle
  rw [← span_singleton_pow, normalizedFactors_pow, Multiset.count_nsmul]
  have h1 : 1 / ((p : ℚ) - 1) ≤ 1 :=
    (div_le_one (sub_pos.2 (mod_cast hp'.one_lt))).2 (le_sub_iff_add_le.2 (mod_cast hp'.two_le))
  calc (P.ramificationIdx ℤ : ℚ) * ((torsionOrder F).factorization p + 1 / ((p : ℚ) - 1))
      ≤ P.ramificationIdx ℤ * (2 * (torsionOrder F).factorization p) := by
        have : (1 : ℚ) ≤ (torsionOrder F).factorization p := mod_cast hk
        gcongr
        linarith
    _ ≤ _ := by
        rw [mul_left_comm]
        exact_mod_cast Nat.mul_le_mul_left 2 ((mul_comm _ _).trans_le hcount)

end TauCeti.NumberField
