/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.Multiquadratic.Frobenius
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.Degree
import TauCeti.NumberTheory.Multiquadratic.MultiquadraticSplitting
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.RamificationInertia.SquareRoot
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# The decomposition law at an unramified prime of a multiquadratic field

Let `K = ℚ(√d₁, …, √dₙ)` be a number field generated over `ℚ` by square roots `r i` of integers
`d i`, and let `p` be an odd prime dividing none of the `d i`. The Frobenius at a prime `Q` of
`𝓞 K` above `p` acts on the generators by the Legendre symbols, `σ (r i) = (dᵢ/p) · r i`
(`NumberField.exists_isArithFrobAt_multiquadratic`). This file reads off from that action the
complete decomposition type of `p` in `K`:

* `p` is unramified in `K`: the inertia group of `Q` is trivial, because an element of it that
  negated some `r i` would force `2 r i ∈ Q`, hence `p ∣ 2 dᵢ`;
* the residue degree `f` of every prime above `p` is `1` if every `dᵢ` is a quadratic residue
  mod `p` and `2` otherwise, since `f` is the order of the Frobenius, an involution that is
  trivial exactly when every symbol is `1`;
* the number `g` of primes above `p` satisfies `g · f = [K : ℚ]`. When every `dᵢ` is a residue
  this is the splitting law `NumberField.ncard_primesOver_multiquadratic_iff` (`g = [K : ℚ]`);
  otherwise `g = [K : ℚ] / 2`, which is `2ⁿ⁻¹` under square-class independence of the radicands.

The same holds at `p = 2` when every `dᵢ` is `1` modulo `4`, with the congruence class of `dᵢ`
modulo `8` in place of the Legendre symbol. There the integral half-generator `(1 + r i) / 2`
replaces `r i`: an inertia element negating `r i` sends it to `1 - (1 + r i) / 2`, and the
difference `-r i` would then lie in `Q`, forcing `2 ∣ dᵢ`. The Frobenius above `2` is trivial
exactly when every `dᵢ` is `1` modulo `8` (`isArithFrobAt_eq_one_iff_mod_eight`), so `2` splits
completely exactly then, and otherwise has residue degree `2` and `[K : ℚ] / 2` primes above it.

No squarefreeness of the radicands is assumed: unramifiedness is proved directly from
`p ∤ 2 dᵢ`, or from `dᵢ ≡ 1 (mod 4)` at `2`, rather than through the discriminant.

## Main results

* `TauCeti.Multiquadratic.apply_eq_self_of_mem_inertia`: inertia at an odd prime `p` fixes every
  square root of an integer prime to `p`.
* `TauCeti.Multiquadratic.inertia_eq_bot_of_forall_not_dvd` and
  `TauCeti.Multiquadratic.isUnramifiedAt_of_forall_not_dvd`: an odd prime dividing no radicand
  has trivial inertia and is unramified.
* `TauCeti.Multiquadratic.inertiaDeg_eq_one_iff_forall_legendreSym_eq_one` and
  `TauCeti.Multiquadratic.inertiaDeg_eq_two_iff_exists_legendreSym_eq_neg_one`: the residue
  degree of a prime above such a `p` is `1` if every `dᵢ` is a quadratic residue mod `p`, and
  `2` if some `dᵢ` is not.
* `TauCeti.Multiquadratic.ncard_primesOver_mul_inertiaDeg_eq_finrank`: the number of primes
  above `p` times their residue degree is `[K : ℚ]`.
* `TauCeti.Multiquadratic.ncard_primesOver_mul_two_eq_finrank`: when some `dᵢ` is a non-residue,
  there are `[K : ℚ] / 2` primes above `p`.
* `TauCeti.Multiquadratic.eq_two_pow_sub_of_mul_two_pow_eq_finrank`: under square-class
  independence of `n` radicands, `g · 2ᵏ = [K : ℚ]` forces `g = 2ⁿ⁻ᵏ`.
* `TauCeti.Multiquadratic.ncard_primesOver_eq_two_pow_sub_one`: under square-class
  independence of `n` radicands, that number is `2ⁿ⁻¹`.
* `TauCeti.Multiquadratic.two_mul_two_pow_le_ncard_primesOver`: under square-class independence
  of `n` radicands, an odd prime dividing none of them, with some radicand a residue, has at
  least `2 * 2 ^ (n - 2)` primes above it.
* `TauCeti.Multiquadratic.apply_eq_self_of_mem_inertia_of_isIntegral`: an inertia element above `2`
  that fixes `x²` fixes `x`, if `(1 - x²) / 4` is integral.
* `TauCeti.Multiquadratic.apply_eq_self_of_mem_inertia_of_mod_four_eq_one`: inertia above `2`
  fixes every square root of an integer that is `1` modulo `4`.
* `TauCeti.Multiquadratic.inertia_eq_bot_of_forall_mod_four_eq_one` and
  `TauCeti.Multiquadratic.isUnramifiedAt_of_forall_mod_four_eq_one`: `2` has trivial inertia and
  is unramified when every radicand is `1` modulo `4`.
* `TauCeti.Multiquadratic.inertiaDeg_eq_one_iff_forall_mod_eight_eq_one` and
  `TauCeti.Multiquadratic.inertiaDeg_eq_two_iff_exists_mod_eight_eq_five`: the residue degree of
  a prime above `2` is `1` if every `dᵢ` is `1` modulo `8`, and `2` if some `dᵢ` is `5`
  modulo `8`.
* `TauCeti.Multiquadratic.ncard_primesOver_two_mul_inertiaDeg_eq_finrank` and
  `TauCeti.Multiquadratic.ncard_primesOver_two_eq_finrank_iff`: the prime-count formula at `2`,
  and the splitting law: `2` splits completely iff every `dᵢ` is `1` modulo `8`.
* `TauCeti.Multiquadratic.ncard_primesOver_two_mul_two_eq_finrank` and
  `TauCeti.Multiquadratic.ncard_primesOver_two_eq_two_pow_sub_one`: when some `dᵢ` is `5`
  modulo `8`, there are `[K : ℚ] / 2` primes above `2`, which is `2ⁿ⁻¹` under square-class
  independence.
* `TauCeti.Multiquadratic.inertiaDeg_dvd_two`: at every rational prime, ramified or not, the
  residue degree divides `2`.
* `NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_signPattern_eq`: away from `2 d₁ ⋯ dₙ`, a
  prime lies in the Frobenius fibre of an automorphism `σ` of the multiquadratic field exactly when
  its Legendre symbols at the `dᵢ` give the sign pattern of `σ`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §5.B.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9.
-/

public section

open NumberField Ideal Module MulAction
open scoped NumberField Pointwise

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} {d : ι → ℤ} {r : ι → K}
  {p : ℕ} [Fact p.Prime]

/-! ### Shared unramified-prime facts -/

/-- A number field generated over `ℚ` by square roots of integers is Galois over `ℚ`. -/
theorem isGalois_rat (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) : IsGalois ℚ K :=
  isGalois_of_adjoin_eq_top (d := fun i => (d i : ℚ)) (fun i => by rw [hr i]; simp) htop

/-- **Bounding a decomposition exponent by the number of radicands.** Under square-class
independence, an identity `g * 2 ^ k = [K : ℚ]` forces `k ≤ Nat.card ι`. -/
theorem le_card_of_mul_two_pow_eq_finrank [Finite ι]
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    {g k : ℕ} (h : g * 2 ^ k = finrank ℚ K) : k ≤ Nat.card ι := by
  have hr' (i : ι) : r i ^ 2 = algebraMap ℚ K (d i : ℚ) := by rw [hr i]; simp
  have hdeg := finrank_adjoin_range (K := ℚ) (L := K) (d := fun i => (d i : ℚ)) hr' hindep
  rw [htop, IntermediateField.finrank_top'] at hdeg
  rw [hdeg] at h
  exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp ⟨g, by simpa [mul_comm] using h.symm⟩

/-- **Reading a prime count off the degree.** Under square-class independence of `n` radicands,
`[K : ℚ] = 2 ^ n`, so a number `g` with `g * 2 ^ k = [K : ℚ]` is `2 ^ (n - k)`; the equation itself
forces `k ≤ n`. This is how the decomposition formulas `g · f · e = [K : ℚ]` are solved for the
number `g` of primes above a rational prime. -/
theorem eq_two_pow_sub_of_mul_two_pow_eq_finrank [Finite ι]
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    {g k : ℕ} (h : g * 2 ^ k = finrank ℚ K) : g = 2 ^ (Nat.card ι - k) := by
  have hk := le_card_of_mul_two_pow_eq_finrank hr htop hindep h
  have hr' (i : ι) : r i ^ 2 = algebraMap ℚ K (d i : ℚ) := by rw [hr i]; simp
  have hdeg := finrank_adjoin_range (K := ℚ) (L := K) (d := fun i => (d i : ℚ)) hr' hindep
  rw [htop, IntermediateField.finrank_top'] at hdeg
  rw [hdeg] at h
  rw [← Nat.sub_add_cancel hk, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos two_pos k) h

/-! ### The decomposition law at an odd prime -/

omit [Fact p.Prime] in
/-- **Inertia at an odd prime fixes the square roots of integers prime to it.** Let `Q` be a
prime of `𝓞 K` above an odd prime `p` (primality of `p` is not needed, only `p ≠ 2`), and let
`x ∈ K` square to an integer `c` with `p ∤ c`. Then every element of the inertia group of `Q` in
`Gal(K/ℚ)` fixes `x`. For `p` prime this is the case of valuation zero of
`IsDedekindDomain.HeightOneSpectrum.apply_eq_self_of_mem_inertia_of_even_padicValRat`. -/
theorem apply_eq_self_of_mem_inertia {x : K} {c : ℤ} (hx : x ^ 2 = algebraMap ℤ K c)
    (hodd : p ≠ 2) (hc : ¬ (p : ℤ) ∣ c) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] {τ : K ≃ₐ[ℚ] K} (hτ : τ ∈ Q.inertia (K ≃ₐ[ℚ] K)) :
    τ x = x := by
  have hx' : x ^ 2 = algebraMap ℚ K (c : ℚ) := by rw [hx]; simp
  rcases eq_or_ne p 0 with rfl | hp0
  · -- Over `(0)` the prime `Q` is zero, and its inertia group is trivial.
    have hQ : Q.LiesOver (⊥ : Ideal ℤ) := by simpa using ‹Q.LiesOver (span {((0 : ℕ) : ℤ)})›
    have hR := Ideal.mem_inertia.mp hτ (integralSqrt hx)
    rw [Ideal.eq_bot_of_liesOver_bot ℤ Q, Ideal.mem_bot, sub_eq_zero] at hR
    simpa [algebraMap_smul_eq_apply, algebraMap_integralSqrt] using
      congrArg (algebraMap (𝓞 K) K) hR
  have : Fact p.Prime := ⟨Q.prime_of_isPrime_of_liesOver hp0⟩
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)}) (by simpa) Q
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨Q, inferInstance, hQ0⟩
  have : w.asIdeal.LiesOver (span {(p : ℤ)}) := ‹Q.LiesOver _›
  refine w.apply_eq_self_of_mem_inertia_of_even_padicValRat hodd hx' ?_ hτ
  simp [padicValInt.eq_zero_of_not_dvd hc]

omit [Fact p.Prime] in
/-- **An odd prime dividing no radicand has trivial inertia.** Let `K` be generated over `ℚ` by
square roots `r i` of integers `d i`, and let `Q` be a prime of `𝓞 K` above an odd prime `p` with
`p ∤ d i` for all `i`. Then the inertia group of `Q` in `Gal(K/ℚ)` is trivial, so `p` is
unramified in `K`. No squarefreeness of the `d i` is needed. -/
theorem inertia_eq_bot_of_forall_not_dvd (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hodd : p ≠ 2)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] :
    Q.inertia (K ≃ₐ[ℚ] K) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ => ?_
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
  rintro _ ⟨i, rfl⟩
  exact apply_eq_self_of_mem_inertia (hr i) hodd (hcop i) Q hτ

omit [Fact p.Prime] in
/-- An odd prime dividing no radicand is unramified in the multiquadratic field. -/
theorem isUnramifiedAt_of_forall_not_dvd
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hodd : p ≠ 2)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  have := isGalois_rat hr htop
  exact (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := ℚ) Q).mpr
    (inertia_eq_bot_of_forall_not_dvd hr htop hodd hcop Q)

/-- **Residue degree one exactly at the residues.** Let `K` be generated over `ℚ` by square roots
`r i` of integers `d i`, and let `Q` be a prime of `𝓞 K` above an odd prime `p` dividing none of
the `d i`. Then `Q` has residue degree `1` iff every `d i` is a quadratic residue mod `p`. -/
theorem inertiaDeg_eq_one_iff_forall_legendreSym_eq_one
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hodd : p ≠ 2)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] :
    Q.inertiaDeg ℤ = 1 ↔ ∀ i, legendreSym p (d i) = 1 := by
  have := isGalois_rat hr htop
  have := isUnramifiedAt_of_forall_not_dvd hr htop hodd hcop Q
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (p := p) Q
  rw [Ideal.inertiaDeg_eq_orderOf Q hσ, orderOf_eq_one_iff]
  exact isArithFrobAt_multiquadratic_eq_one_iff d r hr htop hodd hcop Q hσ

/-- **Residue degree two exactly at a non-residue.** Let `K` be generated over `ℚ` by square roots
`r i` of integers `d i`, and let `Q` be a prime of `𝓞 K` above an odd prime `p` dividing none of
the `d i`. Then `Q` has residue degree `2` iff some `d i` is a quadratic non-residue mod `p`.
Together with `inertiaDeg_eq_one_iff_forall_legendreSym_eq_one`, the residue degree is always
`1` or `2`. -/
theorem inertiaDeg_eq_two_iff_exists_legendreSym_eq_neg_one
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hodd : p ≠ 2)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] :
    Q.inertiaDeg ℤ = 2 ↔ ∃ i, legendreSym p (d i) = -1 := by
  have := isGalois_rat hr htop
  have := isUnramifiedAt_of_forall_not_dvd hr htop hodd hcop Q
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (p := p) Q
  have hiff := isArithFrobAt_multiquadratic_eq_one_iff d r hr htop hodd hcop Q hσ
  -- Away from `p ∣ d i`, a Legendre symbol that is not `1` is `-1`.
  have hsym : (∃ i, legendreSym p (d i) = -1) ↔ ¬ ∀ i, legendreSym p (d i) = 1 := by
    simp only [not_forall]
    refine exists_congr fun i => ⟨fun h => by rw [h]; decide, fun h => ?_⟩
    refine (legendreSym.eq_one_or_neg_one p ?_).resolve_left h
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hcop i
  rw [Ideal.inertiaDeg_eq_orderOf Q hσ, hsym, ← hiff]
  refine ⟨fun h h1 => by simp [h1] at h, fun h => ?_⟩
  exact orderOf_eq_prime
    (aut_pow_two_eq_one_of_adjoin_eq_top (d := fun i => (d i : ℚ))
      (fun i => by rw [hr i]; simp) htop σ) h

omit [Fact p.Prime] in
/-- **The unramified prime-count formula.** If `K` is generated by square roots of integers
`d i`, and the odd prime `p` divides none of them, then the number of primes above `p` times
their common residue degree is `[K : ℚ]`. -/
theorem ncard_primesOver_mul_inertiaDeg_eq_finrank
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hodd : p ≠ 2)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * Q.inertiaDeg ℤ = finrank ℚ K := by
  have := isGalois_rat hr htop
  have := isUnramifiedAt_of_forall_not_dvd hr htop hodd hcop Q
  exact Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt Q

/-- **The number of primes above an odd prime with a non-residue radicand.** Let `K` be
generated over `ℚ` by square roots of integers `d i`, and let `p` be an odd prime dividing none of
them such that some `d i` is a quadratic non-residue mod `p`. Then there are exactly `[K : ℚ] / 2`
primes of `𝓞 K` above `p`. (When every `d i` is a residue, `p` splits completely instead:
`NumberField.ncard_primesOver_multiquadratic_iff`.) -/
theorem ncard_primesOver_mul_two_eq_finrank
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hodd : p ≠ 2)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (hnr : ∃ i, legendreSym p (d i) = -1) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * 2 = finrank ℚ K := by
  obtain ⟨Q, hQ, _⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (span {(p : ℤ)})
  rw [← (inertiaDeg_eq_two_iff_exists_legendreSym_eq_neg_one hr htop hodd hcop Q).mpr hnr]
  exact ncard_primesOver_mul_inertiaDeg_eq_finrank hr htop hodd hcop Q

/-- **The number of primes above an odd prime with a non-residue radicand, explicitly.** Let `K`
be generated over `ℚ` by square roots of `n` square-class independent integers `d i` (no nonempty
subset product is a square), and let `p` be an odd prime dividing none of them such that some
`d i` is a quadratic non-residue mod `p`. Then there are exactly `2 ^ (n - 1)` primes of `𝓞 K`
above `p`. -/
theorem ncard_primesOver_eq_two_pow_sub_one
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    (hodd : p ≠ 2) (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (hnr : ∃ i, legendreSym p (d i) = -1) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 2 ^ (Nat.card ι - 1) := by
  have := finite_of_forall_not_isSquare_prod (K := ℚ) (d := fun i => (d i : ℚ)) (root := r)
    (fun i => by rw [hr i]; simp) hindep
  exact eq_two_pow_sub_of_mul_two_pow_eq_finrank hr htop hindep (k := 1)
    (by rw [pow_one]; exact ncard_primesOver_mul_two_eq_finrank hr htop hodd hcop hnr)

/-- **Each rational prime has many primes above it in a multiquadratic field.** Let
`M = ℚ(√d₁, …, √dₙ)` be generated by the square roots of square-class independent integers and let
`q` be an odd prime dividing none of the radicands, with a radicand `d i₀` a quadratic residue
modulo `q`. Then `q` has at least `2 * 2 ^ (n - 2)` primes of `𝓞 M` above it: when every radicand
is a residue mod `q` there are `2 ^ n`, and otherwise the residue degree is two, leaving `2 ^ n /
2`, where a non-residue radicand is not `d i₀` and hence forces `n ≥ 2`. -/
theorem two_mul_two_pow_le_ncard_primesOver
    {root : ι → K} (hroot : ∀ i, root i ^ 2 = algebraMap ℚ K (d i : ℚ))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    {i₀ : ι} {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (hcop : ∀ i, ¬ (q : ℤ) ∣ d i)
    (hres : IsSquare ((d i₀ : ZMod q))) :
    2 * 2 ^ (Nat.card ι - 2) ≤
      (primesOver (span {(q : ℤ)}) (𝓞 (IntermediateField.adjoin ℚ (Set.range root)))).ncard := by
  classical
  have := Fact.mk hq
  have := finite_of_forall_not_isSquare_prod (d := fun i => (d i : ℚ)) hroot hindep
  have hgen := gen_sq_algebraMap_int hroot
  have hfinrank : finrank ℚ (IntermediateField.adjoin ℚ (Set.range root)) = 2 ^ Nat.card ι :=
    finrank_adjoin_range hroot hindep
  have : Nonempty ι := ⟨i₀⟩
  have hpos : 0 < Nat.card ι := Nat.card_pos
  have hres₀ : legendreSym q (d i₀) = 1 := by
    refine (legendreSym.eq_one_iff q ?_).2 hres
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hcop i₀
  by_cases hall : ∀ i, legendreSym q (d i) = 1
  · rw [(NumberField.ncard_primesOver_multiquadratic_iff d (gen root) hgen adjoin_gen_eq_top
      hodd hcop).mpr hall, hfinrank]
    have hstep : (2 : ℕ) ^ (Nat.card ι - 2) ≤ 2 ^ (Nat.card ι - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsucc : 2 * (2 : ℕ) ^ (Nat.card ι - 1) = 2 ^ Nat.card ι := by
      have harith : Nat.card ι - 1 + 1 = Nat.card ι := by omega
      rw [mul_comm, ← pow_succ, harith]
    omega
  · obtain ⟨i, hi⟩ : ∃ i, legendreSym q (d i) = -1 := by
      obtain ⟨i, hi⟩ := not_forall.mp hall
      have hne : ((d i : ℤ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hcop i
      exact ⟨i, (legendreSym.eq_one_or_neg_one q hne).resolve_left hi⟩
    -- A non-residue radicand differs from `d i₀`, so there are at least two of them.
    have hne : i ≠ i₀ := fun h => by
      rw [h, hres₀] at hi
      norm_num at hi
    have hcard : 2 ≤ Nat.card ι := Finite.one_lt_card_iff_nontrivial.mpr ⟨i, i₀, hne⟩
    rw [ncard_primesOver_eq_two_pow_sub_one hgen adjoin_gen_eq_top hindep hodd hcop ⟨i, hi⟩,
      show Nat.card ι - 1 = Nat.card ι - 2 + 1 by omega, pow_succ]
    exact (mul_comm _ _).le

/-! ### The decomposition law at `2`

When every radicand is `1` modulo `4`, the prime `2` is unramified as well, and the dyadic
Frobenius calculation `isArithFrobAt_eq_one_iff_mod_eight` plays the role of the Legendre symbols:
the residue degree above `2` is `1` if every `dᵢ` is `1` modulo `8` and `2` otherwise. -/

/-- **An inertia element above `2` that fixes `x²` fixes `x` when `x² ≡ 1` modulo `4`.** Let `Q` be
a prime of `𝓞 K` above `2`, and let `x ∈ K` be such that `(1 - x²) / 4` is an algebraic integer.
Then every element of the inertia group of `Q` in `Gal(K/ℚ)` that fixes `x²` fixes `x`. -/
theorem apply_eq_self_of_mem_inertia_of_isIntegral {x : K} (hx : IsIntegral ℤ ((1 - x ^ 2) / 4))
    (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(2 : ℤ)})] {τ : K ≃ₐ[ℚ] K}
    (hτ : τ ∈ Q.inertia (K ≃ₐ[ℚ] K)) (hτx : τ (x ^ 2) = x ^ 2) : τ x = x := by
  -- `τ x = ± x`; we rule out `τ x = -x`.
  rw [map_pow] at hτx
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hτx).resolve_right fun hneg ↦ ?_
  let c : 𝓞 K := ⟨(1 - x ^ 2) / 4, hx⟩
  have hc : algebraMap (𝓞 K) K c = (1 - x ^ 2) / 4 := RingOfIntegers.map_mk _ _
  -- The half-generator `w = (1 + x) / 2` is a root of `X² - X + c`, and `τ • w - w = -x`.
  have hint : IsIntegral ℤ ((1 + x) / 2) := by
    have : IsIntegral (𝓞 K) ((1 + x) / 2) := by
      refine ⟨.X ^ 2 - .X + .C c, by monicity!, ?_⟩
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hc]
      ring
    exact isIntegral_trans _ this
  let w : 𝓞 K := ⟨(1 + x) / 2, hint⟩
  have hw : algebraMap (𝓞 K) K w = (1 + x) / 2 := RingOfIntegers.map_mk _ _
  have hwsq : (τ • w - w) ^ 2 = 1 - 2 * (2 * c) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simp only [map_pow, map_sub, map_mul, map_one, map_ofNat, algebraMap_smul_eq_apply, hw, hc,
      map_div₀, map_add, hneg]
    ring
  -- `τ` acts trivially modulo `Q`, so `1 - 4c = (τ • w - w) ^ 2` lies in `Q`, and so does `1`.
  have h2 : (2 : 𝓞 K) ∈ Q := by
    simpa using (Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (2 : ℤ)) Q 2).mpr dvd_rfl
  have hmem := Q.pow_mem_of_mem (Ideal.mem_inertia.mp hτ w) 2 two_pos
  rw [hwsq, Q.sub_mem_iff_left (Q.mul_mem_right _ h2)] at hmem
  have h1 := (Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (2 : ℤ)) Q 1).mp (by simpa using hmem)
  omega

/-- **Inertia above `2` fixes the square roots of integers that are `1` modulo `4`.** Let `Q` be a
prime of `𝓞 K` above `2`, and let `x ∈ K` square to an integer `c ≡ 1 (mod 4)`. Then every element
of the inertia group of `Q` in `Gal(K/ℚ)` fixes `x`. -/
theorem apply_eq_self_of_mem_inertia_of_mod_four_eq_one {x : K} {c : ℤ}
    (hx : x ^ 2 = algebraMap ℤ K c) (hc : c % 4 = 1) (Q : Ideal (𝓞 K))
    [Q.LiesOver (span {(2 : ℤ)})] {τ : K ≃ₐ[ℚ] K} (hτ : τ ∈ Q.inertia (K ≃ₐ[ℚ] K)) :
    τ x = x := by
  refine apply_eq_self_of_mem_inertia_of_isIntegral ?_ Q hτ (by simp [hx])
  obtain ⟨m, rfl⟩ : ∃ m, c = 4 * m + 1 := ⟨c / 4, by omega⟩
  convert isIntegral_algebraMap (R := ℤ) (A := K) (x := -m) using 1
  rw [hx, eq_intCast, eq_intCast]
  push_cast
  ring

/-- **`2` has trivial inertia when every radicand is `1` modulo `4`.** Let `K` be generated over
`ℚ` by square roots `r i` of integers `d i ≡ 1 (mod 4)`, and let `Q` be a prime of `𝓞 K` above
`2`. Then the inertia group of `Q` in `Gal(K/ℚ)` is trivial. No squarefreeness of the `d i` is
needed. -/
theorem inertia_eq_bot_of_forall_mod_four_eq_one (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(2 : ℤ)})] :
    Q.inertia (K ≃ₐ[ℚ] K) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ => ?_
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
  rintro _ ⟨i, rfl⟩
  exact apply_eq_self_of_mem_inertia_of_mod_four_eq_one (hr i) (hd i) Q hτ

/-- `2` is unramified in the multiquadratic field when every radicand is `1` modulo `4`. -/
theorem isUnramifiedAt_of_forall_mod_four_eq_one
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  have := isGalois_rat hr htop
  exact (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := ℚ) Q).mpr
    (inertia_eq_bot_of_forall_mod_four_eq_one hr htop hd Q)

/-- **Residue degree one above `2` exactly when every radicand is `1` modulo `8`.** Let `K` be
generated over `ℚ` by square roots `r i` of integers `d i ≡ 1 (mod 4)`, and let `Q` be a prime of
`𝓞 K` above `2`. Then `Q` has residue degree `1` iff every `d i` is `1` modulo `8`. -/
theorem inertiaDeg_eq_one_iff_forall_mod_eight_eq_one
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    Q.inertiaDeg ℤ = 1 ↔ ∀ i, d i % 8 = 1 := by
  have := isGalois_rat hr htop
  have := isUnramifiedAt_of_forall_mod_four_eq_one hr htop hd Q
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (p := 2) Q
  rw [Ideal.inertiaDeg_eq_orderOf Q hσ, orderOf_eq_one_iff]
  exact isArithFrobAt_eq_one_iff_mod_eight d r hr htop hd Q hσ

/-- **Residue degree two above `2` exactly when some radicand is `5` modulo `8`.** Let `K` be
generated over `ℚ` by square roots `r i` of integers `d i ≡ 1 (mod 4)`, and let `Q` be a prime of
`𝓞 K` above `2`. Then `Q` has residue degree `2` iff some `d i` is `5` modulo `8`. Together with
`inertiaDeg_eq_one_iff_forall_mod_eight_eq_one`, the residue degree is always `1` or `2`. -/
theorem inertiaDeg_eq_two_iff_exists_mod_eight_eq_five
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    Q.inertiaDeg ℤ = 2 ↔ ∃ i, d i % 8 = 5 := by
  have := isGalois_rat hr htop
  have := isUnramifiedAt_of_forall_mod_four_eq_one hr htop hd Q
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (p := 2) Q
  -- A radicand `1` modulo `4` that is not `1` modulo `8` is `5` modulo `8`.
  have hmod : (∃ i, d i % 8 = 5) ↔ ¬ ∀ i, d i % 8 = 1 := by
    simp only [not_forall]
    exact exists_congr fun i => by have := hd i; omega
  rw [Ideal.inertiaDeg_eq_orderOf Q hσ, hmod,
    ← isArithFrobAt_eq_one_iff_mod_eight d r hr htop hd Q hσ]
  refine ⟨fun h h1 => by simp [h1] at h, fun h => ?_⟩
  exact orderOf_eq_prime
    (aut_pow_two_eq_one_of_adjoin_eq_top (d := fun i => (d i : ℚ))
      (fun i => by rw [hr i]; simp) htop σ) h

/-- **The prime-count formula at `2`.** If `K` is generated by square roots of integers
`d i ≡ 1 (mod 4)`, then the number of primes above `2` times their common residue degree is
`[K : ℚ]`. -/
theorem ncard_primesOver_two_mul_inertiaDeg_eq_finrank
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard * Q.inertiaDeg ℤ = finrank ℚ K := by
  have := isGalois_rat hr htop
  have := isUnramifiedAt_of_forall_mod_four_eq_one hr htop hd Q
  exact Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt Q

/-- **The splitting law at `2`.** Let `K` be generated over `ℚ` by square roots of integers
`d i ≡ 1 (mod 4)`. Then `2` splits completely in `K` (there are `[K : ℚ]` primes of `𝓞 K`
above `2`) iff every `d i` is `1` modulo `8`. -/
theorem ncard_primesOver_two_eq_finrank_iff
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = finrank ℚ K ↔ ∀ i, d i % 8 = 1 := by
  obtain ⟨Q, hQ, hQ2⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (span {((2 : ℕ) : ℤ)})
  rw [Nat.cast_ofNat] at hQ2
  rw [← inertiaDeg_eq_one_iff_forall_mod_eight_eq_one hr htop hd Q]
  have h := ncard_primesOver_two_mul_inertiaDeg_eq_finrank hr htop hd Q
  have hpos : 0 < finrank ℚ K := finrank_pos
  constructor
  · intro hsplit
    rw [hsplit] at h
    exact (Nat.mul_eq_left hpos.ne').mp h
  · intro h1
    rwa [h1, mul_one] at h

/-- **The number of primes above `2` when some radicand is `5` modulo `8`.** Let `K` be generated
over `ℚ` by square roots of integers `d i ≡ 1 (mod 4)`, some `d i` being `5` modulo `8`. Then there
are exactly `[K : ℚ] / 2` primes of `𝓞 K` above `2`. -/
theorem ncard_primesOver_two_mul_two_eq_finrank
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (h5 : ∃ i, d i % 8 = 5) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard * 2 = finrank ℚ K := by
  obtain ⟨Q, hQ, hQ2⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (span {((2 : ℕ) : ℤ)})
  rw [Nat.cast_ofNat] at hQ2
  rw [← (inertiaDeg_eq_two_iff_exists_mod_eight_eq_five hr htop hd Q).mpr h5]
  exact ncard_primesOver_two_mul_inertiaDeg_eq_finrank hr htop hd Q

/-- **The number of primes above `2` when some radicand is `5` modulo `8`, explicitly.** Let `K`
be generated over `ℚ` by square roots of `n` square-class independent integers `d i ≡ 1 (mod 4)`
(no nonempty subset product is a square), some `d i` being `5` modulo `8`. Then there are exactly
`2 ^ (n - 1)` primes of `𝓞 K` above `2`. -/
theorem ncard_primesOver_two_eq_two_pow_sub_one [Finite ι]
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    (hd : ∀ i, d i % 4 = 1) (h5 : ∃ i, d i % 8 = 5) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = 2 ^ (Nat.card ι - 1) := by
  exact eq_two_pow_sub_of_mul_two_pow_eq_finrank hr htop hindep (k := 1)
    (by rw [pow_one]; exact ncard_primesOver_two_mul_two_eq_finrank hr htop hd h5)

/-! ### Residue degrees divide two

At any rational prime, ramified or not, the residue degree divides the order of a Frobenius, which
is an involution. -/

/-- In an exponent-two Galois number field, the residue degree at any rational prime divides
two, without choosing square-root generators. -/
theorem inertiaDeg_dvd_two_of_exponent_dvd_two [IsGalois ℚ K] {p : ℕ} [Fact p.Prime]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] : Q.inertiaDeg ℤ ∣ 2 := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (p := p) Q
  exact (Ideal.inertiaDeg_dvd_orderOf Q hσ).trans
    (orderOf_dvd_of_pow_eq_one (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp σ))

/-- **Residue degrees in a multiquadratic field divide `2`.** Let `K` be generated over `ℚ` by
square roots of integers. Then every prime of `𝓞 K`, ramified or not and above any rational prime
`p`, including `p = 2`, has residue degree `1` or `2` over `p`. -/
theorem inertiaDeg_dvd_two (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] : Q.inertiaDeg ℤ ∣ 2 := by
  have := isGalois_rat hr htop
  exact inertiaDeg_dvd_two_of_exponent_dvd_two (p := p)
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
      (aut_pow_two_eq_one_of_adjoin_eq_top (d := fun i => (d i : ℚ))
        (fun i => by rw [hr i]; simp) htop)) Q

end TauCeti.Multiquadratic

/-! ### Frobenius fibres by Legendre symbols

An odd prime dividing no radicand is unramified (`isUnramifiedAt_of_forall_not_dvd`), so its
Frobenius class is defined, and `NumberField.signPattern_frobenius` reads it off from the Legendre
symbols. -/

namespace NumberField.Chebotarev

open IsDedekindDomain TauCeti.Multiquadratic

variable {ι : Type*} {L : Type*} [Field L] [CharZero L] {root : ι → L} {d : ι → ℤ}

/-- **Frobenius fibres of a multiquadratic field by Legendre symbols.** Away from `2 d₁ ⋯ dₙ`, a
prime `𝔭` of `𝓞 ℚ` lies in the Frobenius fibre of the automorphism `σ` of
`M = ℚ(√d₁, …, √dₙ)` exactly when its Legendre symbols at the `dᵢ` give the sign pattern of `σ`.
No independence of the `dᵢ` is needed. -/
theorem mem_frobeniusPrimeSet_mk_iff_signPattern_eq
    [NumberField (IntermediateField.adjoin ℚ (Set.range root))]
    [IsGalois ℚ (IntermediateField.adjoin ℚ (Set.range root))]
    (hroot : ∀ i, root i ^ 2 = algebraMap ℤ L (d i))
    (σ : IntermediateField.adjoin ℚ (Set.range root) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ (Set.range root))
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} (h2 : ((2 : ℤ) : 𝓞 ℚ) ∉ 𝔭.asIdeal)
    (hd : ∀ i, ((d i : ℤ) : 𝓞 ℚ) ∉ 𝔭.asIdeal) :
    𝔭 ∈ frobeniusPrimeSet ℚ (IntermediateField.adjoin ℚ (Set.range root))
        (ConjClasses.mk σ) ↔
      ∀ i, signPattern root σ i =
        if jacobiSym (d i) (Ideal.absNorm 𝔭.asIdeal) = 1 then 0 else 1 := by
  set p := Ideal.absNorm 𝔭.asIdeal
  have : Fact p.Prime := ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭⟩
  have hodd : p ≠ 2 := fun h ↦
    h2 ((Rat.HeightOneSpectrum.intCast_mem_iff_absNorm_asIdeal_dvd 𝔭).mpr
      (by exact_mod_cast (show p ∣ 2 from h ▸ dvd_rfl)))
  have hcop (i : ι) : ¬ (p : ℤ) ∣ d i := fun h ↦
    hd i ((Rat.HeightOneSpectrum.intCast_mem_iff_absNorm_asIdeal_dvd 𝔭).mpr h)
  have hroot' : ∀ i, root i ^ 2 = algebraMap ℚ L (d i) := fun i ↦ by rw [hroot i]; simp
  -- Every prime over `𝔭` is unramified, since `p` is odd and divides no `dᵢ`.
  have hur (Q : Ideal (𝓞 (IntermediateField.adjoin ℚ (Set.range root)))) [Q.IsPrime]
      [Q.LiesOver 𝔭.asIdeal] : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q
    exact isUnramifiedAt_of_forall_not_dvd (gen_sq_algebraMap_int hroot') adjoin_gen_eq_top hodd
      hcop Q
  rw [mem_frobeniusPrimeSet_iff_artinSymbol_eq hur]
  -- A Frobenius `τ` at a prime `Q` over `𝔭` represents the Artin symbol.
  obtain ⟨Q, hQp, hQo⟩ :=
    (inferInstance : Nonempty (𝔭.asIdeal.primesOver
      (𝓞 (IntermediateField.adjoin ℚ (Set.range root)))))
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  obtain ⟨τ, hτ⟩ := exists_isArithFrobAt ℚ Q hQ
  rw [artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q τ hτ, ConjClasses.mk_eq_mk_iff_isConj,
    aut_isConj_iff_eq hroot']
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q
  have : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q 𝔭.asIdeal _
  have hτℤ : IsArithFrobAt ℤ τ Q := isArithFrobAt_int_of_absNorm_eq 𝔭.asIdeal rfl Q hτ
  have hsign := signPattern_frobenius hroot p hodd hcop Q hτℤ
  -- An automorphism is determined by its sign pattern.
  constructor
  · rintro rfl i
    rw [hsign, jacobiSym.legendreSym.to_jacobiSym]
  · intro h
    refine signHom_injective hroot' ?_
    simp only [TauCeti.Multiquadratic.signHom_apply]
    congr 1
    funext i
    rw [hsign, h, jacobiSym.legendreSym.to_jacobiSym]

end NumberField.Chebotarev
