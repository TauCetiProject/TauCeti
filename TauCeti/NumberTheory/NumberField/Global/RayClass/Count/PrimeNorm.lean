/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
public import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.EffectiveBounds.IdealCount.NormFiber
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Prime norms from the trivial ray class

Over a totally complex field, the prime norms of ideals in the trivial ray class are precisely
the rational primes represented by the norm of an integer congruent to one. In a bounded
interval, counting distinct represented rational primes rather than degree-one prime ideals of
the trivial ray class costs at most the field degree. This transfers lower bounds for counts of
degree-one primes in the trivial ray class to lower bounds for represented primes.

The generator criterion is `idealClass_eq_one_iff_exists_generator`, and the bound on the number
of ideals of a given prime norm comes from `card_absNormFiber_le_finrank_pow_cardFactors`.
-/

public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields.Modulus

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- A rational prime occurs as the norm of a prime ideal in the trivial ray class exactly when it
is the norm of an algebraic integer congruent to one modulo the finite part. -/
theorem exists_absNorm_eq_and_idealClass_eq_one_iff (𝔪 : Modulus K) {p : ℕ} (hp : p.Prime) :
    (∃ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal = p ∧
      ∃ hv : 𝔪.IsCoprimeTo v.asIdeal,
        idealClass 𝔪 ⟨v.asIdeal, mem_integralIdealsPrimeTo.mpr hv⟩ = 1) ↔
    ∃ α : 𝓞 K, α - 1 ∈ 𝔪.finitePart ∧ Algebra.norm ℤ α = (p : ℤ) := by
  constructor
  · rintro ⟨v, hv, hc, hclass⟩
    obtain ⟨α, hα, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator
      ⟨v.asIdeal, mem_integralIdealsPrimeTo.mpr hc⟩).mp hclass
    exact ⟨α, hα, by
      rw [← RingOfIntegers.natCast_absNorm_span_singleton_of_isTotallyComplex, ← hspan, hv]⟩
  · rintro ⟨α, hα, hαnorm⟩
    have hp' : Ideal.absNorm (Ideal.span {α}) = p := by
      exact_mod_cast (RingOfIntegers.natCast_absNorm_span_singleton_of_isTotallyComplex α).trans
        hαnorm
    have hne : Ideal.span {α} ≠ ⊥ :=
      Ideal.absNorm_eq_zero_iff.not.mp (hp'.trans_ne hp.ne_zero)
    have hprime : (Ideal.span {α}).IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rwa [hp'])
    let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {α}, hprime, hne⟩
    have hcop : 𝔪.IsCoprimeTo (Ideal.span {α}) := by
      refine isCoprimeTo_iff_sup_eq_top.mpr ⟨hne, (Ideal.eq_top_iff_one _).mpr ?_⟩
      exact sub_sub_cancel α 1 ▸ Ideal.sub_mem _
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self α)) (Ideal.mem_sup_right hα)
    exact ⟨v, hp', hcop, (idealClass_eq_one_iff_exists_generator _).mpr
      ⟨α, hα, by simp, rfl⟩⟩

/-- The count of degree-one prime ideals in the trivial ray class with norm in `(x, y]` is at
most `[K : ℚ]` times the number of distinct rational primes represented by norms of integers
congruent to one in this interval. In the imaginary quadratic case the factor is two. -/
theorem primeCount_idealClass_eq_one_degreeOne_le_finrank_mul_ncard (𝔪 : Modulus K) (x y : ℝ) :
    primeCount K {v | x < (Ideal.absNorm v.asIdeal : ℝ) ∧ v ∉ higherDegreePrimes K ∧
      ∃ hv : 𝔪.IsCoprimeTo v.asIdeal,
        idealClass 𝔪 ⟨v.asIdeal, mem_integralIdealsPrimeTo.mpr hv⟩ = 1} y ≤
    (Module.finrank ℚ K : ℝ) * ({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y ∧
      ∃ α : 𝓞 K, α - 1 ∈ 𝔪.finitePart ∧ Algebra.norm ℤ α = (p : ℤ)}.ncard : ℝ) := by
  classical
  let S : Set ℕ := {p | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y ∧
    ∃ α : 𝓞 K, α - 1 ∈ 𝔪.finitePart ∧ Algebra.norm ℤ α = (p : ℤ)}
  have hS : S.Finite := (Set.finite_Iic ⌊y⌋₊).subset fun _ hp ↦ Nat.le_floor hp.2.2.1
  rw [primeCount_eq_card, Set.ncard_eq_toFinset_card S hS, ← Nat.cast_mul, Nat.cast_le]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun v ↦ Ideal.absNorm v.asIdeal) ?_ _ ?_
  · intro v hv
    obtain ⟨hy, hx, hdeg, hclass⟩ := Finset.mem_filter.mp hv
    have hp := notMem_higherDegreePrimes_iff_prime_absNorm.mp hdeg
    rw [mem_normLE] at hy
    exact hS.mem_toFinset.mpr ⟨hp, hx, hy,
      (𝔪.exists_absNorm_eq_and_idealClass_eq_one_iff hp).mp ⟨v, rfl, hclass⟩⟩
  · intro p hp
    have hprime : p.Prime := (hS.mem_toFinset.mp hp).1
    refine (Finset.card_le_card_of_injOn
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : (Ideal (𝓞 K))⁰))
      (fun v hv ↦ Ideal.mem_absNormFiber.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h))).trans ?_
    simpa [ArithmeticFunction.cardFactors_apply_prime hprime] using
      (card_absNormFiber_le_finrank_pow_cardFactors (K := K) p)

end TauCeti.GlobalNumberFields.Modulus
