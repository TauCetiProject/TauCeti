/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Avoiding cyclotomic traces at auxiliary primes

In choosing a small quaternionic level one excludes primes dividing
`ζ + ζ⁻¹ - 2` for nontrivial roots of unity `ζ` in quadratic extensions of a totally real
number field `K`. This expression is the trace defect of the eigenvalue ratio of an element
of finite projective order. It vanishes modulo a prime where that element has unipotent
reduction up to scalars.

At a prime of residue characteristic `ℓ`, the only possible obstructions come from roots of
`ℓ`-power order. It suffices to test one primitive `ℓ`-th root. Over a totally real field the
test is exactly `2 < [K(μ_ℓ) : K]`. The exceptional primes form a finite set, so one can
discard them from an infinite set of primes with a prescribed Frobenius class.

## References

* M. Emerton, T. Gee and D. Savitt, *Lattices in the cohomology of Shimura curves*, §6.2.
* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL2*, §8.1, Remark 8.1.3.
-/

public section

open NumberField IntermediateField IsDedekindDomain
open TauCeti (rationalPrimeBelow prime_rationalPrimeBelow)

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace IsPrimitiveRoot

/-- If `t = ζ + ζ⁻¹` belongs to the base, the primes dividing `t - 2` are exactly the
primes whose residue characteristic has a power equal to the order of `ζ`. -/
theorem sub_two_mem_asIdeal_iff {n : ℕ} [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    {t : 𝓞 K} (ht : algebraMap K L (t : K) = ζ + ζ⁻¹) (v : HeightOneSpectrum (𝓞 K)) :
    t - 2 ∈ v.asIdeal ↔ ∃ k : ℕ, n = rationalPrimeBelow v ^ k := by
  obtain ⟨P, -, hP, hv⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 L)) (by simp)
  have hp := prime_rationalPrimeBelow v
  have hpP : (rationalPrimeBelow v : 𝓞 L) ∈ P := by
    rw [TauCeti.rationalPrimeBelow_def, ← hv, Ideal.under_under]
    exact Int.absNorm_under_mem P
  have hz := hζ.toInteger_isPrimitiveRoot
  have he : hζ.toInteger * algebraMap (𝓞 K) (𝓞 L) (t - 2) = (hζ.toInteger - 1) ^ 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L]
    simp only [map_sub, map_ofNat, map_pow, map_one]
    rw [← RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger, ht]
    field_simp [hζ.ne_zero (NeZero.ne n)]
    ring
  rw [← hv, Ideal.mem_under, ← P.unit_mul_mem_iff_mem (hz.isUnit (NeZero.ne n)), he,
    hP.pow_mem_iff_mem 2 (by decide)]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := TauCeti.exists_pow_prime_pow_eq_one_of_sub_one_mem hP.ne_top hp hpP
      (NeZero.ne n) hz.pow_eq_one h
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp ((hz.pow_eq_one_iff_dvd _).mp hk)
    exact ⟨j, hj⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have h1 : hζ.toInteger = 1 := by simpa [hk] using hz.pow_eq_one
      simp [h1]
    | succ k =>
      have : Fact (rationalPrimeBelow v).Prime := ⟨hp⟩
      have hz' : IsPrimitiveRoot hζ.toInteger (rationalPrimeBelow v ^ (k + 1)) := hk ▸ hz
      exact hP.mem_of_pow_mem _
        (P.mem_of_dvd hz'.associated_sub_one_pow_totient_prime_pow.symm.dvd hpP)

end IsPrimitiveRoot

namespace IsDedekindDomain.HeightOneSpectrum

/-- The root-of-unity condition at an auxiliary prime. Only traces in the ground field
are tested. Over a totally real number field this covers exactly the nontrivial roots of
unity of degree at most two. -/
def AvoidsCyclotomicTraces (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ ⦃ζ : AlgebraicClosure K⦄, IsOfFinOrder ζ → ζ ≠ 1 → ∀ ⦃t : 𝓞 K⦄,
    algebraMap K (AlgebraicClosure K) (t : K) = ζ + ζ⁻¹ → t - 2 ∉ v.asIdeal

theorem avoidsCyclotomicTraces_iff (v : HeightOneSpectrum (𝓞 K)) :
    v.AvoidsCyclotomicTraces ↔
      ∀ ⦃ζ : AlgebraicClosure K⦄, IsOfFinOrder ζ → ζ ≠ 1 → ∀ ⦃t : 𝓞 K⦄,
        algebraMap K (AlgebraicClosure K) (t : K) = ζ + ζ⁻¹ → t - 2 ∉ v.asIdeal :=
  Iff.rfl

/-- At a prime of residue characteristic `ℓ`, it suffices to test a single primitive
`ℓ`-th root of unity. Its trace must lie outside the base field. -/
theorem avoidsCyclotomicTraces_iff_add_inv_notMem_range (v : HeightOneSpectrum (𝓞 K))
    {ξ : AlgebraicClosure K} (hξ : IsPrimitiveRoot ξ (rationalPrimeBelow v)) :
    v.AvoidsCyclotomicTraces ↔ ξ + ξ⁻¹ ∉ Set.range (algebraMap K (AlgebraicClosure K)) := by
  have hp := prime_rationalPrimeBelow v
  have : NeZero (rationalPrimeBelow v) := ⟨hp.ne_zero⟩
  constructor
  · rintro h ⟨t, ht⟩
    have hf := hξ.isOfFinOrder hp.ne_zero
    obtain ⟨a, rfl⟩ := hf.exists_integer_of_algebraMap_eq_add_inv ht
    exact h hf (hξ.ne_one hp.one_lt) ht
      ((hξ.sub_two_mem_asIdeal_iff ht v).mpr ⟨1, (pow_one _).symm⟩)
  · intro h ζ hζ hne t ht hm
    have : NeZero (orderOf ζ) := ⟨hζ.orderOf_pos.ne'⟩
    have hz := IsPrimitiveRoot.orderOf ζ
    obtain ⟨k, hk⟩ := (hz.sub_two_mem_asIdeal_iff ht v).mp hm
    have hd : rationalPrimeBelow v ∣ orderOf ζ := by
      rcases k with _ | k
      · exact (hne (orderOf_eq_one_iff.mp (hk.trans (pow_zero _)))).elim
      · rw [hk]
        exact dvd_pow_self _ (Nat.succ_ne_zero _)
    have hle := hz.adjoin_add_inv_le (k := K)
      ((hξ.pow_eq_one_iff_dvd _).mpr hd)
    have hbot := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨(t : K), ht⟩)
    exact h (mem_bot.mp (adjoin_simple_eq_bot_iff.mp (eq_bot_iff.mpr (hle.trans_eq hbot))))

variable [NumberField K]

/-- Over a totally real number field the root-of-unity condition is equivalent to the
cyclotomic extension at the residue characteristic having degree greater than two. -/
theorem avoidsCyclotomicTraces_iff_two_lt_finrank [IsTotallyReal K]
    (v : HeightOneSpectrum (𝓞 K)) :
    v.AvoidsCyclotomicTraces ↔
      2 < Module.finrank K (CyclotomicField (rationalPrimeBelow v) K) := by
  have : NeZero (rationalPrimeBelow v) := ⟨(prime_rationalPrimeBelow v).ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K)
    (rationalPrimeBelow v)
  have := hξ.intermediateField_adjoin_isCyclotomicExtension K
  let e := IsCyclotomicExtension.algEquiv {rationalPrimeBelow v} K K⟮ξ⟯
    (CyclotomicField (rationalPrimeBelow v) K)
  rw [v.avoidsCyclotomicTraces_iff_add_inv_notMem_range hξ,
    hξ.add_inv_mem_range_iff_finrank_adjoin_le_two, not_le, e.toLinearEquiv.finrank_eq]

/-- Every exceptional residue characteristic `ℓ` satisfies `ℓ - 1 ≤ 2[K : ℚ]`. -/
theorem avoidsCyclotomicTraces_of_finrank_lt (v : HeightOneSpectrum (𝓞 K))
    (hv : 2 * Module.finrank ℚ K < rationalPrimeBelow v - 1) : v.AvoidsCyclotomicTraces := by
  have hp := prime_rationalPrimeBelow v
  have : NeZero (rationalPrimeBelow v) := ⟨hp.ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K)
    (rationalPrimeBelow v)
  rw [v.avoidsCyclotomicTraces_iff_add_inv_notMem_range hξ]
  intro ht
  have hdeg := TauCeti.IntermediateField.finrank_adjoin_le_two_of_add_inv_mem_range ht
  have := adjoin.finiteDimensional (hξ.isIntegral (A := K) hp.pos)
  have hd := hξ.totient_dvd_finrank_mul_finrank_adjoin (K := K) hp.pos
  rw [Nat.totient_prime hp] at hd
  exact hv.not_ge ((Nat.le_of_dvd (Nat.mul_pos Module.finrank_pos Module.finrank_pos) hd).trans
    ((Nat.mul_le_mul_left _ hdeg).trans_eq (mul_comm _ _)))

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- Only finitely many primes divide the trace defect of any nontrivial root of unity
whose trace belongs to the base field. -/
theorem finite_not_avoidsCyclotomicTraces (K : Type*) [Field K] [NumberField K] :
    {v : HeightOneSpectrum (𝓞 K) | ¬v.AvoidsCyclotomicTraces}.Finite := by
  let N := (2 * Module.finrank ℚ K + 1).factorial
  have hN : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine (TauCeti.primesDividing K N hN).finite_toSet.subset fun v hv ↦ ?_
  have hle := not_lt.mp (mt v.avoidsCyclotomicTraces_of_finrank_lt hv)
  exact (TauCeti.mem_primesDividing hN v).mpr (Int.natCast_dvd_natCast.mpr
    (Nat.dvd_factorial (prime_rationalPrimeBelow v).pos (by omega)))

end TauCeti
