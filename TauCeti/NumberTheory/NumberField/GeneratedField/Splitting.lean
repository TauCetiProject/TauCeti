/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.GeneratedField.Basic
public import TauCeti.Algebra.CharP.Quotient
public import TauCeti.RingTheory.RamificationInertia.Frobenius
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Complete splitting after adjoining an integral generator

Away from primes dividing the index of the generated order and primes ramifying in the
generated field, complete splitting in the base can be tested upstairs on the one extra
generator. The residue-degree criterion identifies this test with trivial Frobenius.

## Provenance

The finite-index argument follows Cox, Exercise 11.21 and equation (11.30), as formalized
by Xiangmiao Yin in [XYin](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L132-L199).
-/

public section

open Filter NumberField Module Ideal

namespace NumberField

private theorem mk_pow_eq_of_mem_split_base (K M : IntermediateField ℚ ℂ)
    [NumberField K] (hKM : K ≤ M) (p : ℕ) [Fact p.Prime]
    (hK : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})]
    (z : 𝓞 M) (hzK : ((z : M) : ℂ) ∈ K) :
    Ideal.Quotient.mk P z ^ p = Ideal.Quotient.mk P z := by
  let : Algebra K M := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
  have hint : IsIntegral ℤ (⟨_, hzK⟩ : K) :=
    (isIntegral_algHom_iff ((IntermediateField.inclusion hKM).restrictScalars ℤ)
      (IntermediateField.inclusion hKM).injective).mp (RingOfIntegers.isIntegral_coe z)
  let t : 𝓞 K := ⟨⟨_, hzK⟩, hint⟩
  have ht : algebraMap (𝓞 K) (𝓞 M) t = z := RingOfIntegers.ext rfl
  let Q := P.under (𝓞 K)
  let e := zmodEquivQuotientOfNcardPrimesOverEqFinrank Q hK
  obtain ⟨a, ha⟩ := e.surjective (Ideal.Quotient.mk Q t)
  have hf : Ideal.Quotient.mk Q t ^ p = Ideal.Quotient.mk Q t := by
    rw [← ha, ← map_pow, ZMod.pow_card]
  simpa only [map_pow, quotientMap_mk, ht] using
    congrArg (quotientMap P (algebraMap (𝓞 K) (𝓞 M)) (I := Q) le_rfl) hf

/-- Outside finitely many primes, a prime splitting in the base field splits in the
generated field if every reduction of the integral generator is fixed by Frobenius. -/
theorem eventually_split_generatedField_of_pow_eq
    (K : IntermediateField ℚ ℂ) [NumberField K] (x : ℂ) (hx : IsIntegral ℤ x) :
    ∀ᶠ p : ℕ in cofinite, p.Prime →
      ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K →
      (∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 (generatedField K x)),
        ∀ z : 𝓞 (generatedField K x), ((z : generatedField K x) : ℂ) = x →
          (Ideal.Quotient.mk P z) ^ p = Ideal.Quotient.mk P z) →
      ((span {(p : ℤ)}).primesOver (𝓞 (generatedField K x))).ncard =
        finrank ℚ (generatedField K x) := by
  let M := generatedField K x
  have : NumberField M := generatedField_numberField K x hx
  let S := (generatedIntegerOrder K x).toSubmodule.toAddSubgroup
  have : Finite ((𝓞 M) ⧸ S) := finite_quotient_generatedIntegerOrder K x hx
  filter_upwards [S.index.primeFactors.finite_toSet.compl_mem_cofinite,
    (finite_ramifiedPrimes (K := M)).compl_mem_cofinite] with p hd hu hp hK hgen
  have : Fact p.Prime := ⟨hp⟩
  have hpd : ¬ p ∣ S.index := fun h ↦ hd (Nat.mem_primeFactors.mpr
    ⟨hp, h, S.index_ne_zero_of_finite⟩)
  have hun : Algebra.IsUnramifiedIn (𝓞 M) (span {(p : ℤ)}) :=
    by_contra fun h ↦ hu (mem_ramifiedPrimes_iff.mpr ⟨hp, h⟩)
  rw [← RingOfIntegers.rank,
    ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  intro P hP
  have := hP.1
  have := hP.2
  have : P.IsMaximal := IsMaximal.of_liesOver_isMaximal P (span {(p : ℤ)})
  have := P.charP_quotient_of_liesOver p
  have := Ring.HasFiniteQuotients.finiteQuotient
    (ne_bot_of_mem_primesOver (span_singleton_natCast_ne_bot hp.ne_zero) hP)
  refine ⟨ramificationIdx_eq_one_iff.mpr (hun P hP.1 hP.2), ?_⟩
  rw [← Nat.dvd_one, inertiaDeg_dvd_iff_forall_mk_pow_eq
    ((P.natCast_mem_iff_dvd_of_liesOver (p := p)).mpr (dvd_refl p)) 1, pow_one]
  let r := (Ideal.Quotient.mk P).toIntAlgHom
  let f := ((frobenius (𝓞 M ⧸ P) p).comp (Ideal.Quotient.mk P)).toIntAlgHom
  have hS : generatedIntegerOrder K x ≤ AlgHom.equalizer f r := by
    rw [generatedIntegerOrder_eq_adjoin]
    apply AlgHom.adjoin_le_equalizer
    rintro z (hz | hz)
    · exact mk_pow_eq_of_mem_split_base K M (le_generatedField K x) p hK P z hz
    · exact hgen P hP z hz
  intro z
  have hz : f (S.index • z) = r (S.index • z) := hS (S.nsmul_index_mem z)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hz
  exact mul_left_cancel₀ (mt (CharP.cast_eq_zero_iff (𝓞 M ⧸ P) p S.index).mp hpd) hz

end NumberField
