/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.GeneratedIntegerOrder
public import TauCeti.NumberTheory.NumberField.ResidueFrobenius
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Complete splitting after adjoining an integral generator

## Provenance

The finite-index argument follows Cox, Exercise 11.21 and equation (11.30), as formalized
by Xiangmiao Yin in [XYin](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L132-L199).
-/

public section

open Filter NumberField Module Ideal

namespace NumberField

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
  have : Finite ((𝓞 M) ⧸ (generatedIntegerOrder K x).toSubmodule) :=
    finite_quotient_generatedIntegerOrder K x hx
  let hKM := le_generatedField K x
  let : Algebra K M := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
  obtain ⟨d, hd, hS⟩ := exists_pos_nsmul_mem _ (generatedIntegerOrder K x)
  filter_upwards [d.primeFactors.finite_toSet.compl_mem_cofinite,
    (finite_ramifiedPrimes (K := M)).compl_mem_cofinite] with p hd' hu hp hK hgen
  have : Fact p.Prime := ⟨hp⟩
  have hpd : ¬ p ∣ d := fun h ↦ hd' (Nat.mem_primeFactors.mpr ⟨hp, h, hd.ne'⟩)
  have hun : Algebra.IsUnramifiedIn (𝓞 M) (span {(p : ℤ)}) :=
    by_contra fun h ↦ hu (mem_ramifiedPrimes_iff.mpr ⟨hp, h⟩)
  rw [← RingOfIntegers.rank,
    ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  intro P hP
  have := hP.1
  have := hP.2
  have : P.IsMaximal := IsMaximal.of_liesOver_isMaximal P (span {(p : ℤ)})
  have := residue_charP hp P hP
  let : Field (𝓞 M ⧸ P) := Ideal.Quotient.field P
  refine ⟨ramificationIdx_eq_one_iff.mpr (hun P hP.1 hP.2),
    (inertiaDeg_eq_one_iff_forall_pow_eq hp P hP).mpr ?_⟩
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine pow_eq_of_nsmul_mem p (Ideal.Quotient.mk P) _ d hpd ?_ hS w
  unfold generatedIntegerOrder
  apply pow_eq_on_adjoin
  intro z hz
  rcases hz with hzK | hzx
  · have hint : IsIntegral ℤ (⟨_, hzK⟩ : K) :=
      (isIntegral_algHom_iff ((IntermediateField.inclusion hKM).restrictScalars ℤ)
        (IntermediateField.inclusion hKM).injective).mp (RingOfIntegers.isIntegral_coe z)
    let t : 𝓞 K := ⟨⟨_, hzK⟩, hint⟩
    have ht : algebraMap (𝓞 K) (𝓞 M) t = z := RingOfIntegers.ext rfl
    let Q := P.under (𝓞 K)
    have hQ : Q ∈ (span {(p : ℤ)}).primesOver (𝓞 K) := ⟨inferInstance, inferInstance⟩
    have := hQ.1
    have := hQ.2
    let e := zmodEquivQuotientOfNcardPrimesOverEqFinrank Q hK
    obtain ⟨a, ha⟩ := e.surjective (Ideal.Quotient.mk Q t)
    have hf : (Ideal.Quotient.mk Q t) ^ p = Ideal.Quotient.mk Q t := by
      rw [← ha, ← map_pow, ZMod.pow_card]
    simpa only [ht] using quotient_pow_eq_of_le_comap (algebraMap (𝓞 K) (𝓞 M)) Q P le_rfl p t hf
  · exact hgen P hP z hzx

end NumberField
