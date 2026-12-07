/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.GeneratedField.Basic
public import TauCeti.RingTheory.Ideal.LiesOver
public import TauCeti.RingTheory.RamificationInertia.Frobenius
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Complete splitting after adjoining an integral generator

Outside the primes dividing the index of the generated order and those ramifying in `K(x)`,
a prime already splitting completely in `K` splits completely in `K(x)` if every reduction
of `x` is fixed by Frobenius.

## Provenance

The finite-index argument follows Cox, Exercise 11.21 and equation (11.30), as formalized
by Xiangmiao Yin in [XYin](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L132-L199).
-/

public section

open Filter NumberField Module Ideal
open scoped IntermediateField

namespace IntermediateField

variable {Ω : Type*} [Field Ω] [CharZero Ω]

private theorem exists_algebraMap_eq_of_mem_base (K : IntermediateField ℚ Ω) (x : Ω)
    (z : 𝓞 K⟮x⟯) (hz : ((z : K⟮x⟯) : Ω) ∈ K) :
    ∃ t : 𝓞 K, algebraMap (𝓞 K) (𝓞 K⟮x⟯) t = z := by
  let a : K := ⟨_, hz⟩
  have ha : algebraMap K K⟮x⟯ a = (z : K⟮x⟯) := Subtype.ext (K⟮x⟯.coe_algebraMap_apply a)
  have hint : IsIntegral ℤ a :=
    (isIntegral_algHom_iff ((Algebra.ofId K K⟮x⟯).restrictScalars ℤ)
      (algebraMap K K⟮x⟯).injective).mp (ha ▸ z.isIntegral_coe)
  refine ⟨⟨a, hint⟩, RingOfIntegers.ext ?_⟩
  exact (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K⟮x⟯) K⟮x⟯ ⟨a, hint⟩).symm.trans
    ((IsScalarTower.algebraMap_apply (𝓞 K) K K⟮x⟯ ⟨a, hint⟩).trans ha)

/-- Outside finitely many primes, a prime splitting in the base field splits in the
generated field if every reduction of the integral generator is fixed by Frobenius. -/
theorem eventually_splitCompletely_adjoin_simple_of_pow_eq
    (K : IntermediateField ℚ Ω) [NumberField K] (x : Ω) (hx : IsIntegral ℤ x) :
    ∀ᶠ p : ℕ in cofinite, p.Prime →
      ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K →
      (∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 (K⟮x⟯.restrictScalars ℚ)),
        ∀ z : 𝓞 (K⟮x⟯.restrictScalars ℚ), ((z : K⟮x⟯.restrictScalars ℚ) : Ω) = x →
          (Ideal.Quotient.mk P z) ^ p = Ideal.Quotient.mk P z) →
      ((span {(p : ℤ)}).primesOver (𝓞 (K⟮x⟯.restrictScalars ℚ))).ncard =
        finrank ℚ (K⟮x⟯.restrictScalars ℚ) := by
  let M := K⟮x⟯.restrictScalars ℚ
  have : NumberField M := K.numberField_adjoin_simple x (hx.tower_top (A := ℚ))
  let S := (K.generatedIntegerSubalgebra x).toSubmodule.toAddSubgroup
  have : Finite ((𝓞 M) ⧸ S) := K.finite_quotient_generatedIntegerSubalgebra x hx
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
  have : CharP (ℤ ⧸ span {(p : ℤ)}) p := ringChar.of_eq (Int.ringChar_idealQuot p)
  have := P.charP_quotient_of_liesOver (span {(p : ℤ)}) p
  have := Ring.HasFiniteQuotients.finiteQuotient
    (ne_bot_of_mem_primesOver (span_singleton_natCast_ne_bot hp.ne_zero) hP)
  refine ⟨ramificationIdx_eq_one_iff.mpr (hun P hP.1 hP.2), ?_⟩
  rw [← Nat.dvd_one, inertiaDeg_dvd_iff_forall_mk_pow_eq
    ((P.natCast_mem_iff_dvd_of_liesOver (p := p)).mpr (dvd_refl p)) 1, pow_one]
  let r := (Ideal.Quotient.mk P).toIntAlgHom
  let f := ((frobenius (𝓞 M ⧸ P) p).comp (Ideal.Quotient.mk P)).toIntAlgHom
  have hfr (z : 𝓞 M) : f z = r z ↔ Ideal.Quotient.mk P z ^ p = Ideal.Quotient.mk P z := by
    simp only [f, r, RingHom.toIntAlgHom_apply, RingHom.comp_apply, frobenius_def]
  have hS : K.generatedIntegerSubalgebra x ≤ AlgHom.equalizer f r := by
    apply (K.generatedIntegerSubalgebra_le_iff x _).2
    rintro z (hz | hz)
    · obtain ⟨t, rfl⟩ := exists_algebraMap_eq_of_mem_base K x z hz
      exact (hfr _).2 (P.mk_algebraMap_pow_eq_of_ncard_primesOver_eq_finrank hK t)
    · exact (hfr z).2 (hgen P hP z hz)
  intro z
  have hz : f (S.index • z) = r (S.index • z) := hS (S.nsmul_index_mem z)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hz
  exact (hfr z).1 (mul_left_cancel₀ (mt (CharP.cast_eq_zero_iff (𝓞 M ⧸ P) p S.index).mp hpd) hz)

end IntermediateField
