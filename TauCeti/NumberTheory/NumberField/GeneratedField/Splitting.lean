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
import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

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
  -- Restricting scalars leaves the underlying type of K⟮x⟯ definitionally unchanged.
  let : Algebra K M := (inferInstance : Algebra K K⟮x⟯)
  have : NumberField M := K.numberField_adjoin_simple x (hx.tower_top (A := ℚ))
  let O := K.adjoinIntegerOrder x hx
  filter_upwards [O.index.primeFactors.finite_toSet.compl_mem_cofinite,
    (finite_ramifiedPrimes (K := M)).compl_mem_cofinite] with p hd hu hp hK hgen
  have : Fact p.Prime := ⟨hp⟩
  have hpd : ¬ p ∣ O.index := fun h ↦ hd (Nat.mem_primeFactors.mpr
    ⟨hp, h, O.index_ne_zero⟩)
  have hun : Algebra.IsUnramifiedIn (𝓞 M) (span {(p : ℤ)}) :=
    by_contra fun h ↦ hu (mem_ramifiedPrimes_iff.mpr ⟨hp, h⟩)
  rw [← RingOfIntegers.rank,
    ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  intro P hP
  have := hP.1
  have := hP.2
  have : P.IsMaximal := IsMaximal.of_liesOver_isMaximal P (span {(p : ℤ)})
  have := P.charP_quotient_of_liesOver_span_int p
  have := Ring.HasFiniteQuotients.finiteQuotient
    (ne_bot_of_mem_primesOver (span_singleton_natCast_ne_bot hp.ne_zero) hP)
  refine ⟨ramificationIdx_eq_one_iff.mpr (hun P hP.1 hP.2), ?_⟩
  rw [← Nat.dvd_one, inertiaDeg_dvd_iff_forall_mk_pow_eq
    ((P.natCast_mem_iff_dvd_of_liesOver (p := p)).mpr (dvd_refl p)) 1, pow_one]
  let r := (Ideal.Quotient.mk P).toIntAlgHom
  let f := ((frobenius (𝓞 M ⧸ P) p).comp (Ideal.Quotient.mk P)).toIntAlgHom
  have hfr (z : 𝓞 M) : f z = r z ↔ Ideal.Quotient.mk P z ^ p = Ideal.Quotient.mk P z := by
    simp only [f, r, RingHom.toIntAlgHom_apply, RingHom.comp_apply, frobenius_def]
  have hO : O.toRingOfIntegers ≤ AlgHom.equalizer f r := by
    rw [K.toRingOfIntegers_adjoinIntegerOrder]
    apply Algebra.adjoin_le
    rintro z (hz | hz)
    · -- The chosen K-algebra structure on M lets coe_algebraMap_apply identify values in Ω.
      have hr : (z : M) ∈ Set.range (algebraMap K M) :=
        ⟨⟨_, hz⟩, Subtype.ext (K⟮x⟯.coe_algebraMap_apply _)⟩
      obtain ⟨t, rfl⟩ :=
        (RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range (K := K) z).2 hr
      exact (hfr _).2 (P.mk_algebraMap_pow_eq_of_ncard_primesOver_eq_finrank hK t)
    · exact (hfr z).2 (hgen P hP z hz)
  intro z
  have hz : f (O.index • z) = r (O.index • z) := hO (by
    rw [nsmul_eq_mul]
    exact O.conductor_le_toRingOfIntegers
      (O.conductor.mul_mem_right z O.natCast_index_mem_conductor))
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hz
  exact (hfr z).1 (mul_left_cancel₀ (mt (CharP.cast_eq_zero_iff (𝓞 M ⧸ P) p O.index).mp hpd) hz)

end IntermediateField
