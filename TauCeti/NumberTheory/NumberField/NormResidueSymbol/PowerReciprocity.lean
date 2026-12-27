/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.NormResidueSymbol
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.ProductFormula
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Tame
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The general power reciprocity law

Let `K` be a number field containing the `n`-th roots of unity, and let `a, b` be nonzero coprime
algebraic integers of `K`. The power residue symbols
`(a / b)_n` and `(b / a)_n`, read at the principal ideals `(b)` and `(a)`, differ by the
norm-residue symbols at the places above `n` and at the infinite places:

`(a / b)_n * ((b / a)_n)⁻¹ = ∏ v ∣ n∞, (a, b)_v`.

The symbol is `(a, b)_v = Art_v(a)(ⁿ√b) / ⁿ√b`: its first argument acts through arithmetic local
reciprocity. This orientation determines which side carries the inverse. The residue symbols are
trivial at the primes above `n` by convention, so such primes enter only through the norm-residue
symbols. In particular the classical law, for `a`, `b` and `n` pairwise coprime, is a special
case.

The law is Hilbert's product formula `∏ v, (a, b)_v = 1`
(`TauCeti.GlobalNumberFields.finprod_normResidueSymbolAt_eq_one`) with the factors outside `n∞`
evaluated by the tame formula: such a factor is `(b / v)_n ^ v(a) * (a / v)_n ^ (-v(b))`. By
coprimality one of the two orders is zero, and the product over all these places is
`(b / a)_n * ((a / b)_n)⁻¹`.

## Main results

* `NumberField.RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq`: the general power reciprocity
  law.
* `NumberField.RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq_of_two_lt`: for `2 < n` the
  infinite places contribute nothing.

## References

* Parvati Shastri, *Reciprocity Laws: Artin–Hilbert*, §9, Theorem 5, p. 182.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Ideal TauCeti

namespace NumberField.RingOfIntegers

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  {a b : 𝓞 K}

variable (n a b) in
/-- The factor `(b / v)_n ^ v(a)` of `(b / a)_n` at the prime `v`, read in `K`. -/
private noncomputable def tamePart (v : HeightOneSpectrum (𝓞 K)) : K :=
  algebraMap (𝓞 K) K (powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk _ b)) ^
    multiplicity v.asIdeal (span {a})

private theorem tamePart_eq_one {v : HeightOneSpectrum (𝓞 K)} (ha : a ∉ v.asIdeal) :
    tamePart n a b v = 1 := by
  rw [tamePart, multiplicity_eq_zero_of_not_dvd (dvd_span_singleton.not.mpr ha), pow_zero]

/-- A prime above `n` contributes nothing for coprime integers, the residue symbol there being
trivial by convention. -/
private theorem tamePart_eq_one_of_natCast_mem (hab : IsCoprime a b) {v : HeightOneSpectrum (𝓞 K)}
    (hn : (n : 𝓞 K) ∈ v.asIdeal) : tamePart n a b v = 1 := by
  by_cases ha : a ∈ v.asIdeal
  · have hbv := Ideal.IsPrime.notMem_of_isCoprime_of_mem hab ha
    have hunit : IsUnit (Ideal.Quotient.mk v.asIdeal b) :=
      let _ := Ideal.Quotient.field v.asIdeal
      isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hbv)
    have hN : ¬(absNorm v.asIdeal).Coprime n := fun h ↦
      natCast_notMem_of_coprime_absNorm v.isPrime.ne_top h.symm hn
    rw [tamePart, powerResidueSymbol_of_not_coprime hN, MulChar.one_apply hunit, map_one, one_pow]
  · exact tamePart_eq_one ha

variable (a b) in
private theorem hasFiniteMulSupport_tamePart :
    (fun v ↦ tamePart n a b v).HasFiniteMulSupport :=
  (hasFiniteSupport_multiplicity (span {a})).hasFiniteMulSupport_fun_pow _

private theorem finprod_tamePart (ha : a ≠ 0) : ∏ᶠ v, tamePart n a b v =
    algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {a}) n (Ideal.Quotient.mk _ b)) := by
  rw [powerResidueSymbolIdeal_mk_eq_finprod (span_singleton_eq_bot.not.mpr ha),
    map_finprod _ ((hasFiniteSupport_multiplicity (span {a})).hasFiniteMulSupport_fun_pow _)]
  simp only [tamePart, map_pow]

/-- The factor of the product formula at a place not dividing `n`, for coprime integers. -/
private theorem coe_normResidueSymbolAtFinitePlace_of_isCoprime (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) {v : HeightOneSpectrum (𝓞 K)} (hn : (n : 𝓞 K) ∉ v.asIdeal) :
    ((v.normResidueSymbolAtFinitePlace n (Units.mk0 (a : K) (coe_ne_zero_iff.mpr ha))
        (Units.mk0 (b : K) (coe_ne_zero_iff.mpr hb)) : Kˣ) : K) =
      tamePart n a b v * (tamePart n b a v)⁻¹ := by
  by_cases hbv : b ∈ v.asIdeal
  · have hav := Ideal.IsPrime.notMem_of_isCoprime_of_mem hab.symm hbv
    rw [normResidueSymbolAtFinitePlace_swap, InvMemClass.coe_inv, Units.val_inv_eq_inv_val,
      v.coe_normResidueSymbolAtFinitePlace_of_notMem_right hn _ hav rfl, Units.val_mk0,
      v.ord_valuation_algebraMap_eq_multiplicity hb, tamePart_eq_one hav, one_mul,
      zpow_natCast, tamePart]
  · rw [v.coe_normResidueSymbolAtFinitePlace_of_notMem_right hn _ hbv rfl, Units.val_mk0,
      v.ord_valuation_algebraMap_eq_multiplicity ha, tamePart_eq_one hbv, inv_one,
      mul_one, zpow_natCast, tamePart]

/-- **The general power reciprocity law.** Let `K` be a number field containing the `n`-th roots of
unity and let `a, b` be nonzero coprime algebraic integers of `K`. Then
`(a / b)_n * ((b / a)_n)⁻¹` is the product of the norm-residue symbols
`(a, b)_v = Art_v(a)(ⁿ√b) / ⁿ√b` over the finite places `v` dividing `n` and the infinite places.

The elements `a` and `b` need not be prime to `n`: the residue symbols are trivial at the primes
above `n` by the convention of `Ideal.powerResidueSymbol`. The classical law, for `a`, `b` and `n`
pairwise coprime, is the case where no such prime divides `a` or `b`. -/
theorem powerResidueSymbolIdeal_mul_inv_eq (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) :
    algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {b}) n (Ideal.Quotient.mk _ a)) *
        (algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {a}) n (Ideal.Quotient.mk _ b)))⁻¹ =
      (((∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (n : 𝓞 K) ∈ v.asIdeal),
          v.normResidueSymbolAtFinitePlace n (Units.mk0 (a : K) (coe_ne_zero_iff.mpr ha))
            (Units.mk0 (b : K) (coe_ne_zero_iff.mpr hb))) *
        ∏ w : InfinitePlace K, w.normResidueSymbol n (Units.mk0 (a : K) (coe_ne_zero_iff.mpr ha))
          (Units.mk0 (b : K) (coe_ne_zero_iff.mpr hb)) : rootsOfUnity n K) : Kˣ) := by
  set A := Units.mk0 (a : K) (coe_ne_zero_iff.mpr ha)
  set B := Units.mk0 (b : K) (coe_ne_zero_iff.mpr hb)
  let φ : rootsOfUnity n K →* K := (Units.coeHom K).comp (rootsOfUnity n K).subtype
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v | (n : 𝓞 K) ∈ v.asIdeal}
  let F (v : HeightOneSpectrum (𝓞 K)) := v.normResidueSymbolAtFinitePlace n A B
  have hF : F.HasFiniteMulSupport := hasFiniteMulSupport_normResidueSymbolAtFinitePlace A B
  have hFS : (S.mulIndicator F).HasFiniteMulSupport :=
    hF.subset (by rw [Set.mulSupport_mulIndicator]; exact Set.inter_subset_right)
  -- Each factor splits into its tame part, trivial above `n`, and its part above `n`.
  have hsplit (v : HeightOneSpectrum (𝓞 K)) : φ (F v) =
      tamePart n a b v * (tamePart n b a v)⁻¹ * φ (S.mulIndicator F v) := by
    by_cases hv : v ∈ S
    · rw [Set.mulIndicator_of_mem hv, tamePart_eq_one_of_natCast_mem hab hv,
        tamePart_eq_one_of_natCast_mem hab.symm hv, inv_one, one_mul, one_mul]
    · rw [Set.mulIndicator_of_notMem hv, map_one, mul_one]
      exact coe_normResidueSymbolAtFinitePlace_of_isCoprime ha hb hab hv
  -- The tame parts multiply to the two power residue symbols.
  have hprod : φ (∏ᶠ v, F v) =
      algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {a}) n (Ideal.Quotient.mk _ b)) *
        (algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {b}) n (Ideal.Quotient.mk _ a)))⁻¹ *
          φ (∏ᶠ v, S.mulIndicator F v) := by
    have hab' : (fun v ↦ tamePart n a b v * (tamePart n b a v)⁻¹).HasFiniteMulSupport :=
      (hasFiniteMulSupport_tamePart a b).mul (hasFiniteMulSupport_tamePart b a).fun_inv
    have hS : (fun v ↦ φ (S.mulIndicator F v)).HasFiniteMulSupport := hFS.comp (map_one φ)
    rw [map_finprod φ hF, map_finprod φ hFS, finprod_congr hsplit, finprod_mul_distrib hab' hS,
      finprod_mul_distrib (hasFiniteMulSupport_tamePart a b)
        (hasFiniteMulSupport_tamePart b a).fun_inv,
      finprod_inv_distrib, finprod_tamePart ha, finprod_tamePart hb]
  have hformula : φ ((∏ᶠ v, F v) * ∏ w : InfinitePlace K, w.normResidueSymbol n A B) = 1 := by
    rw [GlobalNumberFields.finprod_normResidueSymbolAtFinitePlace_mul_prod_eq_one, map_one]
  rw [map_mul, hprod, mul_assoc, ← map_mul] at hformula
  rw [← inv_inv (algebraMap (𝓞 K) K _ * _), mul_inv_rev, inv_inv]
  exact (eq_inv_of_mul_eq_one_right (by rwa [← finprod_mem_def] at hformula)).symm

/-- For `2 < n` every infinite place is complex, so in the power reciprocity law only the finite
places dividing `n` contribute. -/
theorem powerResidueSymbolIdeal_mul_inv_eq_of_two_lt (hn : 2 < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) :
    algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {b}) n (Ideal.Quotient.mk _ a)) *
        (algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {a}) n (Ideal.Quotient.mk _ b)))⁻¹ =
      ((∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (n : 𝓞 K) ∈ v.asIdeal),
          v.normResidueSymbolAtFinitePlace n (Units.mk0 (a : K) (coe_ne_zero_iff.mpr ha))
            (Units.mk0 (b : K) (coe_ne_zero_iff.mpr hb)) : rootsOfUnity n K) : Kˣ) := by
  simp only [powerResidueSymbolIdeal_mul_inv_eq ha hb hab,
    InfinitePlace.normResidueSymbol_eq_one_of_two_lt _ hn, Finset.prod_const_one, mul_one]

end NumberField.RingOfIntegers
