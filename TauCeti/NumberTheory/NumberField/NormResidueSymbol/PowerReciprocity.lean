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

/-!
# The general power reciprocity law

Let `K` be a number field containing the `n`-th roots of unity, and let `a, b` be nonzero algebraic
integers of `K` such that `a`, `b` and `n` are pairwise coprime. The power residue symbols
`(a / b)_n` and `(b / a)_n`, read at the principal ideals `(b)` and `(a)`, differ by the
norm-residue symbols at the places above `n` and at the infinite places:

`(a / b)_n * ((b / a)_n)⁻¹ = ∏ v ∣ n∞, (a, b)_v`.

The symbol is `(a, b)_v = Art_v(a)(ⁿ√b) / ⁿ√b`: its first argument acts through arithmetic local
reciprocity. This orientation determines which side carries the inverse. No power residue symbol is
taken at a prime dividing `n`; such primes enter only through the norm-residue symbols.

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

/-- The order at `v` of a nonzero algebraic integer is the multiplicity of `v` in its principal
ideal. -/
private theorem ord_valuation_coe (v : HeightOneSpectrum (𝓞 K)) (ha : a ≠ 0) :
    (v.valuation K).ord (a : K) = multiplicity v.asIdeal (span {a}) := by
  rw [Valuation.ord_def, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,
    WithZero.log_exp, neg_neg]

/-- A prime does not occur in the principal ideal of an element outside it. -/
private theorem multiplicity_span_singleton_eq_zero {v : HeightOneSpectrum (𝓞 K)}
    (ha : a ∉ v.asIdeal) : multiplicity v.asIdeal (span {a}) = 0 :=
  multiplicity_eq_zero_of_not_dvd (dvd_span_singleton.not.mpr ha)

omit [NumberField K] in
/-- A prime containing one of two coprime elements does not contain the other. -/
private theorem notMem_of_isCoprime {x y : 𝓞 K} (h : IsCoprime x y) {v : HeightOneSpectrum (𝓞 K)}
    (hy : y ∈ v.asIdeal) : x ∉ v.asIdeal := fun hx ↦ by
  obtain ⟨r, s, hrs⟩ := h
  exact v.isPrime.ne_top ((eq_top_iff_one _).mpr
    (hrs ▸ add_mem (mul_mem_left _ _ hx) (mul_mem_left _ _ hy)))

variable (n a b) in
/-- The factor `(b / v)_n ^ v(a)` of `(b / a)_n` at the prime `v`, read in `K`. -/
private noncomputable def tamePart (v : HeightOneSpectrum (𝓞 K)) : K :=
  algebraMap (𝓞 K) K (powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk _ b)) ^
    multiplicity v.asIdeal (span {a})

private theorem tamePart_eq_one {v : HeightOneSpectrum (𝓞 K)} (ha : a ∉ v.asIdeal) :
    tamePart n a b v = 1 := by
  rw [tamePart, multiplicity_span_singleton_eq_zero ha, pow_zero]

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
  · have hav := notMem_of_isCoprime hab hbv
    rw [normResidueSymbolAtFinitePlace_swap, InvMemClass.coe_inv, Units.val_inv_eq_inv_val,
      v.coe_normResidueSymbolAtFinitePlace_of_notMem_right hn _ hav rfl, Units.val_mk0,
      ord_valuation_coe v hb, tamePart_eq_one hav, one_mul, zpow_natCast, tamePart]
  · rw [v.coe_normResidueSymbolAtFinitePlace_of_notMem_right hn _ hbv rfl, Units.val_mk0,
      ord_valuation_coe v ha, tamePart_eq_one hbv, inv_one, mul_one, zpow_natCast, tamePart]

/-- **The general power reciprocity law.** Let `K` be a number field containing the `n`-th roots of
unity and let `a, b` be nonzero algebraic integers of `K` with `a`, `b` and `n` pairwise coprime.
Then `(a / b)_n * ((b / a)_n)⁻¹` is the product of the norm-residue symbols
`(a, b)_v = Art_v(a)(ⁿ√b) / ⁿ√b` over the finite places `v` dividing `n` and the infinite places. -/
theorem powerResidueSymbolIdeal_mul_inv_eq (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (han : IsCoprime a (n : 𝓞 K)) (hbn : IsCoprime b (n : 𝓞 K)) :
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
    · rw [Set.mulIndicator_of_mem hv, tamePart_eq_one (notMem_of_isCoprime han hv),
        tamePart_eq_one (notMem_of_isCoprime hbn hv), inv_one, one_mul, one_mul]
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
    (hab : IsCoprime a b) (han : IsCoprime a (n : 𝓞 K)) (hbn : IsCoprime b (n : 𝓞 K)) :
    algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {b}) n (Ideal.Quotient.mk _ a)) *
        (algebraMap (𝓞 K) K (powerResidueSymbolIdeal (span {a}) n (Ideal.Quotient.mk _ b)))⁻¹ =
      ((∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (n : 𝓞 K) ∈ v.asIdeal),
          v.normResidueSymbolAtFinitePlace n (Units.mk0 (a : K) (coe_ne_zero_iff.mpr ha))
            (Units.mk0 (b : K) (coe_ne_zero_iff.mpr hb)) : rootsOfUnity n K) : Kˣ) := by
  simp only [powerResidueSymbolIdeal_mul_inv_eq ha hb hab han hbn,
    InfinitePlace.normResidueSymbol_eq_one_of_two_lt _ hn, Finset.prod_const_one, mul_one]

end NumberField.RingOfIntegers
