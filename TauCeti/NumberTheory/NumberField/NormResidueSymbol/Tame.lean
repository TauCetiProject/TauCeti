/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The norm-residue symbol at a place not dividing `n`

Let `K` be a number field containing the `n`-th roots of unity and let `v` be a finite place of `K`
not dividing `n`. The norm-residue symbol `(a, b)_v = Art_v(a)(ⁿ√b) / ⁿ√b` of two elements of `Kˣ`
is then tame: it depends only on the residue class at `v` of the tame unit
`c = (-1) ^ (v(b) v(a)) * b ^ v(a) * a ^ (-v(b))`, through the power residue symbol of `K`.

The local tame congruence, `TauCeti.normResidueSymbol_eq_iff_mul_inv_pow_mem_unitFiltration_one`,
holds in the completion `K_v`. Here it is read in `K`, as a congruence between global elements for
the `v`-adic valuation of `K`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.normResidueSymbolAtFinitePlace_eq_iff`: `(a, b)_v` is the
  unique `n`-th root of unity of `K` congruent to `c ^ ((N v - 1) / n)` modulo `v`.
* `IsDedekindDomain.HeightOneSpectrum.coe_normResidueSymbolAtFinitePlace_eq_powerResidueSymbol`:
  `(a, b)_v = (r / v)_n` for every algebraic integer `r` congruent to `c` modulo `v`.
* `IsDedekindDomain.HeightOneSpectrum.coe_normResidueSymbolAtFinitePlace_of_notMem_right`:
  `(a, b)_v = (b / v)_n ^ v(a)` when `b` is an algebraic integer outside `v`.

## References

* Parvati Shastri, *Reciprocity Laws: Artin–Hilbert*, §6, p. 180.
* J. S. Milne, *Class Field Theory*, Chapter III, Theorem 4.4 and Remark 4.5.
-/

public section

open IsDedekindDomain NumberField TauCeti ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  (v : HeightOneSpectrum (𝓞 K))

/-- For a `v`-adic unit `t`, the image of `s / t` in `K_v` is a principal unit exactly when `s` and
`t` are congruent modulo the maximal ideal. -/
private theorem unitsMap_div_mem_unitFiltration_one_iff {s t : Kˣ}
    (ht : v.valuation K (t : K) = 1) :
    Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (s / t) ∈
        unitFiltration (v.adicCompletion K) 1 ↔ v.valuation K ((s : K) - t) < 1 := by
  have hval (x : K) : Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
      Algebra.algebraMap_self_apply]
  have hst : v.valuation K ((s / t : K) - 1) = v.valuation K ((s : K) - t) := by
    rw [div_sub_one t.ne_zero, map_div₀, ht, div_one]
  rw [v.mem_unitFiltration_adicCompletion_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub, hval, hval,
    Nat.cast_one, ← lt_one_iff_le_exp_neg_one, Units.val_div_eq_div_val, hst, map_div₀, ht,
    div_one, and_iff_right_iff_imp]
  intro h
  rw [← ht] at h ⊢
  simpa using Valuation.map_add_eq_of_lt_left _ h

/-- The normalized valuation of the image of `a` in `K_v` is the order of `a` at `v`. -/
private theorem toAdd_normalizedValuation_unitsMap (a : Kˣ) :
    (normalizedValuation (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)).toAdd =
        (v.valuation K).ord (a : K) := by
  rw [Valuation.ord_def, ← WithZero.log_inv, ← v.coe_normalizedValuation_unitsMap_algebraMap a]
  exact (WithZero.log_exp _).symm

/-- The tame unit of two elements of `Kˣ` is a `v`-adic unit. -/
private theorem valuation_tameUnit (a b : Kˣ) :
    v.valuation K ((v.valuation K).tameUnit b a : K) = 1 :=
  (Valuation.mem_unitGroup_iff ..).mp ((v.valuation K).tameUnit_mem_unitGroup b a)

/-- **The tame congruence at a finite place.** Let `v` be a finite place not dividing `n`, and let
`c = (-1) ^ (v(b) v(a)) * b ^ v(a) * a ^ (-v(b))` be the tame unit `Valuation.tameUnit` of `b` and
`a`. The norm-residue symbol `(a, b)_v` is the unique `n`-th root of unity of `K` congruent to
`c ^ ((N v - 1) / n)` modulo `v`. -/
theorem normResidueSymbolAtFinitePlace_eq_iff (hn : (n : 𝓞 K) ∉ v.asIdeal) (a b : Kˣ)
    (ζ : rootsOfUnity n K) :
    v.normResidueSymbolAtFinitePlace n a b = ζ ↔
      v.valuation K (((ζ : Kˣ) : K) -
        ((v.valuation K).tameUnit b a : K) ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1 := by
  have hp : ¬ ringChar 𝓀[v.adicCompletion K] ∣ n :=
    fun h ↦ hn (v.ringChar_residueField_adicCompletion_dvd_iff.mp h)
  have h := normResidueSymbol_eq_iff_mul_inv_pow_mem_unitFiltration_one hp
    (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)
    (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom b)
    (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)
  have hneg : (-1 : (v.adicCompletion K)ˣ) =
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (-1) := by ext; simp
  have hζ : (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ : (v.adicCompletion K)ˣ) =
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom ζ := by ext; simp
  -- The local tame congruence is read on the global elements `ζ` and `c`.
  simp only [toAdd_normalizedValuation_unitsMap, hneg, hζ, ← map_zpow, ← map_mul, ← map_pow,
    ← map_inv, ← div_eq_mul_inv, v.natCard_residueField_adicCompletion_eq_absNorm,
    mul_comm ((v.valuation K).ord (a : K)), ← Valuation.tameUnit_def] at h
  rw [← Units.val_pow_eq_pow_val, ← unitsMap_div_mem_unitFiltration_one_iff v, ← h,
    ← v.restrictRootsOfUnity_normResidueSymbolAtFinitePlace,
    (restrictRootsOfUnity_injective _ n (algebraMap K (v.adicCompletion K)).injective).eq_iff]
  rw [Units.val_pow_eq_pow_val, map_pow, valuation_tameUnit, one_pow]

/-- Congruence modulo `v` to a `v`-adic unit is preserved by integral powers. -/
private theorem valuation_zpow_sub_zpow_lt_one {s t : Kˣ} (ht : v.valuation K (t : K) = 1)
    (h : v.valuation K ((s : K) - t) < 1) (k : ℤ) :
    v.valuation K (((s ^ k : Kˣ) : K) - (t ^ k : Kˣ)) < 1 := by
  rw [← unitsMap_div_mem_unitFiltration_one_iff v ht] at h
  rw [← unitsMap_div_mem_unitFiltration_one_iff v (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ht,
    one_zpow]), ← div_zpow, map_zpow]
  exact zpow_mem h k

/-- The power residue symbol at a place not dividing `n` is congruent to a power. -/
private theorem valuation_powerResidueSymbol_sub_pow_lt_one (hn : (n : 𝓞 K) ∉ v.asIdeal) (r : 𝓞 K) :
    v.valuation K (algebraMap (𝓞 K) K
      (Ideal.powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk v.asIdeal r)) -
        algebraMap (𝓞 K) K r ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1 := by
  have hcop : (Ideal.absNorm v.asIdeal).Coprime n :=
    Ideal.absNorm_coprime_of_isCoprime_span_natCast
      (Ideal.isCoprime_iff_sup_eq.mpr (v.isMaximal.out.2 _ (left_lt_sup.mpr fun h ↦
        hn (h (Ideal.mem_span_singleton_self _)))))
  rw [← map_pow, ← map_sub, v.valuation_lt_one_iff_mem, ← Ideal.Quotient.eq, map_pow,
    Ideal.mk_powerResidueSymbol hcop]

/-- **The degree-`n` tame formula at a finite place.** Let `v` be a finite place not dividing `n`,
and let `c = (-1) ^ (v(b) v(a)) * b ^ v(a) * a ^ (-v(b))` be the tame unit `Valuation.tameUnit` of
`b` and `a`. If the algebraic integer `r` is congruent to `c` modulo `v`, then the norm-residue
symbol `(a, b)_v` is the power residue symbol `(r / v)_n`. -/
theorem coe_normResidueSymbolAtFinitePlace_eq_powerResidueSymbol (hn : (n : 𝓞 K) ∉ v.asIdeal)
    (a b : Kˣ) {r : 𝓞 K}
    (hr : v.valuation K (algebraMap (𝓞 K) K r - (v.valuation K).tameUnit b a) < 1) :
    ((v.normResidueSymbolAtFinitePlace n a b : Kˣ) : K) = algebraMap (𝓞 K) K
      (Ideal.powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk v.asIdeal r)) := by
  have hc := v.valuation_tameUnit a b
  have hrv : v.valuation K (algebraMap (𝓞 K) K r) = 1 := by
    rw [← hc] at hr ⊢
    simpa using Valuation.map_add_eq_of_lt_left _ hr
  have hr0 : algebraMap (𝓞 K) K r ≠ 0 := fun h ↦ by simp [h] at hrv
  have hrmem : Ideal.Quotient.mk v.asIdeal r ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, ← v.valuation_eq_one_iff_notMem (K := K)]
  have hμ : algebraMap (𝓞 K) K
      (Ideal.powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk v.asIdeal r)) ^ n = 1 := by
    rw [← map_pow, Ideal.powerResidueSymbol_pow_eq_one hrmem, map_one]
  have h1 := v.valuation_powerResidueSymbol_sub_pow_lt_one hn r
  have h2 := v.valuation_zpow_sub_zpow_lt_one (s := Units.mk0 _ hr0) hc hr
    (((Ideal.absNorm v.asIdeal - 1) / n : ℕ) : ℤ)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h2
  rw [(v.normResidueSymbolAtFinitePlace_eq_iff hn a b (rootsOfUnity.mkOfPowEq _ hμ)).mpr
    (by simpa using Valuation.map_add_lt _ h1 h2), rootsOfUnity.coe_mkOfPowEq]

/-- **The tame formula with a unit radical.** Let `v` be a finite place not dividing `n` and let `b`
be an algebraic integer outside `v`. Then `(a, b)_v = (b / v)_n ^ v(a)` for every `a ∈ Kˣ`, where
`v(a)` is the order of `a` at `v`. In particular `(π, b)_v = (b / v)_n` when `v(π) = 1`. -/
theorem coe_normResidueSymbolAtFinitePlace_of_notMem_right (hn : (n : 𝓞 K) ∉ v.asIdeal)
    (a : Kˣ) {b : Kˣ} {x : 𝓞 K} (hx : x ∉ v.asIdeal) (hb : algebraMap (𝓞 K) K x = b) :
    ((v.normResidueSymbolAtFinitePlace n a b : Kˣ) : K) = algebraMap (𝓞 K) K
      (Ideal.powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk v.asIdeal x)) ^
        (v.valuation K).ord (a : K) := by
  have hbv : v.valuation K (b : K) = 1 := by rwa [← hb, v.valuation_eq_one_iff_notMem]
  have hμ : algebraMap (𝓞 K) K
      (Ideal.powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk v.asIdeal x)) ^ n = 1 := by
    rw [← map_pow, Ideal.powerResidueSymbol_pow_eq_one
      (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]), map_one]
  set μ := rootsOfUnity.mkOfPowEq _ hμ
  have h1 := v.valuation_powerResidueSymbol_sub_pow_lt_one hn x
  have h2 := v.valuation_zpow_sub_zpow_lt_one (s := (μ : Kˣ))
    (t := b ^ ((Ideal.absNorm v.asIdeal - 1) / n)) (by simp [hbv])
    (by simpa [μ, ← hb] using h1) ((v.valuation K).ord (a : K))
  have hc : (v.valuation K).tameUnit b a = b ^ (v.valuation K).ord (a : K) := by
    simp [Valuation.tameUnit_def, Valuation.ord_def, hbv]
  rw [(v.normResidueSymbolAtFinitePlace_eq_iff hn a b (μ ^ (v.valuation K).ord (a : K))).mpr]
  · simp [μ]
  · rw [hc, ← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast]
    simpa using h2

end IsDedekindDomain.HeightOneSpectrum
