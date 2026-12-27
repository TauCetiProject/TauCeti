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
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Valuation.PowSubPow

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
    (Units.map (algebraMap K (v.adicCompletion K) : K →* _) a)
    (Units.map (algebraMap K (v.adicCompletion K) : K →* _) b)
    (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)
  have hneg : (-1 : (v.adicCompletion K)ˣ) =
      Units.map (algebraMap K (v.adicCompletion K) : K →* _) (-1) := by ext; simp
  have hζ : (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ : (v.adicCompletion K)ˣ) =
      Units.map (algebraMap K (v.adicCompletion K) : K →* _) ζ := by ext; simp
  -- The local tame congruence is read on the global elements `ζ` and `c`.
  simp only [v.toAdd_normalizedValuation_unitsMap_algebraMap, hneg, hζ, ← map_zpow, ← map_mul,
    ← map_pow, ← map_inv, ← div_eq_mul_inv, v.natCard_residueField_adicCompletion_eq_absNorm,
    mul_comm ((v.valuation K).ord (a : K)), ← Valuation.tameUnit_def] at h
  have hres := v.restrictRootsOfUnity_normResidueSymbolAtFinitePlace (n := n) a b
  simp only [RingHom.toMonoidHom_eq_coe] at hres
  rw [← Units.val_pow_eq_pow_val, ← v.unitsMap_algebraMap_div_mem_unitFiltration_one_iff, ← h,
    ← hres,
    (restrictRootsOfUnity_injective _ n (algebraMap K (v.adicCompletion K)).injective).eq_iff]
  rw [Units.val_pow_eq_pow_val, map_pow, Valuation.valuation_tameUnit, one_pow]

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
  have hc := (v.valuation K).valuation_tameUnit b a
  have hrv : v.valuation K (algebraMap (𝓞 K) K r) = 1 := by
    rw [← hc] at hr ⊢
    simpa using Valuation.map_add_eq_of_lt_left _ hr
  have hrmem : Ideal.Quotient.mk v.asIdeal r ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, ← v.valuation_eq_one_iff_notMem (K := K)]
  have hμ : algebraMap (𝓞 K) K
      (Ideal.powerResidueSymbol v.asIdeal n (Ideal.Quotient.mk v.asIdeal r)) ^ n = 1 := by
    rw [← map_pow, Ideal.powerResidueSymbol_pow_eq_one hrmem, map_one]
  have h1 := v.valuation_powerResidueSymbol_sub_pow_lt_one hn r
  have h2 := ((v.valuation K).map_zpow_sub_zpow_le hrv hc
    ((Ideal.absNorm v.asIdeal - 1) / n : ℕ)).trans_lt hr
  simp only [zpow_natCast] at h2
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
  have ht : v.valuation K ((b : K) ^ ((Ideal.absNorm v.asIdeal - 1) / n)) = 1 := by simp [hbv]
  have hμt : v.valuation K (((μ : Kˣ) : K) - (b : K) ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1 :=
    by simpa [μ, ← hb] using h1
  have hμ1 : v.valuation K ((μ : Kˣ) : K) = 1 :=
    ((v.valuation K).map_eq_of_sub_lt (hμt.trans_eq ht.symm)).trans ht
  have h2 := ((v.valuation K).map_zpow_sub_zpow_le hμ1 ht
    ((v.valuation K).ord (a : K))).trans_lt hμt
  have hc : (v.valuation K).tameUnit b a = b ^ (v.valuation K).ord (a : K) :=
    (v.valuation K).tameUnit_coe_left ⟨b, (Valuation.mem_unitGroup_iff ..).mpr hbv⟩ a
  rw [(v.normResidueSymbolAtFinitePlace_eq_iff hn a b (μ ^ (v.valuation K).ord (a : K))).mpr]
  · simp [μ]
  · rw [hc, ← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast]
    simpa using h2

end IsDedekindDomain.HeightOneSpectrum
