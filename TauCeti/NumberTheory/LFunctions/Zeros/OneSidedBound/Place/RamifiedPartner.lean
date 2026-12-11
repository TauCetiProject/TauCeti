/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Different
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedFrobenius

/-!
# The ramified Frobenius partner of a cyclotomic place

At the prime `d` of the quadratic base `ℚ(√−d)`, the `d ^ n`-th power of the value of `x` at the
cyclotomic place labeled `u` is within `‖√−d‖` of the conjugate of its value at the place labeled
`[−d ^ n] · u`, at every embedding of `ℂ` into an ultrametric normed field in which `‖d‖ < 1`
(`norm_hostEmbedding_pow_sub_conj_ramified_partner_le`). Here `x` may have a denominator prime to
`d`, so the bound applies to the linear forms in products of CM theta functions. The congruence
modulo `√−d` in the ring of integers of the host is an internal step, through the general
`NumberField.norm_pow_sub_complexConj_apply_le_of_mem_ramifiedPrimes`.

The signed partner convention is that of `New.Parameters.norm_pow_sub_conj_partner_le` in
[`New/Derivatives/FormalGroup/ThetaProducts.lean` of lsernau/grh-lean][short-proof], and the
denominator clearing that of `New.Parameters.norm_conj_pow_sub_partner_le` there.
Adapted from Tau Ceti PR #49405 by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/ThetaProducts.lean
-/

public section

open NumberField IsCyclotomicExtension
open scoped ComplexConjugate

namespace TauCeti.OneSidedBound.Parameters

/-- **The ramified partner bound.** For every ring hom `ι` from `ℂ` to an ultrametric normed
field in which `‖d‖ < 1`, and every `x` with `c * x` integral for a natural number `c` prime to
`d`, the `d ^ n`-th power of `ι` of the value of `x` at the place labeled `u` differs from `ι` of
the conjugate of its value at the place labeled `[−d ^ n] · u` by at most `‖ι √−d‖`. The case
`n = 0` is included. -/
theorem norm_hostEmbedding_pow_sub_conj_ramified_partner_le (P : Parameters) (s n : ℕ)
    {F : Type*} [NormedField F] [IsUltrametricDist F] (ι : ℂ →+* F) (hd : ‖(P.d : F)‖ < 1)
    (u : (ZMod (P.q₁ s))ˣ) {x : P.hostField s} {c : ℕ} (hc : P.d.Coprime c)
    (hx : IsIntegral ℤ ((c : P.hostField s) * x)) :
    ‖ι (P.hostEmbedding s u x) ^ (P.d ^ n) -
      ι (conj (P.hostEmbedding s (P.placeOfInt s (-(P.d ^ n : ℕ) : ℤ) * u) x))‖ ≤
      ‖ι (P.baseRoot : ℂ)‖ := by
  let E := P.hostField s
  let a := autEquivPow E (P.irreducible_cyclotomic_baseField s)
  let k := P.d ^ n
  let v := P.placeOfInt s (-(k : ℤ))
  have hζ := P.isPrimitiveRoot_hostRoot s
  have hu : IsUnit (((-(k : ℤ) : ℤ)) : ZMod P.q₀) := by
    push_cast
    exact ((ZMod.isUnit_iff_coprime k P.q₀).mpr
      (((P.coprime_q₁_d s).symm.coprime_dvd_right (P.q₀_dvd_q₁ s)).pow_left n)).neg
  have hσ : (a.symm v).restrictScalars ℚ (P.hostRoot s) = P.hostRoot s ^ (-(k : ℕ) : ℤ) :=
    autEquivPow_symm_apply_eq_zpow (P.irreducible_cyclotomic_baseField s)
      (P.val_placeOfInt_of_isUnit s hu) hζ.pow_eq_one
  have hyint : IsIntegral ℤ ((c : E) * a.symm u x) := by
    simpa only [RingHom.toIntAlgHom_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_mul, map_natCast] using
      hx.map (a.symm u).toRingEquiv.toRingHom.toIntAlgHom
  have ht : algebraMap (𝓞 E) E (algebraMap (𝓞 P.baseField) (𝓞 E) P.baseRootInt) =
      algebraMap P.baseField E P.baseRoot := by
    rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E,
      ← RingOfIntegers.coe_eq_algebraMap, coe_baseRootInt]
  set θ : 𝓞 E := algebraMap (𝓞 P.baseField) (𝓞 E) P.baseRootInt
  have hθ : θ ^ 2 = -(P.d : 𝓞 E) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_neg, map_natCast]
    rw [ht, ← map_pow, P.baseRoot_sq, map_neg, map_natCast]
  have hram : P.d ∈ ramifiedPrimes P.baseField :=
    (mem_ramifiedPrimes_iff_dvd_discr P.prime_d).mpr (by rw [P.discr_baseField]; simp)
  let φ := (P.hostField s).val.toRingHom
  have h := norm_pow_sub_complexConj_apply_le_of_mem_ramifiedPrimes P.finrank_baseField hram
    (P.prime_d.coprime_iff_not_dvd.mp (P.coprime_q₁_d s).symm) hθ hζ
    ((a.symm v).restrictScalars ℚ) n hσ (ι.comp φ) (by simpa only [map_natCast] using hd) hc
    hyint
  have hbase : ι (φ (θ : E)) = ι (P.baseRoot : ℂ) :=
    congrArg ι ((congrArg φ ht).trans (((P.hostField s).val.commutes P.baseRoot).trans
      (IntermediateField.algebraMap_apply _ _)))
  simp only [RingHom.comp_apply, IsCMField.complexEmbedding_complexConj, hbase] at h
  rw [hostEmbedding_apply, hostEmbedding_apply, map_mul, AlgEquiv.mul_apply]
  exact h

end TauCeti.OneSidedBound.Parameters
