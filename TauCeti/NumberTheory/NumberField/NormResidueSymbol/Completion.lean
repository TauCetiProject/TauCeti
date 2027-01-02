/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.AdicCompletion
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.SymbolGroup
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Tame

/-!
# The local factors of a class of `K₂` at the finite places

Let `K` be a number field containing the `n`-th roots of unity and let `v` be a finite place of `K`.
The local factor `K₂(K) → μ_n(K)` at `v` (`TauCeti.GlobalNumberFields.normResidueHomAt`), which
sends `{a, b}` to the norm-residue symbol of degree `n`, is determined by the homomorphism
`h_v : K₂(K) → μ(K_v)` given by the full norm-residue map of `K_v`
(`IsDedekindDomain.HeightOneSpectrum.normResidueHomAdicCompletion`): if `K_v` has `w_v` roots of
unity, then the local factor of `x`, read in `K_v`, is `h_v(x) ^ (w_v / n)`.

If `v` does not divide `n`, the local factor is also determined by the tame symbol
`∂_v : K₂(K) → k(v)ˣ`: its residue at `v` is `(∂_v x) ^ (-(N v - 1) / n)`. So it is trivial exactly
when `(∂_v x) ^ ((N v - 1) / n) = 1`.

## Main results

* `TauCeti.GlobalNumberFields.unitsMap_normResidueHomAt_inl`: the local factor as a power of `h_v`.
* `TauCeti.GlobalNumberFields.unitGroupToResidueFieldUnits_normResidueHomAt_inl`: the residue of the
  local factor at a place not dividing `n`.
* `TauCeti.GlobalNumberFields.normResidueHomAt_inl_eq_zero_iff`: the local factor at a place not
  dividing `n` is trivial exactly when a power of the tame symbol is.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Theorem 6.2.4 and Lemma 6.3,
  and Chapter V, 6.8.2. The tame symbol of Lemma III.6.3 is the inverse of the one used here.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.SymbolGroup

namespace TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  (v : HeightOneSpectrum (𝓞 K))

/-- **The local factor of degree `n` is a power of the full norm-residue map.** If `K_v` has `w_v`
roots of unity, the image in `K_v` of the local factor of `x ∈ K₂(K)` at `v` is
`h_v(x) ^ (w_v / n)`. -/
theorem unitsMap_normResidueHomAt_inl (x : SymbolGroup K) :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
        (normResidueHomAt (.inl v) n x).toMul =
      ((v.normResidueHomAdicCompletion K x).toMul : (v.adicCompletion K)ˣ) ^
        (Nat.card (CommGroup.torsion (v.adicCompletion K)ˣ) / n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (v.adicCompletion K) n
  have h := congrArg Subtype.val (restrictRootsOfUnity_normResidueHomAt_inl (n := n) v x)
  rw [← rootsOfUnityPowOfDvd_normResidueHom hζ.dvd_natCard_torsion_units,
    coe_rootsOfUnityPowOfDvd_apply] at h
  rw [normResidueHomAdicCompletion_apply, ← h]
  exact Units.ext (restrictRootsOfUnity_coe_apply _ _).symm

/-- A class with trivial full norm-residue symbol at `v` has trivial local factors at `v` in every
degree. -/
theorem normResidueHomAt_inl_eq_zero_of_normResidueHomAdicCompletion_eq_zero {x : SymbolGroup K}
    (hx : v.normResidueHomAdicCompletion K x = 0) : normResidueHomAt (.inl v) n x = 0 := by
  have h := unitsMap_normResidueHomAt_inl (n := n) v x
  rw [hx, toMul_zero, OneMemClass.coe_one, one_pow,
    map_eq_one_iff (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))
      (Units.map_injective (algebraMap K (v.adicCompletion K)).injective)] at h
  exact Additive.toMul.injective (Subtype.ext h)

/-- **The tame formula for the local factor.** If `v` does not divide `n`, the residue at `v` of the
local factor of `x ∈ K₂(K)` is `(∂_v x) ^ (-(N v - 1) / n)`, where `∂_v` is the tame symbol. -/
theorem unitGroupToResidueFieldUnits_normResidueHomAt_inl (hn : (n : 𝓞 K) ∉ v.asIdeal)
    (x : SymbolGroup K) :
    (v.valuation K).valuationSubring.unitGroupToResidueFieldUnits
        (Subgroup.inclusion (ValuationSubring.rootsOfUnity_le_unitGroup _ n)
          (normResidueHomAt (.inl v) n x).toMul) =
      ((v.valuation K).tameSymbolHom x).toMul ^
        (-(((Ideal.absNorm v.asIdeal - 1) / n : ℕ) : ℤ)) := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    have h := (v.normResidueSymbolAtFinitePlace_eq_iff hn a b _).1 rfl
    rw [normResidueHomAt_symbol, normResidueSymbolAt_inl, toMul_ofMul,
      Valuation.tameSymbolHom_symbol, toMul_ofMul, zpow_neg, ← inv_zpow,
      ← Valuation.tameSymbol_swap, zpow_natCast, Valuation.tameSymbol_def, ← map_pow]
    ext
    rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
      ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
    refine (Valuation.residue_eq_residue_iff_sub_lt_one _).2 ?_
    simpa using h
  | add x y hx hy => simp only [map_add, toMul_add, map_mul, hx, hy, mul_zpow]

/-- If `v` does not divide `n`, the local factor of `x ∈ K₂(K)` at `v` is trivial exactly when the
`(N v - 1) / n`-th power of the tame symbol of `x` at `v` is. -/
theorem normResidueHomAt_inl_eq_zero_iff (hn : (n : 𝓞 K) ∉ v.asIdeal) {x : SymbolGroup K} :
    normResidueHomAt (.inl v) n x = 0 ↔
      ((Ideal.absNorm v.asIdeal - 1) / n) • (v.valuation K).tameSymbolHom x = 0 := by
  rw [← v.normResidueHom_map_algebraMap_eq_zero_iff hn, ← toMul_eq_one, ← toMul_eq_one,
    ← restrictRootsOfUnity_normResidueHomAt_inl,
    map_eq_one_iff _
      (restrictRootsOfUnity_injective _ n (algebraMap K (v.adicCompletion K)).injective)]

end TauCeti.GlobalNumberFields
