/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.FieldTheory.Galois.NormCharSum

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.NumberTheory.Cyclotomic.NormRelation
import TauCeti.RingTheory.IntegralClosure.IsIntegralClosure.Units
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Character sums of the norms of `1 - ζ`

Let `F` be a field, `f ≥ 1`, `p` a prime, `M = F(μ_f) ⊆ N = F(μ_{fp})` with `Φ_{fp}` irreducible
over `F` (for instance `F = ℚ`), `ζ ∈ N` a primitive `fp`-th root of unity and `η = ζ ^ p ∈ M`.
Let `L ⊆ M` be a finite normal extension of `F` and `χ : Gal(L/F) →* Oˣ` a linear character.
This file compares the two character sums of relative norms (`TauCeti.charSumNorm`)

* `S_χ(1 ⊗ N_{N/L}(1 - ζ))`, the character sum of the norm from the larger level `fp`, and
* `ξ_{L,χ} = S_χ(1 ⊗ N_{M/L}(1 - η))`, the cyclotomic generator at level `f`.

For `F = ℚ`, `f` the conductor of an even character `χ` and `L` the field it cuts out, the second
is Rubin's generator of the `χ`-cyclotomic units `C_{L,χ} = O · ξ_{L,χ}`, and the first is the
element of `O ⊗ Lˣ` that represents the twisted class `c_ℚ` of the Euler system of cyclotomic units
under Rubin's restriction–Kummer identification. The comparison is the element form of Rubin's
equation `c_ℚ = ξ_{L,χ} ^ (1 - χ⁻¹(p))`, with the convention `χ(p) = 0` when `p ∣ f`:

* if `p ∣ f`, then `N_{N/M}(1 - ζ) = 1 - η`, so the two character sums agree;
* if `p ∤ f`, then `N_{N/M}(1 - ζ) = (1 - η) / σ⁻¹(1 - η)` for the arithmetic Frobenius
  `σ : η ↦ η ^ p` of `M/F`, and the Euler-factor identity `S_χ(u - φ⁻¹ u) = (1 - χ(φ)⁻¹) S_χ(u)`
  for `φ = σ|_L` gives `S_χ(1 ⊗ N_{N/L}(1 - ζ)) = (1 - χ(φ)⁻¹) ξ_{L,χ}`.

When `χ(φ) ≠ 1` and the order of `Gal(L/F)` is a unit of the domain `O`, the scalar `1 - χ(φ)⁻¹` is
a unit, so the two elements generate the same `O`-submodule; when `χ(φ) = 1` the first one
vanishes. This is the source of the hypothesis `χ(p) ≠ 1` in Kolyvagin's bound.

For a nontrivial `χ` with values in a domain, `ξ_{L,χ}` is moreover a global unit: it lies in the
image of `O ⊗ (𝓞 L)ˣ`. The norm `N_{M/L}(1 - η)` itself need not be a unit (over `F = ℚ`, when
`f = ℓ ^ k` it generates the prime of `L` above `ℓ`), but each `σ ∈ Gal(L/F)` lifts to `M`,
sending `η` to some `η ^ a` with `a` prime to `f`, so the quotient of `σ(N_{M/L}(1 - η))` by
`N_{M/L}(1 - η)` is the norm of the cyclotomic unit `(1 - η ^ a) / (1 - η)`. Since
`∑_δ χ(δ)⁻¹ = 0`, the character sum only sees these quotients. This needs `M/F` normal, which holds
for `M = F(μ_f)`, but not the irreducibility of `Φ_{fp}`.

## Main results

* `TauCeti.charSumNorm_one_sub_of_dvd`: for `p ∣ f`, `S_χ(1 ⊗ N_{N/L}(1 - ζ)) = ξ_{L,χ}`.
* `TauCeti.charSumNorm_one_sub_of_not_dvd`: for `p ∤ f`,
  `S_χ(1 ⊗ N_{N/L}(1 - ζ)) = (1 - χ(σ|_L)⁻¹) ξ_{L,χ}`.
* `TauCeti.charSumNorm_one_sub_eq_zero_of_not_dvd`: for `p ∤ f` and `χ(σ|_L) = 1`, the character
  sum vanishes.
* `TauCeti.span_charSumNorm_one_sub_of_not_dvd`: for `p ∤ f`, `χ(σ|_L) ≠ 1` and `|Gal(L/F)|`
  invertible in the domain `O`, the two character sums span the same `O`-line.
* `TauCeti.charSumNorm_one_sub_mem_range_baseChange`: for nontrivial `χ` with values in a domain,
  `ξ_{L,χ}` lies in the image of `O ⊗ (𝓞 L)ˣ`, the global units.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147 (2000), Chapter III, §2.2,
  display (4), §2.4, Definition 2.2, and the proof of Theorem 2.3, equation (6).
-/

public section

open Polynomial Representation TensorProduct

namespace TauCeti

variable {O F L M N : Type*} [CommRing O] [Field F] [Field L] [Field M] [Field N]
  [Algebra F L] [Algebra F M] [Algebra F N] [Algebra L M] [Algebra L N] [Algebra M N]
  [IsScalarTower F M N] [IsScalarTower L M N] [FiniteDimensional F L]
  {f p : ℕ} [NeZero f] [IsCyclotomicExtension {f} F M] [IsCyclotomicExtension {f * p} F N]
  (χ : (L ≃ₐ[F] L) →* Oˣ) {ζ : N} {η : M} {z : Nˣ} {w : Mˣ}

/-- **The character sum at level `fp` when `p ∣ f`.** For `M = F(μ_f) ⊆ N = F(μ_{fp})`, a
primitive `fp`-th root of unity `ζ ∈ N` with `η = ζ ^ p ∈ M`, and units `z = 1 - ζ`, `w = 1 - η`:
`S_χ(1 ⊗ N_{N/L}(z)) = S_χ(1 ⊗ N_{M/L}(w))`. This is the element form of `c_ℚ = ξ_{L,χ}` when
the conductor `f` is divisible by `p`. -/
theorem charSumNorm_one_sub_of_dvd (hirr : Irreducible (cyclotomic (f * p) F))
    (hζ : IsPrimitiveRoot ζ (f * p)) (hη : algebraMap M N η = ζ ^ p) (hdvd : p ∣ f)
    (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η) :
    charSumNorm χ z = charSumNorm χ w := by
  have h : Units.map (Algebra.norm L : N →* L) z = Units.map (Algebra.norm L : M →* L) w :=
    Units.ext <| by
      simp only [Units.coe_map, hz, hw]
      rw [← Algebra.norm_norm (S := M), hζ.norm_one_sub_of_dvd hirr hη hdvd]
  rw [charSumNorm_def, charSumNorm_def, h]

section Frobenius

variable [IsScalarTower F L M] [Normal F L] [Fact p.Prime]

/-- **The character sum at level `fp` when `p ∤ f`.** For `M = F(μ_f) ⊆ N = F(μ_{fp})`, a
primitive `fp`-th root of unity `ζ ∈ N` with `η = ζ ^ p ∈ M`, units `z = 1 - ζ`, `w = 1 - η`, and
the arithmetic Frobenius `σ : η ↦ η ^ p` of `M/F`:
`S_χ(1 ⊗ N_{N/L}(z)) = (1 - χ(σ|_L)⁻¹) S_χ(1 ⊗ N_{M/L}(w))`. This is the element form of
Rubin's `c_ℚ = ξ_{L,χ} ^ (1 - χ⁻¹(p))`. -/
theorem charSumNorm_one_sub_of_not_dvd (hirr : Irreducible (cyclotomic (f * p) F))
    (hζ : IsPrimitiveRoot ζ (f * p)) (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f)
    {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p) (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η) :
    charSumNorm χ z =
      (1 - (((χ (AlgEquiv.restrictNormalHom L σ))⁻¹ : Oˣ) : O)) • charSumNorm χ w := by
  set φ := AlgEquiv.restrictNormalHom L σ
  set u := Units.map (Algebra.norm L : M →* L) w
  have h : Units.map (Algebra.norm L : N →* L) z = u / φ⁻¹ • u := by
    refine eq_div_of_mul_eq' (Units.ext ?_)
    simpa [u, AlgEquiv.smul_units_def, hz, hw] using
      hζ.norm_one_sub_mul_restrictNormalHom_inv_apply (K := L) hirr hη hdvd hσ
  rw [charSumNorm_def, charSumNorm_def, h, ← charSum_sub_self_inv_apply]
  simp [u, ofMul_div, tmul_sub]

/-- **The character sum at level `fp` vanishes when `χ(σ|_L) = 1`**, for `p ∤ f`: then
`1 - χ(σ|_L)⁻¹ = 0`. -/
theorem charSumNorm_one_sub_eq_zero_of_not_dvd (hirr : Irreducible (cyclotomic (f * p) F))
    (hζ : IsPrimitiveRoot ζ (f * p)) (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f)
    {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p) (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η)
    (hχσ : χ (AlgEquiv.restrictNormalHom L σ) = 1) :
    charSumNorm χ z = 0 := by
  simp [charSumNorm_one_sub_of_not_dvd χ hirr hζ hη hdvd hσ hz hw, hχσ]

/-- **The character sums at levels `fp` and `f` span the same line** when `p ∤ f`,
`χ(σ|_L) ≠ 1` and the order of `Gal(L/F)` is a unit of the domain `O`: the scalar
`1 - χ(σ|_L)⁻¹` is then a unit. This is the element form of Rubin's statement that `c_ℚ`
generates `C_{L,χ} = O · ξ_{L,χ}` when `χ(p) ≠ 1`. -/
theorem span_charSumNorm_one_sub_of_not_dvd [IsDomain O]
    (hirr : Irreducible (cyclotomic (f * p) F)) (hζ : IsPrimitiveRoot ζ (f * p))
    (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f) {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p)
    (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η)
    (hχσ : χ (AlgEquiv.restrictNormalHom L σ) ≠ 1) (hG : IsUnit (Nat.card (L ≃ₐ[F] L) : O)) :
    Submodule.span O {charSumNorm χ z} = Submodule.span O {charSumNorm χ w} := by
  rw [charSumNorm_one_sub_of_not_dvd χ hirr hζ hη hdvd hσ hz hw]
  refine Submodule.span_singleton_smul_eq (isUnit_one_sub_of_pow_eq_one ?_ ?_ hG) _
  · rw [← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow, pow_card_eq_one', map_one,
      Units.val_one]
  · rwa [Ne, Units.val_eq_one, inv_eq_one]

end Frobenius

section Unit

open NumberField

variable [IsScalarTower F L M] [Normal F M]

/-- **`ξ_{L,χ}` is a global unit.** For a nontrivial character `χ` of `Gal(L/F)` with values in a
domain `O`, a primitive `n`-th root of unity `η` in a normal extension `M` of `F` containing `L`,
and the unit `w = 1 - η`, the character sum `ξ_{L,χ} = S_χ(1 ⊗ N_{M/L}(w))` lies in the image of
`O ⊗ (𝓞 L)ˣ → O ⊗ Lˣ`. This map is injective
(`IsIntegrallyClosedIn.baseChange_unitsMap_algebraMap_injective`), so `ξ_{L,χ}` comes from a unique
element of `O ⊗ (𝓞 L)ˣ`.

The norm `N_{M/L}(1 - η)` itself need not be a unit, for instance over `F = ℚ` when `n` is a prime
power, but the quotient of a conjugate `σ(N_{M/L}(1 - η))` by `N_{M/L}(1 - η)` itself is the norm
of a cyclotomic quotient `(1 - η ^ a) / (1 - η)` with `a` prime to `n`, which is a unit. The
trivial character is excluded: for `F = L = ℚ`, `M = ℚ(μ₅)`, `O = ℤ` and `χ = 1` the element is
`1 ⊗ 5`, which is not in the image of `ℤ ⊗ {±1}`. -/
theorem charSumNorm_one_sub_mem_range_baseChange [IsDomain O] (hχ : χ ≠ 1) {n : ℕ} [NeZero n]
    (hη : IsPrimitiveRoot η n) (hw : (w : M) = 1 - η) :
    charSumNorm χ w ∈ LinearMap.range
      ((Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L)).toAdditive.toIntLinearMap.baseChange O) := by
  refine charSumNorm_mem_range_baseChange χ hχ _ fun σ ↦ ?_
  set τ := σ.liftNormal M
  -- `σ(N w) / N w = N(τ w / w)` for the lift `τ` of `σ` to `M`
  have h : σ • Units.map (Algebra.norm L) w / Units.map (Algebra.norm L) w =
      Units.map (Algebra.norm L) (τ • w / w) := by
    rw [_root_.map_div]
    congr 1
    ext
    simpa only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass,
      Algebra.coe_normUnits] using congrArg Units.val (σ.normUnits_liftNormal_smul w).symm
  have hτ : τ η ^ n = 1 := by rw [← map_pow, hη.pow_eq_one, map_one]
  rw [h, IsIntegralClosure.mem_range_unitsMap_algebraMap_iff ℤ, ← map_inv, inv_div]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_div_eq_div_val,
    AlgEquiv.smul_units_def, hw, map_sub, map_one]
  exact ⟨Algebra.isIntegral_norm L (hη.isIntegral_one_sub_div_one_sub hτ),
    Algebra.isIntegral_norm L
      ((hη.map_of_injective τ.injective).isIntegral_one_sub_div_one_sub hη.pow_eq_one)⟩

end Unit

end TauCeti
