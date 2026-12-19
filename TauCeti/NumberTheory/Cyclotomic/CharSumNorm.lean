/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.FieldTheory.Galois.NormCharSum

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The character sum of the `p`-extended cyclotomic number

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

## Main results

* `IsPrimitiveRoot.norm_one_sub_mul_restrictNormalHom_inv_apply`: for `p ∤ f` and a normal
  subfield `L ⊆ M`, `N_{N/L}(1 - ζ) · (σ|_L)⁻¹(N_{M/L}(1 - η)) = N_{M/L}(1 - η)`.
* `TauCeti.charSumNorm_one_sub_of_dvd`: for `p ∣ f`, `S_χ(1 ⊗ N_{N/L}(1 - ζ)) = ξ_{L,χ}`.
* `TauCeti.charSumNorm_one_sub_of_not_dvd`: for `p ∤ f`,
  `S_χ(1 ⊗ N_{N/L}(1 - ζ)) = (1 - χ(σ|_L)⁻¹) ξ_{L,χ}`.
* `TauCeti.charSumNorm_one_sub_of_not_dvd_eq_zero`: for `p ∤ f` and `χ(σ|_L) = 1`, the character
  sum vanishes.
* `TauCeti.span_charSumNorm_one_sub_of_not_dvd`: for `p ∤ f`, `χ(σ|_L) ≠ 1` and `|Gal(L/F)|`
  invertible in the domain `O`, the two character sums span the same `O`-line.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147 (2000), Chapter III, §2.2,
  display (4), and the proof of Theorem 2.3, equation (6).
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

omit [FiniteDimensional F L] in
/-- **The distribution relation for `p ∤ f`, pushed down to a normal subfield.** For
`L ⊆ M = F(μ_f) ⊆ N = F(μ_{fp})` with `L/F` normal, a primitive `fp`-th root of unity `ζ ∈ N`
with `η = ζ ^ p ∈ M`, and the arithmetic Frobenius `σ : η ↦ η ^ p` of `M/F`:
`N_{N/L}(1 - ζ) · (σ|_L)⁻¹(N_{M/L}(1 - η)) = N_{M/L}(1 - η)`. Multiplicatively, for `f > 1`,
`N_{N/L}(1 - ζ) = N_{M/L}(1 - η) ^ (1 - (σ|_L)⁻¹)`. -/
theorem _root_.IsPrimitiveRoot.norm_one_sub_mul_restrictNormalHom_inv_apply
    (hirr : Irreducible (cyclotomic (f * p) F)) (hζ : IsPrimitiveRoot ζ (f * p))
    (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f) {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p) :
    Algebra.norm L (1 - ζ) * (AlgEquiv.restrictNormalHom L σ)⁻¹ (Algebra.norm L (1 - η)) =
      Algebra.norm L (1 - η) := by
  have hcop : p.Coprime f := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hdvd
  have hp' := ZMod.mul_val_inv_modEq_one hcop
  set p' := ((p : ZMod f)⁻¹).val
  -- `σ⁻¹` sends `η` to `η ^ p'`, where `p p' ≡ 1 [MOD f]`.
  have hσ' : σ⁻¹ (1 - η) = 1 - η ^ p' := by
    rw [AlgEquiv.aut_inv, map_sub, map_one, sub_right_inj]
    refine σ.injective ?_
    rw [σ.apply_symm_apply, map_pow, hσ, ← pow_mul,
      pow_eq_pow_of_modEq hp' (IsPrimitiveRoot.of_algebraMap_eq_pow hζ hη).pow_eq_one, pow_one]
  have hrel : Algebra.norm M (1 - ζ) * σ⁻¹ (1 - η) = 1 - η := by
    rw [hσ']
    exact hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd hirr hη hdvd hp'
  -- `restrictNormalHom` is `restrictNormal` bundled as a group homomorphism
  rw [← map_inv]
  simp only [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, AlgEquiv.restrictNormal_norm]
  rw [← Algebra.norm_norm (S := M) (a := 1 - ζ), ← map_mul, hrel]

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
      hζ.norm_one_sub_mul_restrictNormalHom_inv_apply (L := L) hirr hη hdvd hσ
  rw [charSumNorm_def, charSumNorm_def, h, ← charSum_sub_self_inv_apply]
  simp [u, ofMul_div, tmul_sub]

/-- **The character sum at level `fp` vanishes when `χ(σ|_L) = 1`**, for `p ∤ f`: then
`1 - χ(σ|_L)⁻¹ = 0`. -/
theorem charSumNorm_one_sub_of_not_dvd_eq_zero (hirr : Irreducible (cyclotomic (f * p) F))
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

end TauCeti
