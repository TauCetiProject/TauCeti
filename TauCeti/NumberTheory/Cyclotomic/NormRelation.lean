/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Norm relations for relative norms of `1 - ζ`

Let `K ⊆ M = F(μ_n) ⊆ N = F(μ_{nℓ})` be fields over a base field `F` over which `Φ_{nℓ}` is
irreducible (for instance `F = ℚ`), let `ζ ∈ N` be a primitive `nℓ`-th root of unity and `η ∈ M`
with `η = ζ ^ ℓ`. Let `L` be any intermediate field of `N / K`. This file computes the norm to `K`
of `N_{N/L}(1 - ζ)` in terms of `N_{M/K}(1 - η)`:

* if `ℓ ∣ n`, then `N_{L/K}(N_{N/L}(1 - ζ)) = N_{M/K}(1 - η)`;
* if `ℓ` is a prime not dividing `n` and `K = F(μ_m)` with `m ∣ n`, then
  `N_{L/K}(N_{N/L}(1 - ζ)) * σ_ℓ⁻¹(N_{M/K}(1 - η)) = N_{M/K}(1 - η)`, where `σ_ℓ ∈ Gal(K/F)` is the
  arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ`. Multiplicatively, for `n > 1`,
  `N_{L/K}(N_{N/L}(1 - ζ)) = N_{M/K}(1 - η) ^ (1 - σ_ℓ⁻¹)`.

For a prime `p`, take `n = m * p`, so that `M = F(μ_{mp})` and `N = F(μ_{mℓp})`, and let
`L = F(μ_{mℓ})`. Then `c_m = N_{F(μ_{mp})/F(μ_m)}(1 - ζ_{mp})` and
`c_{mℓ} = N_{F(μ_{mℓp})/F(μ_{mℓ})}(1 - ζ_{mℓp})` are Rubin's `p`-extended cyclotomic numbers, and
the two relations read `N_{L/K}(c_{mℓ}) = c_m` for `ℓ ∣ mp` and
`N_{L/K}(c_{mℓ}) = c_m ^ (1 - σ_ℓ⁻¹)` for a prime `ℓ ∤ mp`. These are the norm relations of the
Euler system of cyclotomic units, with Euler polynomial `1 - X` at every prime `ℓ ≠ p`; for
`ℓ = p` the first relation is the norm compatibility `N_{F(μ_{mp})/F(μ_m)}(c_{mp}) = c_m` in the
`p`-direction. Unlike the relations for `1 - ζ_n` itself, they have no exception at conductor `1`.

## Main results

* `IsPrimitiveRoot.sub_one_norm_eq_one_of_not_isPrimePow`: the norm of `ζ - 1` at non-prime-power
  orders, for an irreducible cyclotomic polynomial.
* `IsPrimitiveRoot.norm_norm_one_sub_of_dvd`: the relation when `ℓ ∣ n`.
* `IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply`: the relation for a prime
  `ℓ ∤ n`, with the inverse arithmetic Frobenius given by `IsCyclotomicExtension.autEquivPow`.
* `IsPrimitiveRoot.norm_norm_one_sub_eq_div_autEquivPow_symm_inv_apply`: the same relation as a
  quotient, for `n > 1`.
* `IsPrimitiveRoot.norm_one_sub_mul_restrictNormalHom_inv_apply`: for a prime `ℓ ∤ n` and a
  normal subfield `K ⊆ M`, `N_{N/K}(1 - ζ) * (σ|_K)⁻¹(N_{M/K}(1 - η)) = N_{M/K}(1 - η)`, where
  `σ : η ↦ η ^ ℓ` is any arithmetic Frobenius of `M/F`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Chapter III, §2.1 and Remark 2.1.
* The norm-one result follows the target `New.Parameters.norm_zeta_sub_one_eq_one` in
  `lsernau/grh-lean`, `New/Derivatives/Field/WeilData.lean` at `72fead1`, and uses Mathlib's
  `IsPrimitiveRoot.sub_one_norm_eq_eval_cyclotomic`.
-/

public section

open Polynomial

namespace IsPrimitiveRoot

/-- If `Φₙ` is irreducible over the base and `n > 1` is not a prime power, the difference
between a primitive `n`-th root and `1` has relative norm `1`. -/
theorem sub_one_norm_eq_one_of_not_isPrimePow {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (hirr : Irreducible (cyclotomic n K)) (hn : 1 < n) (hpow : ¬ IsPrimePow n) :
    Algebra.norm K (ζ - 1) = 1 := by
  have hgt : 2 < n := by
    by_contra! hn'
    have he : n = 2 := by omega
    exact hpow (he ▸ Nat.prime_two.isPrimePow)
  have : NeZero n := NeZero.of_gt hn
  have hΦ : (cyclotomic n ℤ).eval 1 = 1 := by
    exact Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by omega) hpow
  let L := IntermediateField.adjoin K {ζ}
  let z : L := IntermediateField.AdjoinSimple.gen K ζ
  have hzMap : algebraMap L E z = ζ := IntermediateField.AdjoinSimple.coe_gen K ζ
  have hz : IsPrimitiveRoot z n := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap L E) _ (algebraMap L E).injective
    rwa [hzMap]
  have : IsCyclotomicExtension {n} K L := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have hnorm : Algebra.norm K (z - 1) = 1 := by
    rw [hz.sub_one_norm_eq_eval_cyclotomic hgt hirr, hΦ, Int.cast_one]
  have hsub : algebraMap L E (z - 1) = ζ - 1 := by rw [map_sub, hzMap, map_one]
  rw [← hsub, ← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow, hnorm, one_pow]

variable {F M N : Type*} [Field F] [Field M] [CommRing N] [IsDomain N] [Algebra F M] [Algebra F N]
  [Algebra M N] [IsScalarTower F M N] {n ℓ : ℕ} [NeZero n] [IsCyclotomicExtension {n} F M]
  [IsCyclotomicExtension {n * ℓ} F N]
  {K L : Type*} [Field K] [Field L] [Algebra K M] [Algebra K N] [Algebra K L] [Algebra L N]
  [IsScalarTower K M N] [IsScalarTower K L N] {ζ : N} {η : M}

/-- **The norm relation when `ℓ ∣ n`.** For `K ⊆ M = F(μ_n) ⊆ N = F(μ_{nℓ})`, an intermediate
field `L` of `N / K`, a primitive `nℓ`-th root of unity `ζ ∈ N` and `η = ζ ^ ℓ`:
`N_{L/K}(N_{N/L}(1 - ζ)) = N_{M/K}(1 - η)`. -/
theorem norm_norm_one_sub_of_dvd (hirr : Irreducible (cyclotomic (n * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (n * ℓ)) (hη : algebraMap M N η = ζ ^ ℓ) (hdvd : ℓ ∣ n) :
    Algebra.norm K (Algebra.norm L (1 - ζ)) = Algebra.norm K (1 - η) := by
  rw [Algebra.norm_norm, ← Algebra.norm_norm (S := M), hζ.norm_one_sub_of_dvd hirr hη hdvd]

section Prime

variable [hℓ : Fact ℓ.Prime] {m : ℕ} [NeZero m]

variable [Algebra F K] [IsScalarTower F K M] [IsCyclotomicExtension {m} F K]

/-- **The norm relation for a prime `ℓ ∤ n`, with the arithmetic Frobenius.** For
`K = F(μ_m) ⊆ M = F(μ_n) ⊆ N = F(μ_{nℓ})` with `m ∣ n`, an intermediate field `L` of `N / K`, a
primitive `nℓ`-th root of unity `ζ ∈ N` and `η = ζ ^ ℓ`:
`N_{L/K}(N_{N/L}(1 - ζ)) * σ_ℓ⁻¹(N_{M/K}(1 - η)) = N_{M/K}(1 - η)`, where `σ_ℓ ∈ Gal(K/F)` is the
arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ`, whose inverse is the image of `ℓ⁻¹ ∈ (ZMod m)ˣ` under
`(IsCyclotomicExtension.autEquivPow K h).symm`. Multiplicatively, for `n > 1`,
`N_{L/K}(N_{N/L}(1 - ζ)) = N_{M/K}(1 - η) ^ (1 - σ_ℓ⁻¹)`; see
`IsPrimitiveRoot.norm_norm_one_sub_eq_div_autEquivPow_symm_inv_apply`. -/
theorem norm_norm_one_sub_mul_autEquivPow_symm_inv_apply
    (hirr : Irreducible (cyclotomic (n * ℓ) F)) (hζ : IsPrimitiveRoot ζ (n * ℓ))
    (hη : algebraMap M N η = ζ ^ ℓ) (h : Irreducible (cyclotomic m F)) (hmn : m ∣ n)
    (hcop : ℓ.Coprime n) :
    Algebra.norm K (Algebra.norm L (1 - ζ)) *
        (IsCyclotomicExtension.autEquivPow K h).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right hmn))⁻¹ (Algebra.norm K (1 - η)) =
      Algebra.norm K (1 - η) := by
  have := IsCyclotomicExtension.neZero' (n * ℓ) F N
  have hM : Irreducible (cyclotomic n F) :=
    TauCeti.irreducible_cyclotomic_of_dvd hirr (dvd_mul_right n ℓ)
  -- The inverse Frobenius `σ` of `M` restricts to that of `K`, and the norm `N_{M/K}` commutes
  -- with this pair.
  set σ := (IsCyclotomicExtension.autEquivPow M hM).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
  set τ := (IsCyclotomicExtension.autEquivPow K h).symm
    (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right hmn))⁻¹
  have he :
      (algebraMap K M).comp τ.toRingEquiv = (σ.toRingEquiv : M →+* M).comp (algebraMap K M) :=
    RingHom.ext fun x ↦ by
      have := IsCyclotomicExtension.algebraMap_autEquivPow_symm_unitsMap_apply (L := M) h hM hmn
        (ZMod.unitOfCoprime ℓ hcop)⁻¹ x
      rw [map_inv, ZMod.unitsMap_unitOfCoprime] at this
      simpa [τ, σ] using this
  have hσ : τ (Algebra.norm K (1 - η)) = Algebra.norm K (σ (1 - η)) := by
    conv_lhs => rw [Algebra.norm_eq_of_equiv_equiv τ.toRingEquiv σ.toRingEquiv he]
    simp
  rw [Algebra.norm_norm (R := K) (S := L), ← Algebra.norm_norm (R := K) (S := M) (a := 1 - ζ), hσ,
    ← map_mul, hζ.norm_one_sub_mul_autEquivPow_symm_inv_apply hirr hη hM hcop]

/-- **The norm relation for a prime `ℓ ∤ n`, as a quotient.** For `n > 1`, in the setting of
`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply`,
`N_{L/K}(N_{N/L}(1 - ζ)) = N_{M/K}(1 - η) / σ_ℓ⁻¹(N_{M/K}(1 - η))`. -/
theorem norm_norm_one_sub_eq_div_autEquivPow_symm_inv_apply
    (hirr : Irreducible (cyclotomic (n * ℓ) F)) (hζ : IsPrimitiveRoot ζ (n * ℓ))
    (hη : algebraMap M N η = ζ ^ ℓ) (h : Irreducible (cyclotomic m F)) (hmn : m ∣ n)
    (hcop : ℓ.Coprime n) (hn : 1 < n) :
    Algebra.norm K (Algebra.norm L (1 - ζ)) =
      Algebra.norm K (1 - η) /
        (IsCyclotomicExtension.autEquivPow K h).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right hmn))⁻¹ (Algebra.norm K (1 - η)) := by
  have := IsCyclotomicExtension.finiteDimensional {n} F M
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have hne : Algebra.norm K (1 - η) ≠ 0 := Algebra.norm_ne_zero_iff.2
    (sub_ne_zero.2 ((IsPrimitiveRoot.of_algebraMap_eq_pow hζ hη).ne_one hn).symm)
  exact eq_div_of_mul_eq (by simpa using hne)
    (hζ.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply hirr hη h hmn hcop)

end Prime

section Normal

variable [Fact ℓ.Prime] [Algebra F K] [IsScalarTower F K M] [Normal F K]

/-- **The distribution relation for a prime `ℓ ∤ n`, pushed down to a normal subfield.** For
`K ⊆ M = F(μ_n) ⊆ N = F(μ_{nℓ})` with `K/F` normal, a primitive `nℓ`-th root of unity `ζ ∈ N`
with `η = ζ ^ ℓ ∈ M`, and the arithmetic Frobenius `σ : η ↦ η ^ ℓ` of `M/F`:
`N_{N/K}(1 - ζ) * (σ|_K)⁻¹(N_{M/K}(1 - η)) = N_{M/K}(1 - η)`. Multiplicatively, for `n > 1`,
`N_{N/K}(1 - ζ) = N_{M/K}(1 - η) ^ (1 - (σ|_K)⁻¹)`. -/
theorem norm_one_sub_mul_restrictNormalHom_inv_apply
    (hirr : Irreducible (cyclotomic (n * ℓ) F)) (hζ : IsPrimitiveRoot ζ (n * ℓ))
    (hη : algebraMap M N η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ n) {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ ℓ) :
    Algebra.norm K (1 - ζ) * (AlgEquiv.restrictNormalHom K σ)⁻¹ (Algebra.norm K (1 - η)) =
      Algebra.norm K (1 - η) := by
  have hcop : ℓ.Coprime n := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hdvd
  have hℓ' := ZMod.mul_val_inv_modEq_one hcop
  set ℓ' := ((ℓ : ZMod n)⁻¹).val
  -- `σ⁻¹` sends `η` to `η ^ ℓ'`, where `ℓ ℓ' ≡ 1 [MOD n]`.
  have hσ' : σ⁻¹ (1 - η) = 1 - η ^ ℓ' := by
    rw [AlgEquiv.aut_inv, map_sub, map_one, sub_right_inj]
    refine σ.injective ?_
    rw [σ.apply_symm_apply, map_pow, hσ, ← pow_mul,
      pow_eq_pow_of_modEq hℓ' (IsPrimitiveRoot.of_algebraMap_eq_pow hζ hη).pow_eq_one, pow_one]
  have hrel : Algebra.norm M (1 - ζ) * σ⁻¹ (1 - η) = 1 - η := by
    rw [hσ']
    exact hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd hirr hη hdvd hℓ'
  -- `restrictNormalHom` is `restrictNormal` bundled as a group homomorphism
  rw [← map_inv]
  simp only [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, AlgEquiv.restrictNormal_norm]
  rw [← Algebra.norm_norm (S := M) (a := 1 - ζ), ← map_mul, hrel]

end Normal

end IsPrimitiveRoot
