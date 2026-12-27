/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.Algebra.Ring.Parity
import TauCeti.QuantumGroups.Frobenius.SerreRelation
import TauCeti.RingTheory.RootsOfUnity.Sign

/-!
# The antipode on weights in the modified lattice

Let `k` be a field with a parameter `ζ` such that `ζ²` has order `L ≥ 1`, and suppose that the
specialized integral form `U_k` is a Hopf algebra (`IsIntegralFormTensorSeparated D k`). On a vector
of weight `ν` in the modified lattice `X*`, the antipodes of `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` act by
`(-1)^n (ζᵢ*)^(n ⟨ν, hᵢ*⟩)` times `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)`, where `ζᵢ* = ζ^(dᵢ ℓᵢ²) = ±1`. These
are the formulas for the antipodes of `Eᵢ^(n)` and `Fᵢ^(n)` of the modified datum at the parameters
`ζᵢ*`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.antipode_dividedE_mul_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.antipode_dividedF_mul_smul`: the
  antipodes on weights in `X*`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35, for the modified datum.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}

/-! ### Coefficients -/

/-- For `r = ℓᵢ n` the coefficient `(-1)^r vᵢ^(r(r - 1))` of the antipode of `Eᵢ^(r)` is
`(-1)^n`. -/
private theorem algebraMap_neg_one_pow_mul_T (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (n : ℕ) :
    algebraMap ℤ[T;T⁻¹] k ((-1) ^ (D.frobeniusOrder L i * n) * T ((D.symmetrizer i *
      (D.frobeniusOrder L i * n * (D.frobeniusOrder L i * n - 1)) : ℕ) : ℤ)) = (-1) ^ n := by
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, zpow_natCast,
    pow_mul (laurentParameter k)]
  exact (isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq
    hζ i).neg_one_pow_mul_pow_mul_sub_one_eq_neg_one_pow (D.frobeniusOrder_pos hL i) n

/-- For `r = ℓᵢ n` the coefficient `(-1)^r vᵢ^(-r(r - 1))` of the antipode of `Fᵢ^(r)` is
`(-1)^n`. -/
private theorem algebraMap_neg_one_pow_mul_T_neg (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (n : ℕ) :
    algebraMap ℤ[T;T⁻¹] k ((-1) ^ (D.frobeniusOrder L i * n) * T (-((D.symmetrizer i *
      (D.frobeniusOrder L i * n * (D.frobeniusOrder L i * n - 1)) : ℕ) : ℤ))) = (-1) ^ n := by
  have h := congrArg Inv.inv (algebraMap_neg_one_pow_mul_T (D := D) hL hζ i n)
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, mul_inv,
    TauCeti.inv_neg_one_pow, TauCeti.inv_neg_one_pow, ← zpow_neg] at h
  rwa [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow]

/-! ### The antipode on weights in `X*` -/

variable [DecidableEq ι] [IsIntegralFormTensorSeparated D k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- **The antipode of `Eᵢ^(ℓᵢ n)`** on a vector of weight `ν ∈ X*`, for `ζ²` of order `L ≥ 1`: it
acts by `(-1)^n (ζᵢ*)^(⟨ν, hᵢ*⟩ n)` times `Eᵢ^(ℓᵢ n)`, as the antipode of `Eᵢ^(n)` does for the
modified datum. -/
theorem SatisfiesWeightLaws.antipode_dividedE_mul_smul (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    {ν : D.modifiedWeightLattice L} {x : M} (hx : x ∈ w ν) (i : ι) (n : ℕ) :
    HopfAlgebra.antipode k (specializedDividedE D k i (D.frobeniusOrder L i * n)) • x =
      ((-1) ^ n * (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n)) •
        specializedDividedE D k i (D.frobeniusOrder L i * n) • x := by
  have hζ₀ := laurentParameter_ne_zero k
  -- Even powers of `ζᵢ*` are `1`.
  have hsq (a : ℤ) : (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^ (2 * a) = 1 := by
    rw [zpow_mul, zpow_ofNat, D.pow_modifiedDatum_symmetrizer_sq_eq_one hL
      (by rw [pow_mul, hζ.pow_eq_one]), one_zpow]
  -- The exponent of `ζ` in the action of `K` on the weight `ν + ℓᵢ n αᵢ`.
  have hp : D.pairing (ν + (D.frobeniusOrder L i * n) • D.root i)
      (-((D.frobeniusOrder L i * n) • D.simpleTorus i)) =
        ((D.modifiedDatum L hL).symmetrizer i : ℤ) * (2 * -((n : ℤ) ^ 2)) +
          D.pairing (ν : X) (D.simpleTorus i) * (D.frobeniusOrder L i * (-n : ℤ)) := by
    rw [map_neg, map_nsmul, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
      D.pairing_root_simpleTorus_self, D.modifiedDatum_symmetrizer]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hK : laurentParameter k ^ D.pairing (ν + (D.frobeniusOrder L i * n) • D.root i)
      (-((D.frobeniusOrder L i * n) • D.simpleTorus i)) =
        (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
          ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n) := by
    have hz := pow_ne_zero ((D.modifiedDatum L hL).symmetrizer i) hζ₀
    rw [hp, zpow_add₀ hζ₀, zpow_mul, zpow_natCast, hsq, one_mul,
      D.zpow_pairing_simpleTorus_mul _ hL]
    -- The exponents `-⟨ν, hᵢ*⟩ n` and `⟨ν, hᵢ*⟩ n` differ by an even number.
    rw [← mul_one (_ ^ _), ← hsq ((D.modifiedDatum L hL).pairing ν
      ((D.modifiedDatum L hL).coroot i) * n), ← zpow_add₀ hz]
    congr 1
    ring
  rw [antipode_specializedDividedE, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]), smul_assoc, mul_smul,
    h.k_smul (h.dividedE_smul_mem hx i _), smul_smul, hK, algebraMap_neg_one_pow_mul_T hL hζ]

/-- **The antipode of `Fᵢ^(ℓᵢ n)`** on a vector of weight `ν ∈ X*`, for `ζ²` of order `L ≥ 1`: it
acts by `(-1)^n (ζᵢ*)^(⟨ν, hᵢ*⟩ n)` times `Fᵢ^(ℓᵢ n)`, as the antipode of `Fᵢ^(n)` does for the
modified datum. -/
theorem SatisfiesWeightLaws.antipode_dividedF_mul_smul (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    {ν : D.modifiedWeightLattice L} {x : M} (hx : x ∈ w ν) (i : ι) (n : ℕ) :
    HopfAlgebra.antipode k (specializedDividedF D k i (D.frobeniusOrder L i * n)) • x =
      ((-1) ^ n * (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n)) •
        specializedDividedF D k i (D.frobeniusOrder L i * n) • x := by
  have hp : D.pairing (ν : X) ((D.frobeniusOrder L i * n) • D.simpleTorus i) =
      D.pairing (ν : X) (D.simpleTorus i) * (D.frobeniusOrder L i * (n : ℤ)) := by
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rw [antipode_specializedDividedF, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]), smul_assoc, mul_smul,
    h.k_smul hx, smul_algebra_smul_comm, smul_smul, hp,
    D.zpow_pairing_simpleTorus_mul _ hL, algebraMap_neg_one_pow_mul_T_neg hL hζ]

end TauCeti.QuantizedEnvelopingAlgebra
