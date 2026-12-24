/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Frobenius elements fixing roots of units

Let `σ` be an arithmetic Frobenius element at a prime `Q` of the algebraic integers of
`F^alg = AlgebraicClosure F` over a prime `P` of a number field `F`, with `N P = 1 + n * k`. If `σ`
fixes an `n`-th root of `u ∈ Fˣ`, a unit at `P`, then `u ^ k ≡ 1 (mod P)`.

## Main results

* `TauCeti.GaloisRep.valuation_pow_sub_one_lt_one_of_isArithFrobAtIntegralPrime` and
  `TauCeti.GaloisRep.pow_mem_principalUnitGroup_of_isArithFrobAtIntegralPrime`: `u ^ k ≡ 1` at
  `P`, as `v_P (u ^ k - 1) < 1` and as a principal unit of `F_P`.

## Implementation notes

For the `n`-th root `y`, `y = σ y ≡ y ^ (N P) = y · u ^ k` modulo the maximal ideal of the
valuation ring of `F^alg` at `Q`, in which `y` is a unit and which meets `F` in that at `P`.

## Provenance

`TauCeti.GaloisRep.valuation_pow_sub_one_lt_one_of_isArithFrobAtIntegralPrime` is adapted from
`New.Selmer.valuation_pow_sub_one_lt_one_of_isFrob` in
`grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated for `IsArithFrobAtIntegralPrime` at a
prime of the integral closure and for a unit `u` at `P` instead of a `T`-unit.
-/

public section

open IsDedekindDomain NumberField
open scoped WithZero

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F]
  {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
  {P : HeightOneSpectrum (𝓞 F)} [Q.LiesOver P.asIdeal]
  {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {n k : ℕ} {u : Fˣ}
  {y : AlgebraicClosure F}

/-- **A Frobenius element fixing an `n`-th root.** Let `σ` be an arithmetic Frobenius element at a
prime `Q` of the integral closure of `𝓞 F` in `F^alg` over `P`, with `N P = 1 + n * k`. If `σ`
fixes an `n`-th root of `u ∈ Fˣ`, where `u` is a unit at `P`, then `v_P (u ^ k - 1) < 1`. -/
theorem valuation_pow_sub_one_lt_one_of_isArithFrobAtIntegralPrime
    (hσ : IsArithFrobAtIntegralPrime σ Q) (hcard : Nat.card (𝓞 F ⧸ P.asIdeal) = 1 + n * k)
    (hu : P.valuation F u = 1) (hy : y ^ n = algebraMap F (AlgebraicClosure F) u)
    (hfix : σ y = y) :
    P.valuation F ((u : F) ^ k - 1) < 1 := by
  have hQP : Q.under (𝓞 F) = P.asIdeal := ((Ideal.liesOver_iff _ _).mp ‹_›).symm
  -- `n ≠ 0`, as the residue field `𝓞 F ⧸ P` has more than one element
  have hn : n ≠ 0 := by
    rintro rfl
    have : Finite (𝓞 F ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero (by simp [hcard])
    exact (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' (by simpa using hcard)
  set A := Q.valuationSubringAtPrime (AlgebraicClosure F)
  have hA : A.IsCenteredAt Q := Ideal.isCenteredAt_valuationSubringAtPrime
  have hAF : A.comap (algebraMap F (AlgebraicClosure F)) = (P.valuation F).valuationSubring := by
    have h := hA.under (B := 𝓞 F) |>.comap (K := F)
    rw [hQP] at h
    exact h.eq (P.isCenteredAt_valuationSubring (K := F))
  have hequiv : (A.valuation.comap (algebraMap F (AlgebraicClosure F))).IsEquiv
      (P.valuation F) := by
    rw [Valuation.isEquiv_iff_valuationSubring, ← hAF]
    ext x
    simp [ValuationSubring.valuation_le_one_iff]
  have hyA : A.valuation y = 1 := (pow_eq_one_iff_left hn).mp <| by
    simpa [← map_pow, hy] using (hequiv.eq_one_iff_eq_one (x := (u : F))).mpr hu
  have hfrob := (hA.forall_smul_sub_pow_mem_iff (g := σ)).mp (fun b ↦ hσ b) y
    ((A.valuation_le_one_iff y).mp hyA.le)
  rw [hQP, hcard] at hfrob
  -- `σ y - y ^ (1 + n * k) = y * (1 - u ^ k)`, and `y` is a unit of `A`
  have heq : σ y - y ^ (1 + n * k) = y * (1 - algebraMap F _ (u : F) ^ k) := by
    rw [hfix, pow_add, pow_mul, hy]
    ring
  have hlt : A.valuation (algebraMap F (AlgebraicClosure F) (1 - (u : F) ^ k)) < 1 := by
    simpa [ValuationSubring.mem_nonunits_iff, heq, hyA] using hfrob
  rw [Valuation.map_sub_swap]
  exact (hequiv.lt_one_iff_lt_one (x := 1 - (u : F) ^ k)).mp hlt

/-- Under the hypotheses of `valuation_pow_sub_one_lt_one_of_isArithFrobAtIntegralPrime`,
`u ^ k` is a principal unit of the completion `F_P`. -/
theorem pow_mem_principalUnitGroup_of_isArithFrobAtIntegralPrime
    (hσ : IsArithFrobAtIntegralPrime σ Q) (hcard : Nat.card (𝓞 F ⧸ P.asIdeal) = 1 + n * k)
    (hu : P.valuation F u = 1) (hy : y ^ n = algebraMap F (AlgebraicClosure F) u)
    (hfix : σ y = y) :
    FiniteAdeleRing.unitsProj F P (FiniteAdeleRing.unitEmbedding (𝓞 F) F u) ^ k ∈
      (Valued.v : Valuation (P.adicCompletion F) ℤᵐ⁰).valuationSubring.principalUnitGroup := by
  rw [ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valued.v.isEquiv_valuation_valuationSubring).lt_one_iff_lt_one]
  have h := valuation_pow_sub_one_lt_one_of_isArithFrobAtIntegralPrime hσ hcard hu hy hfix
  rw [← HeightOneSpectrum.valuedAdicCompletion_algebraMap] at h
  simpa using h

end TauCeti.GaloisRep
