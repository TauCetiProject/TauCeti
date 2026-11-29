/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.FinitePlace.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.QuadraticBase
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.FinitePlace.EmbeddingAction
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The two halves of the level primes of a cyclotomic host

Transporting one prime by the automorphisms indexing the infinite places gives exactly
one prime of every conjugate pair over the level. The two halves are distinguished by their
contractions to the imaginary quadratic base. This lets a local construction choose one
component of each conjugate pair and specify the other by the unitary condition.

The partition is the one used in `New.Data.isSplitLevel_nonInducedPlaces` in
`New/UpperBound/Divisibility/SetupAtLevel.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open IsCyclotomicExtension NumberField Ideal
open scoped Pointwise

namespace TauCeti.OneSidedBound.Parameters

/-- Complete splitting in the actual cyclotomic host at the level congruence. -/
theorem ncard_primesOver_hostField_eq_finrank_of_level_modEq_one (P : Parameters) (s : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₂ s]) :
    ((span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))).ncard =
      Module.finrank ℚ (P.hostField s) := by
  let n := P.q₁ s * P.d
  have hn : n ≠ 0 := (Nat.mul_pos (P.q₁_pos s) P.prime_d.pos).ne'
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact P.ncard_primesOver_eq_finrank_of_level_modEq_one s
    (IntermediateField.inclusion (P.hostField_le_cyclotomic s hζ)) hp

/-- For a fixed prime-adic embedding, the primes it induces via the host labels are
exactly the primes lying over the contraction of the prime of the reference embedding. -/
theorem range_padicPrime_hostEmbedding_eq_primesOver_under (P : Parameters) (s : ℕ)
    {F : Type*} [NormedDivisionRing F] (ι : ℂ →+* F) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] :
    Set.range (fun u : (ZMod (P.q₁ s))ˣ ↦
      ((ι.comp (P.hostEmbedding s u).toRingHom).padicPrime p).asIdeal) =
      ((((ι.comp (P.hostField s).val.toRingHom).padicPrime p).asIdeal).under
        (𝓞 P.baseField)).primesOver (𝓞 (P.hostField s)) := by
  let a := autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)
  let σ := ι.comp (P.hostField s).val.toRingHom
  calc
    _ = Set.range (fun u : (ZMod (P.q₁ s))ˣ ↦ (a.symm u)⁻¹ • (σ.padicPrime p).asIdeal) := by
      congr 1
      funext u
      have hemb : P.hostEmbedding s u = (P.hostField s).val.comp (a.symm u).toAlgHom := by
        apply ((P.isPrimitiveRoot_hostRoot s).powerBasis P.baseField).algHom_ext
        rw [IsPrimitiveRoot.powerBasis_gen, hostEmbedding_hostRoot, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom]
        rw [autEquivPow_apply_of_pow_eq_one _ (P.irreducible_cyclotomic_baseField s) _
          (P.isPrimitiveRoot_hostRoot s).pow_eq_one]
        simp [a, map_pow]
      rw [hemb]
      exact σ.asIdeal_padicPrime_comp_algEquiv p (a.symm u)
    _ = _ := by
      rw [← Algebra.IsInvariant.orbit_eq_primesOver _ _ Gal(P.hostField s/P.baseField)
        _ (σ.padicPrime p).asIdeal]
      exact (inv_surjective.comp a.symm.surjective).range_comp
        (fun g : Gal(P.hostField s/P.baseField) ↦ g • (σ.padicPrime p).asIdeal)

/-- For a prime in the level progression, the prime-adic embedding induces exactly one
prime from each complex-conjugate pair as the host label varies. -/
theorem complexConj_smul_mem_range_padicPrime_hostEmbedding_iff (P : Parameters) (s : ℕ)
    {F : Type*} [NormedDivisionRing F] (ι : ℂ →+* F) {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (hp : p ≡ 1 [MOD P.q₂ s])
    (R : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) :
    let S := Set.range (fun u : (ZMod (P.q₁ s))ˣ ↦
      ((ι.comp (P.hostEmbedding s u).toRingHom).padicPrime p).asIdeal)
    IsCMField.complexConj (P.hostField s) • R.val ∈ S ↔ R.val ∉ S := by
  let σ := ι.comp (P.hostField s).val.toRingHom
  let q := (σ.padicPrime p).asIdeal
  have hq : q.IsPrime := (σ.padicPrime p).isPrime
  have hp' := (Fact.out : p.Prime)
  have hprime : (span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (span_singleton_prime (by exact_mod_cast hp'.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp')
  have hmax : (span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    hprime.isMaximal (by simp [hp'.ne_zero])
  have hQover : q.LiesOver (span {(p : ℤ)}) := by
    have hmem : (p : ℤ) ∈ q.under ℤ := by
      rw [Ideal.mem_under]
      simpa only [q, map_natCast] using σ.natCast_p_mem_padicPrime p
    exact ⟨hmax.eq_of_le (hq.under ℤ q).ne_top ((span_singleton_le_iff_mem _).mpr hmem)⟩
  let Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s)) := ⟨q, hq, hQover⟩
  have hquad : Algebra.IsQuadraticExtension ℚ P.baseField := ⟨P.finrank_baseField⟩
  have hab : IsAbelianGalois ℚ P.baseField :=
    .of_algHom (IsScalarTower.toAlgHom ℚ _ (P.hostField s))
  have hsplit := P.ncard_primesOver_hostField_eq_finrank_of_level_modEq_one s hp
  have hbase : ((span {(p : ℤ)}).primesOver (𝓞 P.baseField)).ncard = 2 := by
    rw [← P.finrank_baseField, ← RingOfIntegers.rank]
    exact ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 (P.hostField s)) _
      (hsplit.trans (RingOfIntegers.rank (P.hostField s)).symm)
  have hmem (I : Ideal (𝓞 (P.hostField s))) [I.IsPrime] :
      I ∈ (q.under (𝓞 P.baseField)).primesOver (𝓞 (P.hostField s)) ↔
        I.under (𝓞 P.baseField) = q.under (𝓞 P.baseField) :=
    ⟨fun h ↦ h.2.over.symm, fun h ↦ ⟨inferInstance, ⟨h.symm⟩⟩⟩
  have hconj : (IsCMField.complexConj (P.hostField s) • R.val).IsPrime := R.property.1.smul _
  intro S
  have hS : S = (q.under (𝓞 P.baseField)).primesOver (𝓞 (P.hostField s)) :=
    P.range_padicPrime_hostEmbedding_eq_primesOver_under s ι p
  rw [hS, hmem, hmem]
  exact Ideal.complexConj_smul_under_eq_iff hbase Q R

end TauCeti.OneSidedBound.Parameters
