/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.IntermediateField.PrimeDegree
import TauCeti.NumberTheory.Chebotarev.Density.PrimesAbove
import TauCeti.NumberTheory.Chebotarev.Primes.Congruent

/-!
# Primes congruent to three modulo four, pulled back to a number field

The rational primes `p ≡ 3 mod 4` are those that stay prime in `ℚ(i)`, and have density `1/2`. This
file computes the density of the set of primes above them in a number field `L ⊆ ℂ`: it is again
`1/2` when `i ∉ L`, for instance for `L = ℚ(√2)`, and it is `0` when `i ∈ L`, for instance for
`L = ℚ(i)`. So a set of positive density can lose all of its density in a finite extension. In
`ℚ(i)` the primes above `p ≡ 3 mod 4` have residue degree two.
-/

public section

open IsDedekindDomain IntermediateField NumberField
open scoped NumberField Real

namespace TauCeti.PrimesAboveExample

/-- `ℚ(i)`, inside `ℂ`, is the fourth cyclotomic field. -/
private theorem isCyclotomicExtension_four : IsCyclotomicExtension {4} ℚ ℚ⟮Complex.I⟯ :=
  Complex.isPrimitiveRoot_I.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- `ℚ(i)` is a number field. -/
instance numberField_adjoin_I : NumberField ℚ⟮Complex.I⟯ :=
  have := isCyclotomicExtension_four
  IsCyclotomicExtension.numberField {4} ℚ _

/-- `ℚ(i) / ℚ` is Galois. -/
instance isGalois_adjoin_I : IsGalois ℚ ℚ⟮Complex.I⟯ :=
  have := isCyclotomicExtension_four
  IsCyclotomicExtension.isGalois {4} ℚ _

/-- The primes `p ≡ 3 mod 4` are a Frobenius fibre of `ℚ(i) / ℚ`, of an automorphism other than the
identity. -/
private theorem exists_frobeniusPrimeSet_eq :
    ∃ σ : Gal(ℚ⟮Complex.I⟯/ℚ), σ ≠ 1 ∧ (ConjClasses.mk σ).carrier = {σ} ∧
      Chebotarev.frobeniusPrimeSet ℚ ℚ⟮Complex.I⟯ (ConjClasses.mk σ) =
        {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3} := by
  have := isCyclotomicExtension_four
  let e := IsCyclotomicExtension.Rat.galEquivZMod 4 ℚ⟮Complex.I⟯
  refine ⟨e.symm (-1), ?_, ?_, ?_⟩
  · rw [ne_eq, e.symm.map_eq_one_iff]
    decide
  · ext τ
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    exact ⟨fun h ↦ e.injective (isConj_iff_eq.mp (e.toMonoidHom.map_isConj h)),
      fun h ↦ h ▸ .refl _⟩
  · have h3 : ((-1 : (ZMod 4)ˣ) : ZMod 4) = 3 := by decide
    rw [Chebotarev.frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq _ 4 (by decide),
      h3]

/-- `[ℚ(i) : ℚ] = 2`. -/
private theorem finrank_adjoin_I : Module.finrank ℚ ℚ⟮Complex.I⟯ = 2 := by
  have := isCyclotomicExtension_four
  rw [IsCyclotomicExtension.finrank (n := 4) ℚ⟮Complex.I⟯
    (Polynomial.cyclotomic.irreducible_rat four_pos)]
  decide

/-- If `i ∉ L`, the primes of `L` above the primes `p ≡ 3 mod 4` have density `1/2`. -/
theorem hasDirichletDensity_primesAbove_of_I_notMem (L : IntermediateField ℚ ℂ) [NumberField L]
    (hL : Complex.I ∉ L) :
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 L)
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3}).HasDirichletDensity (1 / 2) := by
  obtain ⟨σ, -, hcarrier, hσ⟩ := exists_frobeniusPrimeSet_eq
  -- The degree `[ℚ(i) : ℚ] = 2` is prime, so `ℚ(i) ∩ L` is `ℚ` or `ℚ(i)`.
  have hinf : ℚ⟮Complex.I⟯ ⊓ L = ⊥ := by
    refine (TauCeti.IntermediateField.eq_or_eq_of_le_of_le_of_relfinrank_prime bot_le inf_le_left
      ?_).resolve_right fun h ↦ hL (inf_eq_left.mp h (mem_adjoin_simple_self ℚ _))
    rw [relfinrank_bot_left, finrank_adjoin_I]
    exact Nat.prime_two
  have h := Chebotarev.hasDirichletDensity_primesAbove_frobeniusPrimeSet_of_inf_eq_bot
    ℚ⟮Complex.I⟯ L (ConjClasses.mk σ) hinf
  rwa [hσ, hcarrier, Nat.card_unique, Nat.cast_one, IsGalois.card_aut_eq_finrank,
    finrank_adjoin_I, Nat.cast_ofNat] at h

/-- If `i ∈ L`, the primes of `L` above the primes `p ≡ 3 mod 4` have density `0`. -/
theorem hasDirichletDensity_primesAbove_of_I_mem (L : IntermediateField ℚ ℂ) [NumberField L]
    (hL : Complex.I ∈ L) :
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 L)
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3}).HasDirichletDensity 0 := by
  obtain ⟨σ, hσ1, hcarrier, hσ⟩ := exists_frobeniusPrimeSet_eq
  -- Only the identity fixes `ℚ(i) ∩ L = ℚ(i)`.
  have hcomap : L.comap ℚ⟮Complex.I⟯.val = ⊤ :=
    top_unique fun x _ ↦ adjoin_simple_le_iff.mpr hL x.property
  have h := Chebotarev.hasDirichletDensity_primesAbove_frobeniusPrimeSet
    ℚ⟮Complex.I⟯ L (ConjClasses.mk σ)
  have hempty : ({σ} ∩ ((⊥ : Subgroup Gal(ℚ⟮Complex.I⟯/ℚ)) : Set _) : Set _) = ∅ := by
    rw [Subgroup.coe_bot, Set.singleton_inter_eq_empty]
    exact hσ1
  rwa [hσ, hcarrier, hcomap, fixingSubgroup_top, hempty, Nat.card_of_isEmpty, Nat.cast_zero,
    zero_div] at h

/-- `√2` is integral over `ℚ`, so `ℚ(√2)` is a number field. -/
instance numberField_adjoin_sqrt_two : NumberField ℚ⟮((√2 : ℝ) : ℂ)⟯ :=
  have : FiniteDimensional ℚ ℚ⟮((√2 : ℝ) : ℂ)⟯ := adjoin.finiteDimensional <|
    .of_pow two_pos <| by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
      exact mod_cast isIntegral_natCast 2
  NumberField.of_module_finite ℚ _

/-- Over `ℚ(√2)`, which does not contain `i`, the primes above the primes `p ≡ 3 mod 4` have density
`1/2`, as they have over `ℚ`. -/
theorem hasDirichletDensity_primesAbove_adjoin_sqrt_two :
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 ℚ⟮((√2 : ℝ) : ℂ)⟯)
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3}).HasDirichletDensity (1 / 2) := by
  refine hasDirichletDensity_primesAbove_of_I_notMem _ fun h ↦ ?_
  -- `ℚ(√2)` consists of real numbers.
  have hle : ℚ⟮((√2 : ℝ) : ℂ)⟯ ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange :=
    adjoin_simple_le_iff.mpr ⟨√2, rfl⟩
  obtain ⟨x, hx⟩ := hle h
  simpa using congrArg Complex.im hx

/-- Over `ℚ(i)` the primes above the primes `p ≡ 3 mod 4` have density `0`. -/
theorem hasDirichletDensity_primesAbove_adjoin_I :
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 ℚ⟮Complex.I⟯)
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3}).HasDirichletDensity 0 :=
  hasDirichletDensity_primesAbove_of_I_mem _ (mem_adjoin_simple_self ℚ _)

end TauCeti.PrimesAboveExample
