/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.RingTheory.Henselian.Integral
public import TauCeti.RingTheory.LocalRing.PrincipalCharacters

/-!
# A common coefficient extension for Iwahori characters

In the character deformation problem of Calegari and Geraghty,
*Modularity lifting beyond the Taylor–Wiles method*, §§8.5 and 9.5, the diagonal
characters at a place of trivial residual representation must be distinct, have
trivial product, and reduce to the trivial character. For ranks less than `p`, adjoining
just the `p`-th roots of unity to the coefficient field suffices simultaneously at all
such places. This is a finite extension by `IsCyclotomicExtension.finite_of_singleton`.

If the coefficient ring already contains a primitive `p`-th root, we can work in it
directly. Otherwise we use the integral closure of the henselian coefficient ring in
a cyclotomic extension of its fraction field.
For a complete discrete valuation ring this is again a complete discrete valuation ring.
The resulting tuples can be used directly with
`TauCeti.ProjUpperTriangularCongruenceSubgroup.diagChar` for the residue fields of the
local levels. At the remaining places we take the trivial tuple, with no restriction
on the size of the residue field.
-/

public section

open IsLocalRing

/-- A primitive `p`-th root in the coefficient ring gives principal-unit Iwahori characters
of trivial product, distinct at the places in `S` and trivial elsewhere. -/
theorem IsPrimitiveRoot.exists_iwahori_characters
    {B : Type*} [CommRing B] [IsLocalRing B] {p n : ℕ} [CharP (ResidueField B) p]
    {ζ : B} (hζ : IsPrimitiveRoot ζ p)
    (hn : n < p) {ι : Type*} (k : ι → Type*) [∀ v, Field (k v)]
    (S : Set ι) (hS : ∀ v ∈ S, Nat.card (k v) ≡ 1 [MOD p]) :
    ∃ χ : ∀ v, Fin n → (k v)ˣ →* (maximalIdeal B).principalUnitGroup,
      (∀ v, ∏ i, χ v i = 1) ∧ (∀ v ∈ S, Function.Injective (χ v)) ∧
        ∀ v ∉ S, χ v = 1 := by
  have hp := CharP.char_prime_of_ne_zero (ResidueField B) (Nat.zero_lt_of_lt hn).ne'
  have : Fact p.Prime := ⟨hp⟩
  have hex (v : ι) : ∃ χ : Fin n → (k v)ˣ →* (maximalIdeal B).principalUnitGroup,
      (∏ i, χ i = 1) ∧ (v ∈ S → Function.Injective χ) ∧ (v ∉ S → χ = 1) := by
    by_cases hv : v ∈ S
    · have : Finite (k v) := by
        apply Nat.finite_of_card_ne_zero
        intro h
        exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h ▸ (hS v hv).symm))
      have hd : p ∣ Nat.card (k v)ˣ := by
        rw [Nat.card_units]
        exact (hS v hv).symm.dvd'
      obtain ⟨χ, hi, hprod⟩ := hζ.exists_injective_principalUnitGroup_characters hd hn
      exact ⟨χ, hprod, fun _ ↦ hi, fun h ↦ (h hv).elim⟩
    · exact ⟨1, by simp, fun h ↦ (hv h).elim, fun _ ↦ rfl⟩
  choose χ hprod hinj hone using hex
  exact ⟨χ, hprod, hinj, hone⟩

namespace TauCeti

/-- Choose the Iwahori character tuples over the integral closure of `O` in any `p`-th
cyclotomic extension of its fraction field. The characters are distinct on `S` and trivial
elsewhere. Every tuple has trivial product and takes values in the principal units. -/
theorem exists_iwahori_characters_of_isCyclotomicExtension
    (O K L : Type*) [CommRing O] [IsLocalRing O] [HenselianRing O (maximalIdeal O)]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra K L] [Algebra O L]
    [IsScalarTower O K L] {p n : ℕ} [CharP (ResidueField O) p] [IsCyclotomicExtension {p} K L]
    (hn : n < p) {ι : Type*} (k : ι → Type*) [∀ v, Field (k v)]
    (S : Set ι) (hS : ∀ v ∈ S, Nat.card (k v) ≡ 1 [MOD p]) :
    let B := integralClosure O L
    ∃ χ : ∀ v, Fin n → (k v)ˣ →* (maximalIdeal B).principalUnitGroup,
      (∀ v, ∏ i, χ v i = 1) ∧ (∀ v ∈ S, Function.Injective (χ v)) ∧
        ∀ v ∉ S, χ v = 1 := by
  let B := integralClosure O L
  have : FaithfulSMul O L := .trans O K L
  have : FaithfulSMul O B := .tower_bot O B L
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField O) _).injective p
  have hp := Nat.zero_lt_of_lt hn
  obtain ⟨ζ, hζ⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton p) hp.ne'
  have hroot : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hp⟩ : B) p :=
    IsPrimitiveRoot.of_map_of_injective (f := B.subtype) hζ Subtype.val_injective
  exact hroot.exists_iwahori_characters hn k S hS

end TauCeti
