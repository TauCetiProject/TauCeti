/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Profinite
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
public import TauCeti.NumberTheory.Cyclotomic.Surjectivity
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.NumberTheory.Padics.PrincipalUnits

/-!
# Surjectivity of rational cyclotomic characters

The absolute Galois group of `ℚ` realizes every unit modulo each positive integer, every
`p`-adic unit for each prime `p`, and every profinite unit, through its action on roots of
unity. Irreducibility of cyclotomic polynomials over `ℚ` supplies the finite-level
surjectivity; compactness of the absolute Galois group supplies a single automorphism realizing
all `p`-power levels, or all positive levels at once.
The `p`-adic statements cover both `localCyclotomicCharacter` on the absolute Galois group
and Mathlib's `cyclotomicCharacter` on ring automorphisms of `AlgebraicClosure ℚ`.

These statements concern the full rational absolute Galois group. They do not assert
surjectivity over arbitrary number fields, though over any finite extension `E / ℚ` inside
`AlgebraicClosure ℚ` the image of `E.fixingSubgroup` under `localCyclotomicCharacter p ℚ`
has finite index in `ℤ_[p]ˣ` and is therefore infinite. Simultaneous realization of independently
specified `p`-adic units at different primes is the profinite statement, since `(Additive zHat)ˣ`
is the product of the groups `ℤ_[p]ˣ` (`TauCeti.zHat.unitsEquivPiPadicInt`).

## References

* T. Szamuely, *Galois Groups and Fundamental Groups*, Example 4.7.4.
-/

public section

namespace TauCeti

/-- Every unit modulo a positive integer is realized by the action of an element of
`G_ℚ` on the roots of unity of that order. -/
theorem surjective_modularCyclotomicCharacter_rat (n : ℕ) [NeZero n] :
    Function.Surjective (fun σ : Field.absoluteGaloisGroup ℚ ↦
      modularCyclotomicCharacter (AlgebraicClosure ℚ)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) n) σ.toRingEquiv) :=
  modularCyclotomicCharacter_surjective_of_irreducible (K := ℚ) _
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

/-- The `p`-adic cyclotomic character of `G_ℚ` is surjective for every prime `p`, including
`p = 2`. -/
theorem surjective_localCyclotomicCharacter_rat (p : ℕ) [Fact p.Prime] :
    Function.Surjective (localCyclotomicCharacter p ℚ) :=
  localCyclotomicCharacter_surjective_of_irreducible fun n ↦
    Polynomial.cyclotomic.irreducible_rat (pow_pos (Fact.out : p.Prime).pos n)

/-- Mathlib's `p`-adic cyclotomic character on ring automorphisms of `AlgebraicClosure ℚ`
is surjective for every prime `p`. -/
theorem surjective_cyclotomicCharacter_rat (p : ℕ) [Fact p.Prime] :
    Function.Surjective (cyclotomicCharacter (AlgebraicClosure ℚ) p) := by
  intro u
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
  exact ⟨σ.toRingEquiv, (localCyclotomicCharacter_apply p ℚ σ).symm.trans hσ⟩

/-- **The profinite cyclotomic character of `G_ℚ` is surjective**: every profinite unit
`(Additive zHat)ˣ` is realized by an element of the absolute Galois group of `ℚ`. -/
theorem surjective_profiniteCyclotomicCharacter_rat :
    Function.Surjective (profiniteCyclotomicCharacter ℚ) :=
  profiniteCyclotomicCharacter_surjective_of_irreducible fun n ↦
    Polynomial.cyclotomic.irreducible_rat n.pos

/-- For a finite-degree intermediate field `E / ℚ` inside `AlgebraicClosure ℚ`, the image of
`Gal(ℚᵃˡᵍ/E)` under the `p`-adic cyclotomic character has finite index in `ℤ_[p]ˣ`. -/
theorem finiteIndex_map_localCyclotomicCharacter_fixingSubgroup (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] :
    (E.fixingSubgroup.map (localCyclotomicCharacter p ℚ)).FiniteIndex := by
  have : E.fixingSubgroup.FiniteIndex :=
    ⟨E.finrank_eq_fixingSubgroup_index ▸ (Module.finrank_pos : 0 < Module.finrank ℚ E).ne'⟩
  exact Subgroup.FiniteIndex.map_of_surjective E.fixingSubgroup
    (surjective_localCyclotomicCharacter_rat p)

/-- For a finite-degree intermediate field `E / ℚ` inside `AlgebraicClosure ℚ`, the image of
`Gal(ℚᵃˡᵍ/E)` under the `p`-adic cyclotomic character is infinite. -/
theorem infinite_map_localCyclotomicCharacter_fixingSubgroup (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] :
    Infinite (E.fixingSubgroup.map (localCyclotomicCharacter p ℚ)) := by
  have : (E.fixingSubgroup.map (localCyclotomicCharacter p ℚ)).FiniteIndex :=
    finiteIndex_map_localCyclotomicCharacter_fixingSubgroup p E
  have : Infinite ℤ_[p]ˣ :=
    Infinite.of_injective (fun x : unitsPrincipal p 1 ↦ (x : ℤ_[p]ˣ)) Subtype.val_injective
  rw [← not_finite_iff_infinite]
  intro h
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ_[p]ˣ)
    ((finite_iff_subgroup_quotient _).mpr ⟨h, inferInstance⟩)

end TauCeti
