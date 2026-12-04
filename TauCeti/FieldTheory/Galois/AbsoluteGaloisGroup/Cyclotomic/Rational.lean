/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Profinite
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
public import TauCeti.NumberTheory.Cyclotomic.Surjectivity
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.GroupTheory.Index.Basic
import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
import TauCeti.NumberTheory.Padics.PrincipalUnits

/-!
# Surjectivity of rational cyclotomic characters

The absolute Galois group of `ℚ` realizes every unit modulo each positive integer, every
`p`-adic unit for each prime `p`, and every profinite unit, through its action on roots of
unity. Irreducibility of cyclotomic polynomials over `ℚ` supplies the finite-level
surjectivity; compactness of the absolute Galois group supplies a single automorphism realizing
all `p`-power levels, or all positive levels at once.
For each positive integer `N`, the cyclotomic character mod `N` of `G_ℚ`,
`cyclotomicCharacterMod N`, is bundled as a homomorphism to `(ℤ/N)ˣ` with its power equation,
its uniqueness, continuity for the Krull topology, and surjectivity.
The `p`-adic statements cover both `localCyclotomicCharacter` on the absolute Galois group
and Mathlib's `cyclotomicCharacter` on ring automorphisms of `AlgebraicClosure ℚ`.

The surjectivity statements concern the full rational absolute Galois group and do not assert
surjectivity over arbitrary number fields. For any finite-index subgroup of `Gal(ℚᵃˡᵍ/ℚ)` (in
particular, the fixing subgroup of a finite extension `E / ℚ`), its image under
`localCyclotomicCharacter p ℚ` has finite index in `ℤ_[p]ˣ` and is therefore infinite. Simultaneous
realization of independently specified `p`-adic units at different primes is the profinite
statement, since `(Additive zHat)ˣ` is the product of the groups `ℤ_[p]ˣ`
(`TauCeti.zHat.unitsEquivPiPadicInt`).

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

section cyclotomicCharacterMod

variable (N : ℕ) [NeZero N]

/-- The cyclotomic character mod `N` of `G_ℚ`, its action on the `N`-th roots of unity. -/
noncomputable def cyclotomicCharacterMod : Field.absoluteGaloisGroup ℚ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N)).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) (AlgebraicClosure ℚ))

/-- The cyclotomic character mod `N` at `σ` is Mathlib's `modularCyclotomicCharacter` at `σ`
viewed as a ring automorphism of `AlgebraicClosure ℚ`. -/
theorem cyclotomicCharacterMod_apply (σ : Field.absoluteGaloisGroup ℚ) :
    cyclotomicCharacterMod N σ = modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N) σ.toRingEquiv :=
  (rfl)

/-- `σ ζ = ζ ^ χ_N(σ)` for every `N`-th root of unity `ζ`. -/
theorem cyclotomicCharacterMod_spec (σ : Field.absoluteGaloisGroup ℚ) {ζ : (AlgebraicClosure ℚ)ˣ}
    (hζ : ζ ∈ rootsOfUnity N (AlgebraicClosure ℚ)) :
    σ.toRingEquiv ζ = ζ ^ (cyclotomicCharacterMod N σ : ZMod N).val :=
  modularCyclotomicCharacter.spec _ _ σ.toRingEquiv hζ

/-- If `σ ζ = ζ ^ c` for every `N`-th root of unity `ζ`, then `c = χ_N(σ)`. -/
theorem cyclotomicCharacterMod_unique (σ : Field.absoluteGaloisGroup ℚ) {c : ZMod N}
    (hc : ∀ ζ ∈ rootsOfUnity N (AlgebraicClosure ℚ), σ.toRingEquiv ζ = ζ ^ c.val) :
    c = cyclotomicCharacterMod N σ :=
  modularCyclotomicCharacter.unique _ _ σ.toRingEquiv hc

/-- The cyclotomic character mod `N` is continuous for the Krull topology. -/
theorem continuous_cyclotomicCharacterMod : Continuous (cyclotomicCharacterMod N) :=
  modularCyclotomicCharacter.continuous _

/-- The cyclotomic character mod `N` of `G_ℚ` is surjective. -/
theorem surjective_cyclotomicCharacterMod : Function.Surjective (cyclotomicCharacterMod N) := by
  simpa only [← cyclotomicCharacterMod_apply] using surjective_modularCyclotomicCharacter_rat N

end cyclotomicCharacterMod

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

-- Stated for `Gal(AlgebraicClosure ℚ/ℚ)` (rather than `Field.absoluteGaloisGroup ℚ`, which is
-- a non-`abbrev` `def`) so typeclass search fires on subgroups such as `E.fixingSubgroup`.

/-- Every finite-index subgroup of `Gal(AlgebraicClosure ℚ/ℚ)` has finite-index image under the
`p`-adic cyclotomic character `localCyclotomicCharacter p ℚ`. -/
instance finiteIndex_map_localCyclotomicCharacter_gal_rat (p : ℕ) [Fact p.Prime]
    (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)) [H.FiniteIndex] :
    (H.map (localCyclotomicCharacter p ℚ)).FiniteIndex :=
  Subgroup.FiniteIndex.map_of_surjective H (surjective_localCyclotomicCharacter_rat p)

/-- Every finite-index subgroup of `Gal(AlgebraicClosure ℚ/ℚ)` has infinite image under the
`p`-adic cyclotomic character `localCyclotomicCharacter p ℚ`. -/
instance infinite_map_localCyclotomicCharacter_gal_rat (p : ℕ) [Fact p.Prime]
    (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)) [H.FiniteIndex] :
    Infinite (H.map (localCyclotomicCharacter p ℚ)) :=
  Subgroup.infinite_of_finiteIndex _

end TauCeti
