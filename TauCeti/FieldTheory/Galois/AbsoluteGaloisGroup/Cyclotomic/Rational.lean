/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Profinite
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
public import TauCeti.NumberTheory.Cyclotomic.Surjectivity
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import TauCeti.GroupTheory.Index.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Surjectivity of rational cyclotomic characters

The absolute Galois group of `ℚ` realizes every unit modulo each positive integer, every
`p`-adic unit for each prime `p`, and every profinite unit, through its action on roots of
unity. Irreducibility of cyclotomic polynomials over `ℚ` supplies the finite-level
surjectivity; compactness of the absolute Galois group supplies a single automorphism realizing
all `p`-power levels, or all positive levels at once.
For each positive integer `N`, this makes the cyclotomic character mod `N` of `G_ℚ`,
`localModularCyclotomicCharacter ℚ N`, surjective onto `(ℤ/N)ˣ`; on an `N`-th cyclotomic field it
is Mathlib's isomorphism `IsCyclotomicExtension.Rat.galEquivZMod` (`galEquivZMod_restrictNormal`).
The `p`-adic statements cover both `localCyclotomicCharacter` on the absolute Galois group
and Mathlib's `cyclotomicCharacter` on ring automorphisms of `AlgebraicClosure ℚ`.

The surjectivity statements concern the full rational absolute Galois group and do not assert
surjectivity over arbitrary number fields. Over a number field the `p`-adic image is open,
since its index divides the degree over `ℚ`. For any finite-index subgroup of `Gal(ℚᵃˡᵍ/ℚ)` (in
particular, the fixing subgroup of a finite extension `E / ℚ`), its image under
`localCyclotomicCharacter p ℚ` has finite index in `ℤ_[p]ˣ` and is therefore infinite. Simultaneous
realization of independently specified `p`-adic units at different primes is the profinite
statement, since `(Additive zHat)ˣ` is the product of the groups `ℤ_[p]ˣ`
(`TauCeti.zHat.unitsEquivPiPadicInt`).

Over a number field the image contains `1 + p^f` for some `f ≥ 1`, which is not a root of unity,
so some value of the character has no nonzero power equal to `1`
(`TauCeti.exists_forall_localCyclotomicCharacter_zpow_ne_one`).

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

/-- The cyclotomic character mod `N` of `G_ℚ` is surjective. -/
theorem surjective_localModularCyclotomicCharacter_rat (N : ℕ) [NeZero N] :
    Function.Surjective (localModularCyclotomicCharacter ℚ N) :=
  surjective_localModularCyclotomicCharacter_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))

/-- **The cyclotomic character mod `N` is Mathlib's `galEquivZMod`.** For an `N`-th cyclotomic
field `L` embedded in `AlgebraicClosure ℚ`, the cyclotomic character mod `N` of `σ ∈ G_ℚ` is the
image under `IsCyclotomicExtension.Rat.galEquivZMod` of the restriction of `σ` to `L`. -/
theorem galEquivZMod_restrictNormal (N : ℕ) [NeZero N] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] [Algebra L (AlgebraicClosure ℚ)] [Normal ℚ L]
    (σ : Field.absoluteGaloisGroup ℚ) :
    IsCyclotomicExtension.Rat.galEquivZMod N L (σ.restrictNormal L) =
      localModularCyclotomicCharacter ℚ N σ :=
  AlgEquiv.galEquivZMod_restrictNormal σ _ fun z hz ↦
    localModularCyclotomicCharacter_spec ℚ N σ (ζ := Units.ofPowEqOne z N hz (NeZero.ne N))
      ((mem_rootsOfUnity' N _).mpr hz)

/-- The `p`-adic cyclotomic character of `G_ℚ` is surjective for every prime `p`, including
`p = 2`. -/
theorem surjective_localCyclotomicCharacter_rat (p : ℕ) [Fact p.Prime] :
    Function.Surjective (localCyclotomicCharacter p ℚ) :=
  localCyclotomicCharacter_surjective_of_irreducible fun n ↦
    Polynomial.cyclotomic.irreducible_rat (pow_pos (Fact.out : p.Prime).pos n)

/-- The `p`-adic cyclotomic character of the absolute Galois group of a number field has
open image in `ℤ_[p]ˣ`. -/
theorem isOpen_range_localCyclotomicCharacter_of_numberField (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] :
    IsOpen ((localCyclotomicCharacter p K).range : Set ℤ_[p]ˣ) := by
  have : (localCyclotomicCharacter p ℚ).range.FiniteIndex := by
    simp [Subgroup.finiteIndex_iff,
      MonoidHom.range_eq_top.mpr (surjective_localCyclotomicCharacter_rat p)]
  exact isOpen_range_localCyclotomicCharacter_of_finiteIndex p ℚ K

/-- The kernel of the `p`-adic cyclotomic character of a number field has empty interior. -/
theorem interior_ker_localCyclotomicCharacter_eq_empty (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] :
    interior ((localCyclotomicCharacter p K).ker : Set (Field.absoluteGaloisGroup K)) = ∅ := by
  let χ := localCyclotomicCharacter p K
  have : Finite (ℤ_[p]ˣ ⧸ χ.range) := χ.range.quotient_finite_of_isOpen
    (isOpen_range_localCyclotomicCharacter_of_numberField p K)
  have : χ.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hinf : (χ.range : Set ℤ_[p]ˣ).Infinite :=
    Set.infinite_coe_iff.mp (Subgroup.infinite_of_finiteIndex χ.range)
  refine Set.eq_empty_iff_forall_notMem.2 fun g hg ↦ ?_
  have hopen := χ.ker.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hg)
  exact hinf (χ.finite_range_of_isOpen_ker hopen)

/-- Over a number field `K`, some element of the absolute Galois group has `p`-adic cyclotomic
character which is not a root of unity: none of its nonzero powers is `1`. -/
theorem exists_forall_localCyclotomicCharacter_zpow_ne_one (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] :
    ∃ σ : Field.absoluteGaloisGroup K, ∀ i : ℤ, i ≠ 0 → localCyclotomicCharacter p K σ ^ i ≠ 1 := by
  obtain ⟨f, hf⟩ := exists_unitsPrincipal_le_of_isOpen
    (isOpen_range_localCyclotomicCharacter_of_numberField p K)
  have hv : (p : ℤ_[p]) ^ (f + 1) ∣ (1 + (p : ℤ_[p]) ^ (f + 1)) - 1 := by simp
  obtain ⟨σ, hσ⟩ :=
    hf (unitsPrincipal_antitone p f.le_succ (unitsPrincipalMk f.succ_ne_zero hv).property)
  refine ⟨σ, fun i hi ↦ ?_⟩
  rw [hσ]
  exact zpow_ne_one_of_coe_eq_one_add_pow (coe_unitsPrincipalMk _ _) hi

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
