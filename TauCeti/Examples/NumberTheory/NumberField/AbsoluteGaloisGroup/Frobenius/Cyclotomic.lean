/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Image

/-!
# The cyclotomic character mod `N` at Frobenius lifts

This is the first check of ArithmeticGaloisRepresentations §5.1 for the Chebotarev density of
Frobenius images (`TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_apply_eq`). Let
`χ_N : G_ℚ → (ℤ/N)ˣ` be the cyclotomic character mod `N`, the action of `G_ℚ` on the `N`-th roots
of unity. It is continuous for the Krull topology and surjective, by irreducibility of the
cyclotomic polynomials over `ℚ`, and `(ℤ/N)ˣ` is commutative, so each of its elements is a
conjugacy class of size `1`. Hence for a set `Pl` of places of Dirichlet density one and any
`a ∈ (ℤ/N)ˣ`, the places of `Pl` at which every Frobenius lift has `χ_N(Frob) = a` have Dirichlet
density `1/φ(N)`, and there are infinitely many of them.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.Examples.CyclotomicFrobeniusDensity

variable (N : ℕ) [NeZero N]

/-- The cyclotomic character mod `N` of `G_ℚ`, its action on the `N`-th roots of unity. -/
noncomputable abbrev cyclotomicCharacterMod : Field.absoluteGaloisGroup ℚ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N)).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) (AlgebraicClosure ℚ))

/-- The cyclotomic character mod `N` is continuous for the Krull topology. -/
theorem continuous_cyclotomicCharacterMod : Continuous (cyclotomicCharacterMod N) :=
  modularCyclotomicCharacter.continuous _

/-- The cyclotomic character mod `N` of `G_ℚ` is surjective. -/
theorem surjective_cyclotomicCharacterMod : Function.Surjective (cyclotomicCharacterMod N) :=
  fun a ↦ surjective_modularCyclotomicCharacter_rat N a

/-- **Dirichlet densities from the cyclotomic character.** For a set `Pl` of places of `ℚ` of
Dirichlet density one and `a ∈ (ℤ/N)ˣ`, the places of `Pl` at which every arithmetic Frobenius
lift `σ` at some prime above them has `χ_N(σ) = a` have Dirichlet density `1/φ(N)`. -/
theorem hasDirichletDensity_setOf_cyclotomicCharacterMod_eq {Pl : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (a : (ZMod N)ˣ) :
    NumberField.Set.HasDirichletDensity
      {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal ∧
        Q.under (𝓞 ℚ) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup ℚ,
          GaloisRep.IsArithFrobAtIntegralPrime σ Q → cyclotomicCharacterMod N σ = a}
      (1 / N.totient) := by
  obtain ⟨g, rfl⟩ := surjective_cyclotomicCharacterMod N a
  have h := GaloisRep.hasDirichletDensity_setOf_forall_apply_eq
    (continuous_cyclotomicCharacterMod N) hPl g
  -- The image is all of `(ℤ/N)ˣ`, commutative, so the conjugacy class of `χ_N g` is a point.
  have hclass : Nat.card (ConjClasses.mk
      (⟨cyclotomicCharacterMod N g, g, rfl⟩ : (cyclotomicCharacterMod N).range)).carrier = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩, ⟨⟨_, ConjClasses.mem_carrier_mk⟩⟩⟩
    have hx := ConjClasses.mem_carrier_iff_mk_eq.1 x.property
    have hy := ConjClasses.mem_carrier_iff_mk_eq.1 y.property
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at hx hy
    rw [hx, hy]
  have hrange : Nat.card (cyclotomicCharacterMod N).range = N.totient := by
    rw [MonoidHom.range_eq_top.2 (surjective_cyclotomicCharacterMod N), Subgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rwa [hclass, hrange, Nat.cast_one] at h

/-- There are infinitely many such places. -/
theorem infinite_setOf_cyclotomicCharacterMod_eq {Pl : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (a : (ZMod N)ˣ) :
    {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal ∧
      Q.under (𝓞 ℚ) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup ℚ,
        GaloisRep.IsArithFrobAtIntegralPrime σ Q → cyclotomicCharacterMod N σ = a}.Infinite := by
  obtain ⟨g, rfl⟩ := surjective_cyclotomicCharacterMod N a
  exact GaloisRep.infinite_setOf_forall_apply_eq (continuous_cyclotomicCharacterMod N) hPl g

end TauCeti.Examples.CyclotomicFrobeniusDensity
