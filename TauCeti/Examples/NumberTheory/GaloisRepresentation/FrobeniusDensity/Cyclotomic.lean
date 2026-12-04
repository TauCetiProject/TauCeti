/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Image
import TauCeti.Algebra.Group.Conj

/-!
# The cyclotomic character mod `N` at Frobenius lifts

This file specialises the Chebotarev density of Frobenius images
(`TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_apply_eq`) to the cyclotomic character mod
`N`. Let `χ_N : G_ℚ → (ℤ/N)ˣ` be the cyclotomic character mod `N`, the action of `G_ℚ` on the
`N`-th roots of unity. It is continuous for the Krull topology and surjective, by irreducibility
of the cyclotomic polynomials over `ℚ`, and `(ℤ/N)ˣ` is commutative, so each of its elements is a
conjugacy class of size `1`. Hence for a set `Pl` of places of Dirichlet density one and any
`a ∈ (ℤ/N)ˣ`, the places of `Pl` at which every arithmetic Frobenius lift `σ` at some prime above
them has `χ_N(σ) = a` have Dirichlet density `1/φ(N)`, and there are infinitely many of them.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.Examples.CyclotomicFrobeniusDensity

variable (N : ℕ) [NeZero N]

/-- The cyclotomic character mod `N` of `G_ℚ`, its action on the `N`-th roots of unity. -/
noncomputable def cyclotomicCharacterMod : Field.absoluteGaloisGroup ℚ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N)).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) (AlgebraicClosure ℚ))

/-- The cyclotomic character mod `N` at `σ` is Mathlib's `modularCyclotomicCharacter` at `σ`
viewed as a ring automorphism of `AlgebraicClosure ℚ`. -/
@[simp]
theorem cyclotomicCharacterMod_apply (σ : Field.absoluteGaloisGroup ℚ) :
    cyclotomicCharacterMod N σ = modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N) σ.toRingEquiv := by
  rfl

/-- `σ ζ = ζ ^ χ_N(σ)` for every `N`-th root of unity `ζ`. -/
theorem cyclotomicCharacterMod_spec (σ : Field.absoluteGaloisGroup ℚ) {ζ : (AlgebraicClosure ℚ)ˣ}
    (hζ : ζ ∈ rootsOfUnity N (AlgebraicClosure ℚ)) :
    σ.toRingEquiv ζ = ζ ^ (cyclotomicCharacterMod N σ : ZMod N).val :=
  modularCyclotomicCharacter.spec _ _ σ.toRingEquiv hζ

/-- The cyclotomic character mod `N` is continuous for the Krull topology. -/
theorem continuous_cyclotomicCharacterMod : Continuous (cyclotomicCharacterMod N) :=
  modularCyclotomicCharacter.continuous _

/-- The cyclotomic character mod `N` of `G_ℚ` is surjective. -/
theorem surjective_cyclotomicCharacterMod : Function.Surjective (cyclotomicCharacterMod N) := by
  simpa only [← cyclotomicCharacterMod_apply] using surjective_modularCyclotomicCharacter_rat N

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
  have hrange : Nat.card (cyclotomicCharacterMod N).range = N.totient := by
    rw [MonoidHom.range_eq_top.2 (surjective_cyclotomicCharacterMod N), Subgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  -- The image is all of `(ℤ/N)ˣ`, commutative, so the conjugacy class of `χ_N g` is a point.
  rwa [Nat.card_coe_set_eq, ConjClasses.ncard_carrier_mk_of_mem_center
    (Submonoid.mem_center_iff.mpr fun _ ↦ mul_comm _ _), hrange, Nat.cast_one] at h

/-- For a set `Pl` of places of `ℚ` of Dirichlet density one and `a ∈ (ℤ/N)ˣ`, infinitely many
places of `Pl` have a prime above them at which every arithmetic Frobenius lift `σ` has
`χ_N(σ) = a`. -/
theorem infinite_setOf_cyclotomicCharacterMod_eq {Pl : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (a : (ZMod N)ˣ) :
    {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal ∧
      Q.under (𝓞 ℚ) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup ℚ,
        GaloisRep.IsArithFrobAtIntegralPrime σ Q → cyclotomicCharacterMod N σ = a}.Infinite := by
  obtain ⟨g, rfl⟩ := surjective_cyclotomicCharacterMod N a
  exact GaloisRep.infinite_setOf_forall_apply_eq (continuous_cyclotomicCharacterMod N) hPl g

end TauCeti.Examples.CyclotomicFrobeniusDensity
