/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FromU1.ClassGroup
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InvAvatar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TwistedClassSum

/-!
# Characters that come from `U(1)` are avatars of tame characters

Let `E` be a CM field, `Q` a finite set of finite places of `E`, `Cl_Q` the norm-one class group
of `Q` (`TauCeti.GlobalNumberFields.U1ClassGroup Q`) and `ι : ℂ →+* ℚ_pᵃˡᵍ`. This file proves that
a Galois character `ψ : G_E → ℚ_pᵃˡᵍ` that comes from `U(1)` for some `S` and for `Q`
(`TauCeti.GaloisRep.IsFromU1 S Q ψ`) is the avatar of the inverse of the base change of a
weight-zero tame character `τ` of modulus `Q` (`NormOneTameCharacter.invAvatar`).

The character `ψ` induces a character `η` of `Cl_Q` (`IsFromU1.exists_u1ClassGroup_hom`). As `ψ`
is locally constant on a compact group, its values are roots of unity, which `ι` reaches, so `η`
is `ι` of a complex character of finite order. Restricted to `U(1)(𝔸_f)`, a complex character of
`Cl_Q` of finite order kills the rational points and the principal level of `Q`, so it comes from a
tame character of modulus `Q`
(`NormOneTameCharacter.exists_apply_ideleDivConj_ofFiniteIdele`).
The Galois character is then the avatar of the inverse of that tame character.

The roadmap states this for an auxiliary set `Q` for the bad places and `S` the places above `p`;
neither assumption is needed here, as the modulus of `NormOneTameCharacter` carries no side
conditions.

## Main results

* `TauCeti.GaloisRep.IsFromU1.exists_invAvatar_eq`: a character that comes from `U(1)` for `S`
  and `Q` is `τ.invAvatar ι` for a tame character `τ` of modulus `Q`.

## Provenance

Adapted from `New.Selmer.exists_tameChar_invAvatar_eq` in
`grh/src/New/Congruences/Selmer/ClassSums.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the idele character is restricted to `U(1)(𝔸)`
and factored through the quotient by `rationalU1 ⊔ integralU1 I`, and the tame character is
`New.Selmer.tameCharOfAuxiliary`, which needs `I` auxiliary for the bad places. Here the character
of `Cl_Q` from `IsFromU1.exists_u1ClassGroup_hom` is read as a tame character through
`NormOneTameCharacter.exists_apply_ideleDivConj_ofFiniteIdele`, and the passage
from `ℚ_pᵃˡᵍ` to `ℂ` goes through the roots of unity instead of an isomorphism `ℂ ≃ ℚ_pᵃˡᵍ`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace GaloisRep.IsFromU1

/-- **Characters that come from `U(1)` are avatars of tame characters.** If `ψ : G_E → ℚ_pᵃˡᵍ`
comes from `U(1)` for `S` and `Q`, then for every `ι : ℂ →+* ℚ_pᵃˡᵍ` there is a weight-zero tame
character `τ` of modulus `Q` with `ψ = τ.invAvatar ι`, the avatar of the inverse of the base change
of `τ` to `E`. -/
theorem exists_invAvatar_eq {p : ℕ} [Fact p.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {ψ : Field.absoluteGaloisGroup E →* PadicAlgCl p}
    (hψ : IsFromU1 S Q ψ) (ι : ℂ →+* PadicAlgCl p) :
    ∃ τ : NormOneTameCharacter (maximalRealSubfield E) E Q,
      ∀ g, (τ.invAvatar ι g : PadicAlgCl p) = ψ g := by
  obtain ⟨η, hη⟩ := hψ.exists_u1ClassGroup_hom
  -- The values of `ψ` form a finite group, of order `n`.
  let ψu := ψ.toHomUnits
  have : Finite ψu.range := Set.Finite.to_subtype <| by
    refine Set.Finite.of_finite_image ?_ Units.val_injective.injOn
    rw [MonoidHom.coe_range, ← Set.range_comp]
    exact hψ.isLocallyConstant.range_finite
  have : NeZero (Nat.card ψu.range) := ⟨Nat.card_pos.ne'⟩
  -- So the values of `η⁻¹` are `n`-th roots of unity, which come from `ℂ` through `ι`.
  have hroots (c) : (η.toHomUnits c)⁻¹ ∈ rootsOfUnity (Nat.card ψu.range) (PadicAlgCl p) := by
    obtain ⟨y, rfl, hg⟩ := isGaloisLift_iff.1 (isGaloisLift_galoisLift _) c
    have h := congrArg Subtype.val
      (pow_card_eq_one' (G := ψu.range) (x := ⟨_, ⟨galoisLift _ (divConjClass Q y), rfl⟩⟩))
    refine inv_mem ((mem_rootsOfUnity _ _).2 (Units.ext ?_))
    rw [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, hη y _ hg, Units.val_one]
    simpa [ψu] using congrArg Units.val h
  have hζ : (primitiveRoots (Nat.card ψu.range) ℂ).Nonempty :=
    ⟨_, (mem_primitiveRoots (NeZero.pos _)).2 (Complex.isPrimitiveRoot_exp _ (NeZero.ne _))⟩
  let e := rootsOfUnityEquivOfPrimitiveRoots ι.injective hζ
  let χ : U1ClassGroup (Q : Set (HeightOneSpectrum (𝓞 E))) →* ℂˣ :=
    (rootsOfUnity _ ℂ).subtype.comp (e.symm.toMonoidHom.comp
      (η.toHomUnits⁻¹.codRestrict _ hroots))
  have hχ (c) : ι (χ c : ℂ) = (η c)⁻¹ := by
    have h := rootsOfUnityEquivOfPrimitiveRoots_symm_apply ι.injective hζ ⟨_, hroots c⟩
    rw [Units.val_inv_eq_inv_val, MonoidHom.coe_toHomUnits] at h
    exact h
  obtain ⟨τ, hτ⟩ := NormOneTameCharacter.exists_apply_ideleDivConj_ofFiniteIdele χ
    ((Set.finite_range (rootsOfUnity _ ℂ).subtype).subset fun _ ⟨c, hc⟩ ↦ ⟨_, hc⟩)
  refine ⟨τ, fun g ↦ ?_⟩
  obtain ⟨y, hy⟩ := surjective_finiteIdeleArtinMap E (g : Field.absoluteGaloisGroupAbelianization E)
  rw [τ.coe_invAvatar_apply_of_mk_eq ι hy.symm, finitePart_apply, ofNormOneHom_apply_mk,
    NormOneTameCharacter.coe_automorphicCharacter_apply, hτ, hχ, inv_inv, hη y g hy.symm]

end GaloisRep.IsFromU1

end TauCeti
