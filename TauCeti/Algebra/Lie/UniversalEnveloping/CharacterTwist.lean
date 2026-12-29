/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CharacterTwist
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite

/-!
# The enveloping algebra and twists by a character

A character `χ` of a Lie algebra `L` gives an automorphism of the enveloping algebra `U(L)`,
determined by `x ↦ x + χ x` for `x ∈ L`. An element `u` acts on the twist of a Lie module `M` by `χ`
as its image under this automorphism acts on `M`. The automorphism preserves the centre of `U(L)`,
so a vector is finite under the centre in the twist exactly when it is so in `M`.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.characterShift χ`: the automorphism `x ↦ x + χ x` of `U(L)`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.ofTwist_representation`: the action of `U(L)` on a twist.
* `TauCeti.UniversalEnvelopingAlgebra.isCenterFinite_toTwist_iff`: twisting preserves the vectors
  finite under the centre.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open LieAlgebra LieCharacterTwist
open _root_.UniversalEnvelopingAlgebra (ι lift lift_ι_apply hom_ext)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

attribute [local instance] isLieAbelian_of_commRing

/-- The algebra endomorphism of `U(L)` extending `x ↦ x + χ x`. -/
private noncomputable def shiftHom (χ : LieCharacter R L) : U →ₐ[R] U :=
  lift R
    { toLinearMap := (ι R : L →ₗ⁅R⁆ U).toLinearMap + (Algebra.linearMap R U).comp χ.toLinearMap
      map_lie' := fun {x y} ↦ by
        have h := Algebra.commutes (χ x) (ι R y : U)
        have h' := Algebra.commutes (χ y) (ι R x : U)
        have h'' := Algebra.commutes (χ x) (algebraMap R U (χ y))
        simp only [LieHom.coe_toLinearMap, LinearMap.toFun_eq_coe, LinearMap.add_apply,
          LinearMap.comp_apply, Algebra.linearMap_apply, lieCharacter_apply_lie, map_zero,
          add_zero, LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_add, add_mul, h, h',
          h'']
        abel }

private theorem shiftHom_ι (χ : LieCharacter R L) (x : L) :
    shiftHom χ (ι R x) = ι R x + algebraMap R U (χ x) := by
  rw [shiftHom, lift_ι_apply]
  rfl

private theorem shiftHom_comp (χ ψ : LieCharacter R L) :
    (shiftHom χ).comp (shiftHom ψ) = shiftHom (χ + ψ) :=
  hom_ext R <| LieHom.ext fun x ↦ by
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply, shiftHom_ι, map_add,
      AlgHom.commutes, add_apply, add_assoc]

private theorem shiftHom_zero : shiftHom (0 : LieCharacter R L) = AlgHom.id R U :=
  hom_ext R <| LieHom.ext fun x ↦ by
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, shiftHom_ι, zero_apply, map_zero,
      add_zero, AlgHom.id_apply]

/-- **The automorphism of `U(L)` attached to a character `χ` of `L`**, given by `x ↦ x + χ x` on
`L`. -/
noncomputable def characterShift (χ : LieCharacter R L) : U ≃ₐ[R] U :=
  .ofAlgHom (shiftHom χ) (shiftHom (-χ))
    (by rw [shiftHom_comp, add_neg_cancel, shiftHom_zero])
    (by rw [shiftHom_comp, neg_add_cancel, shiftHom_zero])

-- The `simp`-normal form is `characterShift_ι'`, since `simp` unfolds `ι` through `ι_apply`.
/-- The automorphism attached to `χ` sends a generator `x ∈ L` to `x + χ x`. -/
theorem characterShift_ι (χ : LieCharacter R L) (x : L) :
    characterShift χ (ι R x) = ι R x + algebraMap R U (χ x) :=
  shiftHom_ι χ x

/-- The form of `characterShift_ι` in which `simp` has unfolded the generators. -/
@[simp]
theorem characterShift_ι' (χ : LieCharacter R L) (x : L) :
    characterShift χ (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) =
      _root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x) +
        algebraMap R U (χ x) := by
  simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using characterShift_ι χ x

@[simp]
theorem characterShift_zero : characterShift (0 : LieCharacter R L) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective shiftHom_zero

/-- The automorphisms attached to characters compose as the characters add. -/
theorem characterShift_trans (χ ψ : LieCharacter R L) :
    (characterShift χ).trans (characterShift ψ) = characterShift (χ + ψ) :=
  AlgEquiv.coe_toAlgHom_injective <| (shiftHom_comp ψ χ).trans (by rw [add_comm]; rfl)

@[simp]
theorem characterShift_symm (χ : LieCharacter R L) :
    (characterShift χ).symm = characterShift (-χ) :=
  AlgEquiv.coe_toAlgHom_injective rfl

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {χ : LieCharacter R L}

/-- **The action of `U(L)` on the twist by `χ`** is the action on `M` through the automorphism
`x ↦ x + χ x`. -/
theorem ofTwist_representation (u : U) (m : LieCharacterTwist χ M) :
    ofTwist (representation R L (LieCharacterTwist χ M) u m) =
      representation R L M (characterShift χ u) (ofTwist m) := by
  induction u using induction_ι generalizing m with
  | ι x =>
    rw [characterShift_ι, representation_ι_apply, map_add, LinearMap.add_apply,
      representation_ι_apply, AlgHom.commutes, Module.algebraMap_end_apply, ofTwist_lie]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ofTwist_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

/-- **A vector is finite under the centre of `U(L)` in the twist exactly when it is so in `M`.** -/
@[simp]
theorem isCenterFinite_toTwist_iff {m : M} :
    IsCenterFinite R L (toTwist χ m) ↔ IsCenterFinite R L m := by
  let σ := Subalgebra.centerCongr (characterShift χ)
  let e := LieCharacterTwist.linearEquiv χ M
  constructor <;> intro h
  · rw [← ofTwist_toTwist (χ := χ) m, ← linearEquiv_apply]
    refine h.map_of_intertwining e.toLinearMap σ.surjective fun z ↦ ?_
    simp only [e, LinearEquiv.coe_toLinearMap, linearEquiv_apply, centralAction_apply]
    exact ofTwist_representation _ _
  · rw [← linearEquiv_symm_apply]
    refine h.map_of_intertwining e.symm.toLinearMap σ.symm.surjective fun z ↦ ?_
    simp only [e, LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply, centralAction_apply]
    refine ofTwist_injective ((ofTwist_representation _ _).trans ?_).symm
    have h' : characterShift χ (σ.symm z : U) = z :=
      congrArg Subtype.val (σ.apply_symm_apply z)
    rw [h']

end TauCeti.UniversalEnvelopingAlgebra
