/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
public import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut

/-!
# The action of a sign through the opposition automorphism

Let `P` be a finite reduced crystallographic root pairing with a base `b`. The opposition
automorphism `δ = -w₀` (`RootPairing.oppositionAut`) is an involution which preserves `b`, so it
gives an action of `ℤˣ = {1, -1}` on the based root pairing `(P, b)` in which `-1` acts by `δ`.
Composed with a character `ε : Γ →* ℤˣ` it gives an action of `Γ`. For the root datum of `GL_n` and
the quadratic character `ε` of a separable quadratic extension `E / F`, this is the action of the
Galois group of `F` on the based root datum of the quasi-split unitary group of `E / F` in `n`
variables.

The dual of this action is the action of the same kind on the dual based root pairing.

## Main definitions

* `RootPairing.Base.oppositionAction`: the action of `ℤˣ` in which `-1` acts by the opposition
  automorphism.

## Main results

* `RootPairing.autFlip_oppositionAut`: the opposition automorphism of the dual is the dual of the
  opposition automorphism.
* `RootPairing.Base.dualGaloisAction_oppositionAction`: the dual of the action of a sign.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Example 7.1.10.
* A. Borel, *Automorphic L-functions*, §1.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The dual of the automorphism `-1` of a root pairing is the automorphism `-1` of the dual. -/
@[simp]
theorem Equiv.autFlip_neg (P : RootPairing ι R M N) :
    Equiv.autFlip P (Equiv.neg P) = Equiv.neg P.flip :=
  Equiv.weightHom_injective P.flip <| LinearEquiv.ext fun y ↦ by simp

variable {P : RootPairing ι R M N}
  [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The opposition automorphism of the dual root pairing** is the dual of the opposition
automorphism. -/
@[simp]
theorem autFlip_oppositionAut (b : P.Base) [P.flip.IsReduced] :
    Equiv.autFlip P (oppositionAut P b) = oppositionAut P.flip b.flip := by
  refine (eq_oppositionAut_iff_neg_mul_mem_weylGroup P.flip b.flip
    (Base.autFlip_mem_basedAut_flip_iff.mpr (oppositionAut_mem_basedAut P b))).mpr ?_
  rw [← Equiv.autFlip_neg, ← map_mul, neg_mul_oppositionAut, Equiv.autFlip_mem_weylGroup_iff]
  exact (longestElement P b).property

namespace Base

variable (b : P.Base)

/-- **The action of a sign on a based root pairing through the opposition automorphism**: `-1`
acts by `-w₀`. -/
noncomputable def oppositionAction : ℤˣ →* b.basedAut :=
  intUnitsHomOfMulSelfEqOne ⟨oppositionAut P b, oppositionAut_mem_basedAut P b⟩
    (Subtype.ext (oppositionAut_mul_self P b))

/-- The sign `-1` acts by the opposition automorphism. The sign `1` acts trivially by `map_one`. -/
@[simp]
theorem oppositionAction_neg_one :
    b.oppositionAction (-1) = ⟨oppositionAut P b, oppositionAut_mem_basedAut P b⟩ :=
  intUnitsHomOfMulSelfEqOne_neg_one _ _

/-- The dual of the automorphism of a sign is the automorphism of the same sign for the dual
base. -/
@[simp]
theorem basedAutFlip_oppositionAction [P.flip.IsReduced] (u : ℤˣ) :
    b.basedAutFlip (b.oppositionAction u) = b.flip.oppositionAction u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, map_one, map_one]
  · refine Subtype.ext ?_
    rw [oppositionAction_neg_one, oppositionAction_neg_one, coe_basedAutFlip_apply,
      autFlip_oppositionAut]

/-- **The dual of the action of a sign** through the opposition automorphism is the action of a sign
through the opposition automorphism of the dual. With `RootPairing.Base.dualGaloisAction_comp` this
also gives the dual of an action through a character with values in `ℤˣ`. -/
@[simp]
theorem dualGaloisAction_oppositionAction [P.flip.IsReduced] :
    b.dualGaloisAction b.oppositionAction = b.flip.oppositionAction := by
  ext1 u
  rw [dualGaloisAction_apply, basedAutFlip_oppositionAction]

/-- The action of a sign on a transported base is the transported action. -/
theorem coe_oppositionAction_map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} [Finite ι₂]
    [Q.IsCrystallographic] [Q.IsReduced] (e : P.Equiv Q) (u : ℤˣ) :
    ((b.map e).oppositionAction u : Q.Aut) = e.autCongr (b.oppositionAction u : P.Aut) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, map_one, OneMemClass.coe_one, OneMemClass.coe_one, map_one]
  · rw [oppositionAction_neg_one, oppositionAction_neg_one]
    exact oppositionAut_map P b e

end Base

end RootPairing
