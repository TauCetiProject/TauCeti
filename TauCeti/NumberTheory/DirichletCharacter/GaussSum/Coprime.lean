/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel

import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.NumberTheory.GaussSum.Prod
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Gauss sums at a product of coprime levels

`DirichletCharacter.gaussSum_mul_of_coprime` factors the standard Gauss sum of a character
assembled by `DirichletCharacter.coprimeLevelEquiv`. The two coprime-level factors of the
additive character are shifted by inverse residues, by
`ZMod.stdAddChar_compAddMonoidHom_chineseRemainder_symm`. The shifts account for the character
values multiplying the product of the two Gauss sums.
-/

public section

namespace DirichletCharacter

/-- The standard Gauss sum at a product of coprime nonzero levels is the product of the
two standard Gauss sums, multiplied by each character's value at the other level. -/
theorem gaussSum_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) (h : m.Coprime n) :
    gaussSum (coprimeLevelEquiv h (χ, ψ)) ZMod.stdAddChar =
      (χ (n : ZMod m) * ψ (m : ZMod n)) *
        (gaussSum χ ZMod.stdAddChar * gaussSum ψ ZMod.stdAddChar) := by
  let e := ZMod.chineseRemainder h
  let ξ := coprimeLevelEquiv h (χ, ψ)
  let u := ZMod.unitOfCoprime n h.symm
  let v := ZMod.unitOfCoprime m h
  have hadd (x : ZMod (m * n)) :
      ZMod.stdAddChar x =
        (ZMod.stdAddChar.mulShift (↑u⁻¹ : ZMod m)) (e x).1 *
          (ZMod.stdAddChar.mulShift (↑v⁻¹ : ZMod n)) (e x).2 := by
    have hcrt := congrArg (fun θ : AddChar (ZMod m × ZMod n) ℂ ↦ θ (e x))
      (ZMod.stdAddChar_compAddMonoidHom_chineseRemainder_symm h)
    simpa only [AddChar.compAddMonoidHom_apply, AddChar.coprodEquiv_apply,
      AddEquiv.coe_toAddMonoidHom, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv,
      e, RingEquiv.symm_apply_apply, ← ZMod.inv_coe_unit, u, v, ZMod.coe_unitOfCoprime] using hcrt
  have hsplit :
      gaussSum ξ ZMod.stdAddChar =
        gaussSum χ (ZMod.stdAddChar.mulShift (↑u⁻¹ : ZMod m)) *
          gaussSum ψ (ZMod.stdAddChar.mulShift (↑v⁻¹ : ZMod n)) :=
    ξ.gaussSum_eq_mul_of_equiv _ e.toEquiv
      (fun x ↦ by
        simpa only [e, RingEquiv.symm_apply_apply, RingEquiv.toEquiv_eq_coe,
          RingEquiv.coe_toEquiv] using
          coprimeLevelEquiv_apply_chineseRemainder_symm χ ψ h (e x)) hadd
  rw [hsplit, gaussSum_mulShift_eq χ _ u⁻¹, gaussSum_mulShift_eq ψ _ v⁻¹]
  simp only [MulChar.inv_apply_coe, inv_inv, u, v, ZMod.coe_unitOfCoprime, mul_mul_mul_comm]

end DirichletCharacter
