/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.QuantumGroups.QuantumInteger.TensorString.Ladder

/-!
# Transport of tensor ladders

A linear equivalence `e` maps a tensor ladder for two operators to one for their conjugates by `e`.

## Main results

* `TauCeti.IsTensorLadder.map`: the transported ladder.

The divided powers of the conjugate operators are given by
`LinearEquiv.quantumDividedPower_conjAlgEquiv_apply`, and the extremal vectors of the transported
ladder by `LinearMap.extremalVector_map`.
-/

public section

open _root_.Module

namespace TauCeti

variable {K P P' : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
  {Q : K} {l m : ℕ} {p : ℕ → ℕ → P} {F E : End K P}

/-- A linear equivalence maps a tensor ladder to a tensor ladder for the conjugate operators. -/
theorem IsTensorLadder.map (h : IsTensorLadder Q l m p F E) (e : P ≃ₗ[K] P') :
    IsTensorLadder Q l m (fun a b => e (p a b)) (e.conjAlgEquiv K F) (e.conjAlgEquiv K E) where
  raising := isTensorStringRaising_iff.2 fun a b => by
    simp [LinearEquiv.conjAlgEquiv_apply, isTensorStringRaising_iff.1 h.raising a b]
  lowering := isTensorStringLowering_iff.2 fun a b => by
    have h1 := isTensorStringLowering_iff.1 h.lowering a b
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, h1, map_add]
    congr 1 <;> split_ifs <;> simp
  eq_zero a b hab := by simp [h.eq_zero a b hab]
  linearIndepOn := by
    have h1 := LinearIndependent.map' h.linearIndepOn e.toLinearMap (LinearEquiv.ker e)
    simpa only [LinearIndepOn, Function.comp_def, LinearEquiv.coe_toLinearMap] using h1

end TauCeti
