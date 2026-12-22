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

A linear equivalence `e` maps a tensor ladder for two operators to one for their conjugates by `e`,
and its extremal vectors to the extremal vectors.

## Main results

* `TauCeti.IsTensorLadder.map`: the transported ladder.
* `TauCeti.extremalVector_map`, `TauCeti.quantumDividedPower_conjAlgEquiv_apply`: the extremal
  vectors and the divided powers.
-/

public section

open Module

namespace TauCeti

variable {K P P' : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
  (e : P ≃ₗ[K] P') {Q : K} {l m k : ℕ} {p : ℕ → ℕ → P} {F E : End K P}

/-- The extremal vectors of the family `e (p a b)` are the images of those of `p a b`. -/
theorem extremalVector_map :
    extremalVector Q l m k (fun a b => e (p a b)) = e (extremalVector Q l m k p) := by
  simp [extremalVector_def]

/-- The divided powers of the conjugate of `F` by `e` send `e z` to `e (F^(n) z)`. -/
theorem quantumDividedPower_conjAlgEquiv_apply (n : ℕ) (z : P) :
    quantumDividedPower Q (e.conjAlgEquiv K F) n (e z) = e (quantumDividedPower Q F n z) := by
  rw [← map_quantumDividedPower, LinearEquiv.conjAlgEquiv_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- A linear equivalence maps a tensor ladder to a tensor ladder for the conjugate operators. -/
theorem IsTensorLadder.map (h : IsTensorLadder Q l m p F E) :
    IsTensorLadder Q l m (fun a b => e (p a b)) (e.conjAlgEquiv K F) (e.conjAlgEquiv K E) where
  F_apply a b := by simp [LinearEquiv.conjAlgEquiv_apply, h.F_apply a b]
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
