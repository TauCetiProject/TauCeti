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

A linear map sends the extremal vectors of a family to those of the image family. A linear
equivalence `e` maps a tensor ladder for two operators to one for their conjugates by `e`.

## Main results

* `TauCeti.IsTensorLadder.map`: the transported ladder.
* `LinearMap.extremalVector_map`: the extremal vectors.

The divided powers of the conjugate operators are given by
`LinearEquiv.quantumDividedPower_conjAlgEquiv_apply`.
-/

public section

open Module

namespace TauCeti

variable {K P P' : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
  {Q : K} {l m k : ℕ} {p : ℕ → ℕ → P} {F E : End K P}

/-- The extremal vectors of the family `f (p a b)` are the images of those of `p a b`. -/
@[simp]
theorem _root_.LinearMap.extremalVector_map (f : P →ₗ[K] P') :
    extremalVector Q l m k (fun a b => f (p a b)) = f (extremalVector Q l m k p) := by
  simp [extremalVector_def]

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
