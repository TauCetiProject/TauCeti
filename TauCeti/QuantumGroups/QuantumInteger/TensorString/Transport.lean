/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.TensorString.Ladder

/-!
# Transport of tensor ladders

An injective linear map `f` sends a tensor ladder for two operators to one for any two operators
that `f` intertwines with them. For a linear equivalence these can be the conjugate operators.

## Main results

* `TauCeti.IsTensorLadder.map`: the image of a tensor ladder.

By `LinearMap.map_quantumDividedPower_smul`, `f` also intertwines the divided powers of the
operators. The extremal vectors of the image are given by `LinearMap.extremalVector_map`, and the
flipped family of the image by `LinearMap.flipLadder_map`.
-/

public section

open _root_.Module

namespace TauCeti

variable {K P P' : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
  {Q : K} {l m : ℕ} {p : ℕ → ℕ → P} {F E : End K P} {F' E' : End K P'}

/-- An injective linear map that intertwines `F` with `F'` and `E` with `E'` sends a tensor ladder
for `F` and `E` to one for `F'` and `E'`. -/
theorem IsTensorLadder.map (h : IsTensorLadder Q l m p F E) (f : P →ₗ[K] P')
    (hf : Function.Injective f) (hF : F' ∘ₗ f = f ∘ₗ F) (hE : E' ∘ₗ f = f ∘ₗ E) :
    IsTensorLadder Q l m (fun a b => f (p a b)) F' E' where
  isTensorStringF := isTensorStringF_iff.2 fun a b => by
    rw [← LinearMap.comp_apply, hF, LinearMap.comp_apply, isTensorStringF_iff.1 h.isTensorStringF,
      map_add, map_smul, map_smul]
  isTensorStringE := isTensorStringE_iff.2 fun a b => by
    rw [← LinearMap.comp_apply, hE, LinearMap.comp_apply, isTensorStringE_iff.1 h.isTensorStringE,
      map_add]
    congr 1 <;> split_ifs <;> simp
  eq_zero a b hab := by simp [h.eq_zero a b hab]
  linearIndepOn := h.linearIndepOn.map' f (LinearMap.ker_eq_bot.2 hf)

end TauCeti
