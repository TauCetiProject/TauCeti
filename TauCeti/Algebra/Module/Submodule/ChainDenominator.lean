/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.Ring.Subsemiring.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Clearing denominators along a chain

If a scalar times each edge maps the integral submodule at its source into that at its target,
the corresponding power of the scalar clears a composite. This works for chains of different
modules and for submodules that vary along the chain. Two such chains also give a common
denominator for a weighted sum of bilinear pairings of their endpoints.
-/

public section

namespace Submodule

/-- Clearing each edge by `d` clears the endpoint at step `j` by `d ^ j`. -/
theorem pow_smul_mem_of_chain {R : Type*} [Semiring R] {O : Subsemiring R} {m : ℕ}
    {V : Fin (m + 1) → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (L : ∀ j, Submodule O (V j)) (v : ∀ j, V j)
    (A : ∀ j : Fin m, V j.castSucc →ₗ[R] V j.succ) (d : R)
    (h₀ : v 0 ∈ L 0) (hv : ∀ j, v j.succ = A j (v j.castSucc))
    (hA : ∀ (j : Fin m) (w : V j.castSucc), w ∈ L j.castSucc → d • A j w ∈ L j.succ)
    (j : Fin (m + 1)) : d ^ j.val • v j ∈ L j := by
  induction j using Fin.induction with
  | zero => simpa using h₀
  | succ j ih =>
    simpa only [Fin.val_succ, Fin.val_castSucc, pow_succ', mul_smul, map_smul, hv] using
      hA j (d ^ j.val • v j.castSucc) ih

/-- If `d` clears each edge of both chains, and `a` clears the pairing of integral
endpoints, then `a * d ^ (2 * m)` clears the weighted sum of pairings. The coefficients
of the sum must be integral, but the same denominator works for every finite sum. -/
theorem mul_pow_mul_sum_pairing_mem_of_chain {R : Type*} [CommSemiring R] {O : Subsemiring R}
    {m : ℕ} {V : Bool → Fin (m + 1) → Type*} [∀ z j, AddCommMonoid (V z j)]
    [∀ z j, Module R (V z j)] {I : Type*} (s : Finset I)
    (L : I → ∀ z j, Submodule O (V z j)) (v : I → ∀ z j, V z j)
    (A : I → ∀ z, ∀ j : Fin m, V z j.castSucc →ₗ[R] V z j.succ)
    (B : I → V false (Fin.last m) →ₗ[R] V true (Fin.last m) →ₗ[R] R)
    (c : I → R) (a d : R) (hc : ∀ i ∈ s, c i ∈ O)
    (h₀ : ∀ i ∈ s, ∀ z, v i z 0 ∈ L i z 0)
    (hv : ∀ i ∈ s, ∀ z j, v i z j.succ = A i z j (v i z j.castSucc))
    (hA : ∀ i ∈ s, ∀ z (j : Fin m) (w : V z j.castSucc),
      w ∈ L i z j.castSucc → d • A i z j w ∈ L i z j.succ)
    (hB : ∀ i ∈ s, ∀ u ∈ L i false (Fin.last m), ∀ w ∈ L i true (Fin.last m), a * B i u w ∈ O) :
    (a * d ^ (2 * m)) * (∑ i ∈ s, c i * B i (v i false (Fin.last m)) (v i true (Fin.last m))) ∈
      O := by
  rw [Finset.mul_sum]
  refine O.sum_mem fun i hi ↦ ?_
  have hend (z : Bool) : d ^ m • v i z (Fin.last m) ∈ L i z (Fin.last m) :=
    Submodule.pow_smul_mem_of_chain (L i z) (v i z) (A i z) d (h₀ i hi z) (hv i hi z)
      (hA i hi z) (Fin.last m)
  have h := O.mul_mem (hc i hi) (hB i hi _ (hend false) _ (hend true))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  convert h using 1
  rw [two_mul, pow_add]
  ring

end Submodule
