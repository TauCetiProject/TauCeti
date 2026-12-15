/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuous linear maps vanishing along an exponential curve

Let `a` be an element of a complete normed algebra over `𝕂 = ℝ` or `ℂ`, and let `ℓ` be a
continuous linear map out of the algebra. Then `ℓ` vanishes at every point `exp (t • a)` of the
one-parameter group of `a` exactly when it vanishes at every power `a ^ k`. One direction is the
exponential series `exp (t • a) = ∑ₖ (k!)⁻¹ tᵏ • a ^ k`. For the other, it is enough that `ℓ`
vanishes at `exp (t • a)` for `t` in an open set `U` whose closure contains `0`, such as the
half-line `(0, ∞)`: the `k`-th derivative of `t ↦ ℓ (exp (t • a))` is
`t ↦ ℓ (a ^ k * exp (t • a))`, which vanishes on `U` and so, by continuity, at `t = 0`.

This is the analytic step in the characterization of controllability by a Gramian: a vector
orthogonal to `exp (t • A) * B` for all `t > 0` is orthogonal to every `A ^ k * B`.

## Main results

* `ContinuousLinearMap.map_exp_smul_eq_zero`: if `ℓ` vanishes at every power of `a`, it vanishes
  at every `exp (t • a)`.
* `ContinuousLinearMap.forall_map_exp_smul_eq_zero_iff`: for an open set `U` with `0` in its
  closure, `ℓ` vanishes at `exp (t • a)` for every `t ∈ U` if and only if it vanishes at every
  power of `a`.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: the proof of Theorem 5, p. 109.
-/

public section

open NormedSpace Set Filter
open scoped Nat

namespace ContinuousLinearMap

variable {𝕂 𝔸 F : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
  [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- A continuous linear map that vanishes at every power of `a` vanishes at every point
`exp (t • a)` of the one-parameter group of `a`. -/
theorem map_exp_smul_eq_zero (ℓ : 𝔸 →L[𝕂] F) {a : 𝔸} (h : ∀ k : ℕ, ℓ (a ^ k) = 0) (t : 𝕂) :
    ℓ (exp (t • a)) = 0 := by
  have hs := ℓ.hasSum (exp_series_hasSum_exp' (𝕂 := 𝕂) (t • a))
  have hterm : (fun k : ℕ ↦ ℓ ((k !⁻¹ : 𝕂) • (t • a) ^ k)) = 0 := by
    funext k
    rw [smul_pow, smul_smul, map_smul, h k, smul_zero, Pi.zero_apply]
  rw [hterm] at hs
  exact hs.unique hasSum_zero

/-- If `ℓ (exp (t • a))` vanishes for `t` in an open set `U`, then so does each
`ℓ (a ^ k * exp (t • a))`: it is the `k`-th derivative of `t ↦ ℓ (exp (t • a))`. -/
private theorem map_pow_mul_exp_smul_eq_zero (ℓ : 𝔸 →L[𝕂] F) {a : 𝔸} {U : Set 𝕂}
    (hU : IsOpen U) (h : ∀ t ∈ U, ℓ (exp (t • a)) = 0) (k : ℕ) :
    ∀ t ∈ U, ℓ (a ^ k * exp (t • a)) = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro t ht
    -- The derivative of `s ↦ ℓ (a ^ k * exp (s • a))`, a function vanishing near `t`.
    have hd : HasDerivAt (fun s : 𝕂 ↦ ℓ (a ^ k * exp (s • a)))
        (ℓ (a ^ k * (a * exp (t • a)))) t :=
      HasFDerivAt.comp_hasDerivAt t ℓ.hasFDerivAt
        (HasDerivAt.const_mul (a ^ k) (hasDerivAt_exp_smul_const' a t))
    have hzero : HasDerivAt (fun s : 𝕂 ↦ ℓ (a ^ k * exp (s • a))) 0 t :=
      (hasDerivAt_const t (0 : F)).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds ht) ih)
    rw [pow_succ, mul_assoc]
    exact hd.unique hzero

/-- A continuous linear map vanishes at `exp (t • a)` for every `t` in an open set `U` whose
closure contains `0` if and only if it vanishes at every power of `a`. For `U = (0, ∞)` this says
that `ℓ (exp (t • a)) = 0` for all `t > 0` if and only if `ℓ (a ^ k) = 0` for all `k`. -/
theorem forall_map_exp_smul_eq_zero_iff (ℓ : 𝔸 →L[𝕂] F) {a : 𝔸} {U : Set 𝕂} (hU : IsOpen U)
    (h0 : (0 : 𝕂) ∈ closure U) :
    (∀ t ∈ U, ℓ (exp (t • a)) = 0) ↔ ∀ k : ℕ, ℓ (a ^ k) = 0 := by
  refine ⟨fun h k ↦ ?_, fun h t _ ↦ ℓ.map_exp_smul_eq_zero h t⟩
  have hc : Continuous fun s : 𝕂 ↦ ℓ (a ^ k * exp (s • a)) :=
    ℓ.continuous.comp (continuous_const.mul (differentiable_exp_smul_const 𝕂 a).continuous)
  have hcl : (0 : 𝕂) ∈ {s | ℓ (a ^ k * exp (s • a)) = 0} :=
    closure_minimal (fun t ht ↦ map_pow_mul_exp_smul_eq_zero ℓ hU h k t ht)
      (isClosed_eq hc continuous_const) h0
  simpa using hcl

end ContinuousLinearMap
