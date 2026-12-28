/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.BackwardDiff

/-!
# Forward differences of reflected functions

For a function `f` on an additive commutative group and a centre `c`, the reflection
`y ↦ f (c - y)` turns forward differences into backward differences:
`Δ_h (f (c - ·)) (x) = f (c - x - h) - f (c - x) = -∇_h f (c - x)`. Iterating, the `m`-th forward
difference of the reflection is `(-1) ^ m` times the reflection of the `m`-th backward difference
of `f`, and so, by `TauCeti.bwdDiff_iter_eq_fwdDiff_iter_sub`, `(-1) ^ m` times the `m`-th forward
difference of `f` at the point `c - x - m h`.

This is how the antipode `x ↦ -x` of a group of the form `ℤ_pᶥ` acts on Mahler coefficients: the
coefficients of `x ↦ f (-x)` are values of iterated forward differences of `f`.

## Main results

* `TauCeti.fwdDiff_iter_comp_sub_left_eq_bwdDiff_iter`:
  `Δ_hᵐ (f (c - ·)) (x) = (-1) ^ m ∇_hᵐ f (c - x)`.
* `TauCeti.fwdDiff_iter_comp_sub_left`: `Δ_hᵐ (f (c - ·)) (x) = (-1) ^ m Δ_hᵐ f (c - x - m h)`.
-/

public section

open scoped fwdDiff

namespace TauCeti

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- The iterated forward difference of the reflection `y ↦ f (c - y)` is, up to the sign
`(-1) ^ m`, the reflection of the iterated backward difference of `f`:
`Δ_hᵐ (f (c - ·)) (x) = (-1) ^ m ∇_hᵐ f (c - x)`. -/
theorem fwdDiff_iter_comp_sub_left_eq_bwdDiff_iter (f : M → G) (c h : M) (m : ℕ) (x : M) :
    (Δ_[h]^[m] fun y ↦ f (c - y)) x = (-1 : ℤ) ^ m • (bwdDiff h)^[m] f (c - x) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hΔ : Δ_[h] (fun y ↦ f (c - y)) = (-1 : ℤ) • fun y ↦ bwdDiff h f (c - y) := by
      funext y
      rw [Pi.smul_apply, neg_one_zsmul, bwdDiff_apply, fwdDiff, neg_sub, sub_sub]
    rw [Function.iterate_succ_apply, hΔ, fwdDiff_iter_const_smul, Pi.smul_apply, ih, smul_smul,
      ← pow_succ', ← Function.iterate_succ_apply]

/-- The iterated forward difference of the reflection `y ↦ f (c - y)` is, up to the sign
`(-1) ^ m`, the iterated forward difference of `f` at the reflected point moved back by `m`
steps: `Δ_hᵐ (f (c - ·)) (x) = (-1) ^ m Δ_hᵐ f (c - x - m h)`. -/
theorem fwdDiff_iter_comp_sub_left (f : M → G) (c h : M) (m : ℕ) (x : M) :
    (Δ_[h]^[m] fun y ↦ f (c - y)) x = (-1 : ℤ) ^ m • Δ_[h]^[m] f (c - x - m • h) := by
  rw [fwdDiff_iter_comp_sub_left_eq_bwdDiff_iter, bwdDiff_iter_eq_fwdDiff_iter_sub]

end TauCeti
