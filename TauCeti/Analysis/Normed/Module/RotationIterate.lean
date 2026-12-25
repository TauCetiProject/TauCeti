/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Iterates of a linear map acting by a rotation

Let `L` be a real-linear map and `u`, `v` vectors on which `L` acts by the rotation by `θ`:
`L u = cos θ • u - sin θ • v` and `L v = sin θ • u + cos θ • v`. On the complexification this says
`L (u + i v) = e^{iθ} (u + i v)`. Then the iterate `Lⁿ` acts on `u`, `v` by the rotation by `nθ`
(`TauCeti.iterate_apply_eq_rotation`), so in a seminormed space the orbits of `u` and `v` have
norm at most `‖u‖ + ‖v‖` (`TauCeti.norm_iterate_le_of_apply_eq_rotation`). A left inverse of `L`
acts on `u`, `v` by the rotation by `-θ` (`TauCeti.apply_eq_rotation_neg_of_leftInverse`).
-/

public section

namespace TauCeti

open Function

variable {G M : Type*}

/-- **Iterates of a rotation.** If a linear map `L` acts on `u`, `v` by the rotation by `θ`, then
its `n`-th iterate acts on them by the rotation by `nθ`. -/
theorem iterate_apply_eq_rotation [AddCommGroup M] [Module ℝ M] [FunLike G M M]
    [LinearMapClass G ℝ M M] (L : G) {u v : M} {θ : ℝ}
    (hu : L u = Real.cos θ • u - Real.sin θ • v) (hv : L v = Real.sin θ • u + Real.cos θ • v)
    (n : ℕ) :
    (⇑L)^[n] u = Real.cos (n * θ) • u - Real.sin (n * θ) • v ∧
      (⇑L)^[n] v = Real.sin (n * θ) • u + Real.cos (n * θ) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, ih.2, map_sub, map_add]
    simp only [map_smul, hu, hv]
    simp only [Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
    constructor <;> module

/-- **The inverse of a rotation.** If a linear map `L` acts on `u`, `v` by the rotation by `θ`, then
every left inverse `L'` of `L` acts on them by the rotation by `-θ`. -/
theorem apply_eq_rotation_neg_of_leftInverse [AddCommGroup M] [Module ℝ M] [FunLike G M M]
    [LinearMapClass G ℝ M M] (L : G) {L' : M → M} (hL' : LeftInverse L' L) {u v : M} {θ : ℝ}
    (hu : L u = Real.cos θ • u - Real.sin θ • v) (hv : L v = Real.sin θ • u + Real.cos θ • v) :
    L' u = Real.cos (-θ) • u - Real.sin (-θ) • v ∧
      L' v = Real.sin (-θ) • u + Real.cos (-θ) • v := by
  constructor
  · rw [← hL' (Real.cos (-θ) • u - Real.sin (-θ) • v), Real.cos_neg, Real.sin_neg, map_sub,
      map_smul, map_smul, hu, hv]
    congr 1
    linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ).symm • u
  · rw [← hL' (Real.sin (-θ) • u + Real.cos (-θ) • v), Real.cos_neg, Real.sin_neg, map_add,
      map_smul, map_smul, hu, hv]
    congr 1
    linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ).symm • v

/-- **Orbits under a rotation are bounded.** If a linear map `L` acts on `u`, `v` by the rotation
by `θ`, then every iterate of `L` maps `u` and `v` to vectors of norm at most `‖u‖ + ‖v‖`. -/
theorem norm_iterate_le_of_apply_eq_rotation [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    [FunLike G M M] [LinearMapClass G ℝ M M] (L : G) {u v : M} {θ : ℝ}
    (hu : L u = Real.cos θ • u - Real.sin θ • v) (hv : L v = Real.sin θ • u + Real.cos θ • v)
    (n : ℕ) : ‖(⇑L)^[n] u‖ ≤ ‖u‖ + ‖v‖ ∧ ‖(⇑L)^[n] v‖ ≤ ‖u‖ + ‖v‖ := by
  obtain ⟨h₁, h₂⟩ := iterate_apply_eq_rotation L hu hv n
  have hc := Real.abs_cos_le_one (n * θ)
  have hs := Real.abs_sin_le_one (n * θ)
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  rw [h₁, h₂]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr <;> nlinarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr <;> nlinarith

end TauCeti
