/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Semilinear iterates on the elementary basis of linear maps

When the same iterate acts diagonally on two bases, compatibility with evaluation determines
its action on the elementary maps between them.
-/

public section

open Function Module

namespace LinearMap

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module L W] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W}
  {H : (V →ₗ[L] W) →ₛₗ[σ] (V →ₗ[L] W)}

/-- An elementary map from a source basis vector of exponent `a` to a target basis vector
of exponent `b` has exponent `b - a` in the internal Hom. -/
theorem iterate_basis_linearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {π : L} (hπ : π ≠ 0)
    (hH : ∀ f x, H f (Φ x) = Ψ (f x))
    (e : Basis ι L V) (f : Basis κ L W) {n : ℕ} {a : ι → ℤ} {b : κ → ℤ}
    (he : ∀ i, Φ^[n] (e i) = π ^ a i • e i)
    (hf : ∀ j, Ψ^[n] (f j) = π ^ b j • f j) (p : κ × ι) :
    H^[n] (e.linearMap f p) = π ^ (b p.1 - a p.2) • e.linearMap f p := by
  apply e.ext
  intro i
  apply (smul_right_injective _ (zpow_ne_zero (a i) hπ))
  dsimp only
  have hiter (k : ℕ) (g : V →ₗ[L] W) (x : V) :
      (H^[k] g) (Φ^[k] x) = Ψ^[k] (g x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hH, ih, iterate_succ_apply']
  have h := hiter n (e.linearMap f p) (e i)
  rw [he, map_smul] at h
  rw [h, LinearMap.smul_apply, smul_smul, Basis.linearMap_apply_apply]
  by_cases hi : p.2 = i
  · subst i
    rw [ite_eq_left rfl, hf, ← zpow_add₀ hπ]
    congr 2
    omega
  · simp [hi, iterate_map_zero]

end LinearMap
