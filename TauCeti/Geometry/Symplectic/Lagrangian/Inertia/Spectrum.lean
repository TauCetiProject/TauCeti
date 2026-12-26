/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectrum of the inertia form in line coordinates

The coordinates are coefficients of three chosen generators. Rescaling a generator can
change the eigenvalues. Both graph calculations retain the pairing as a scale factor.
The factorizations exhibit the double eigenvalue and the simple eigenvalue separately.
-/

public section

open Matrix Polynomial

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)

/-- Symmetric matrix of the inertia form pulled back along the three generators. -/
noncomputable def inertiaLineMatrix (u v w : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, σ u v / 2, σ w u / 2;
    σ u v / 2, 0, σ v w / 2;
    σ w u / 2, σ v w / 2, 0]

/-- The matrix computes the inertia form even when some generators vanish. -/
theorem dotProduct_inertiaLineMatrix_mulVec (u v w : V) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (σ.inertiaLineMatrix u v w *ᵥ x) =
      σ.inertiaForm (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ w)
        (⟨x 0 • u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩,
         ⟨x 1 • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩,
         ⟨x 2 • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩) := by
  simp only [mulVec, vec3_dotProduct]
  simp [inertiaForm_apply, inertiaLineMatrix, map_smul]
  ring

/-- Only the cyclic product of the three pairings contributes to the constant term. -/
theorem charpoly_inertiaLineMatrix (u v w : V) :
    (σ.inertiaLineMatrix u v w).charpoly =
      X ^ 3 - (C (σ u v / 2) ^ 2 + C (σ v w / 2) ^ 2 + C (σ w u / 2) ^ 2) * X -
        2 * C (σ u v / 2) * C (σ v w / 2) * C (σ w u / 2) := by
  simp [charpoly, det_fin_three, inertiaLineMatrix]
  ring

/-- For the graph of the positive quadratic, a pairing of 1 gives eigenvalues −½, −½ and 1. -/
theorem charpoly_inertiaLineMatrix_add (v w : V) :
    (σ.inertiaLineMatrix v w (w + v)).charpoly =
      (X + C (σ v w / 2)) ^ 2 * (X - C (σ v w)) := by
  rw [charpoly_inertiaLineMatrix]
  simp only [map_add, LinearMap.add_apply, self_eq_zero, ← σ.neg_eq v w, zero_add, add_zero,
    neg_div, map_neg]
  rw [show C (σ v w) = 2 * C (σ v w / 2) by rw [two_mul, ← map_add, add_halves]]
  ring

/-- For the graph of the negative quadratic, a pairing of 1 gives eigenvalues ½, ½ and −1. -/
theorem charpoly_inertiaLineMatrix_sub (v w : V) :
    (σ.inertiaLineMatrix v w (w - v)).charpoly =
      (X - C (σ v w / 2)) ^ 2 * (X + C (σ v w)) := by
  rw [charpoly_inertiaLineMatrix]
  simp only [map_sub, LinearMap.sub_apply, self_eq_zero, ← σ.neg_eq v w, zero_sub, sub_zero,
    neg_neg, neg_div, map_neg]
  rw [show C (σ v w) = 2 * C (σ v w / 2) by rw [two_mul, ← map_add, add_halves]]
  ring

end TauCeti.SymplecticForm
