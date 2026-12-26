/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Index

/-!
# Spectrum of the inertia form in line coordinates

In coordinates given by three generators, each cyclic pairing contributes half its value
to two symmetric entries. For a vertical vector `u` and a horizontal vector `v` with
`σ u v = 1`, the graphs of the differentials of `±x²/2` have directions `v ± u`.
Their inertia matrices have opposite spectra, with a double root at `∓1/2`.
-/

public section

open Matrix Polynomial

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)

/-- Symmetric matrix of the inertia form pulled back along the three line generators. -/
noncomputable def inertiaMatrix (u v w : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, σ u v / 2, σ w u / 2;
     σ u v / 2, 0, σ v w / 2;
     σ w u / 2, σ v w / 2, 0]

/-- The entries are half the cyclic pairings off the diagonal and zero on it. -/
theorem inertiaMatrix_def (u v w : V) :
    σ.inertiaMatrix u v w =
      !![0, σ u v / 2, σ w u / 2;
         σ u v / 2, 0, σ v w / 2;
         σ w u / 2, σ v w / 2, 0] := (rfl)

/-- The inertia matrix is symmetric for any three generators. -/
theorem isSymm_inertiaMatrix (u v w : V) : (σ.inertiaMatrix u v w).IsSymm := by
  rw [inertiaMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Evaluation in generator coordinates, valid even when some generators vanish. -/
theorem dotProduct_inertiaMatrix_mulVec (u v w : V) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (σ.inertiaMatrix u v w *ᵥ x) =
      σ.inertiaForm (ℝ ∙ u) (ℝ ∙ v) (ℝ ∙ w)
        (⟨x 0 • u, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩,
         ⟨x 1 • v, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩,
         ⟨x 2 • w, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩) := by
  simp [inertiaForm_apply, inertiaMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The characteristic polynomial in terms of the three cyclic half-pairings. -/
theorem charpoly_inertiaMatrix (u v w : V) :
    (σ.inertiaMatrix u v w).charpoly =
      let a := C (σ u v / 2)
      let b := C (σ v w / 2)
      let c := C (σ w u / 2)
      X ^ 3 - (a ^ 2 + b ^ 2 + c ^ 2) * X - 2 * a * b * c := by
  simp [Matrix.charpoly, Matrix.det_fin_three, inertiaMatrix_def]
  ring

/-- When the third generator pairs with the vertical as the horizontal does, one
root splits off. This includes every graph direction of the form `v + t • u`. -/
theorem charpoly_inertiaMatrix_of_pairing {u v w : V} (h : σ w u = -σ u v) :
    (σ.inertiaMatrix u v w).charpoly =
      let a := C (σ u v / 2)
      let b := C (σ v w / 2)
      (X - b) * (X ^ 2 + b * X - 2 * a ^ 2) := by
  simp [charpoly_inertiaMatrix, h, neg_div]
  ring

/-- For the positive graph the simple root is the pairing and the double root is
minus half the pairing, with all three roots coinciding at zero for orthogonal axes. -/
theorem charpoly_inertiaMatrix_add (u v : V) :
    (σ.inertiaMatrix u v (v + u)).charpoly =
      (X - C (σ u v)) * (X + C (σ u v / 2)) ^ 2 := by
  have h : σ v u = -σ u v := (σ.neg_eq u v).symm
  have he : C (σ u v) = 2 * C (σ u v / 2) := by rw [← map_ofNat C, ← map_mul]; ring_nf
  rw [σ.charpoly_inertiaMatrix_of_pairing (by simp [self_eq_zero, h])]
  simp [h, self_eq_zero, neg_div, he]
  ring

/-- For the negative graph both root signs reverse. -/
theorem charpoly_inertiaMatrix_sub (u v : V) :
    (σ.inertiaMatrix u v (v - u)).charpoly =
      (X + C (σ u v)) * (X - C (σ u v / 2)) ^ 2 := by
  have h : σ v u = -σ u v := (σ.neg_eq u v).symm
  have he : C (σ u v) = 2 * C (σ u v / 2) := by rw [← map_ofNat C, ← map_mul]; ring_nf
  rw [σ.charpoly_inertiaMatrix_of_pairing (by simp [self_eq_zero, h])]
  simp [h, self_eq_zero, he]
  ring

end TauCeti.SymplecticForm
