/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Slash covariance of determinants

A square determinant of functions transforms columnwise, with total weight the sum of the
column weights. No differentiability hypothesis is required.
-/

public noncomputable section

open UpperHalfPlane
open scoped BigOperators MatrixGroups ModularForm

namespace ModularForm

/-- A slash action on a determinant acts columnwise with the sum of column weights. -/
theorem det_slash_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (A : ι → ι → ℍ → ℂ) (g : SL(2, ℤ)) :
    (fun z => Matrix.det ((fun i j => A i j z) : Matrix ι ι ℂ))
        ∣[∑ j, w j] g =
      fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ) := by
  classical
  have hleft :
      (fun z => Matrix.det ((fun i j => A i j z) : Matrix ι ι ℂ)) =
        ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (fun z => ∏ i, A (σ i) i z) := by
    funext z
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => A i j z) : Matrix ι ι ℂ))
  have hright :
      (fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ)) =
        ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (∏ i, A (σ i) i ∣[w i] g) := by
    funext z
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ))
  rw [hleft, hright, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ModularForm.SL_smul_slash]
  congr 1
  rw [show (fun z => ∏ i, A (σ i) i z) = ∏ i, A (σ i) i by
    funext z
    simp]
  simpa [ModularForm.SL_slash] using
    (ModularForm.prod_slash_sum_weights
      (k := w) (f := fun j => A (σ j) j) (s := Finset.univ)
      (g := (g : GL (Fin 2) ℝ)))

end ModularForm
