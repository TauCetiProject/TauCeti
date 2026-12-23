/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Slash covariance of determinants

A square determinant of functions transforms columnwise, with total weight the sum of the
column weights. No differentiability hypothesis is required.
-/

public noncomputable section

open UpperHalfPlane
open scoped BigOperators MatrixGroups ModularForm

namespace ModularForm

/-- A general-linear slash action on a determinant acts columnwise with the sum of column weights.
The extra determinant factor is the one contributed by a product of `|ι|` functions. -/
theorem det_slash_columns_GL {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (A : ι → ι → ℍ → ℂ) (g : GL (Fin 2) ℝ) :
    (fun z => Matrix.det ((fun i j => A i j z) : Matrix ι ι ℂ))
        ∣[∑ j, w j] g =
      |g.det.val| ^ (Fintype.card ι - 1 : ℤ) •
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
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ModularForm.smul_slash]
  rw [show (fun z => ∏ i, A (σ i) i z) = ∏ i, A (σ i) i by
    funext z
    simp]
  rw [ModularForm.prod_slash_sum_weights]
  ext z
  simp only [Pi.smul_apply, smul_eq_mul, map_intCast, Complex.real_smul,
    Finset.card_univ]
  ring

/-- A special-linear slash action on a determinant acts columnwise with the sum of column
weights. -/
theorem det_slash_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (A : ι → ι → ℍ → ℂ) (g : SL(2, ℤ)) :
    (fun z => Matrix.det ((fun i j => A i j z) : Matrix ι ι ℂ))
        ∣[∑ j, w j] g =
      fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ) := by
  simpa [ModularForm.SL_slash] using
      det_slash_columns_GL w A (g : GL (Fin 2) ℝ)

end ModularForm
