/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Change of coordinates for Gram–Schmidt

The projection coefficients express each input in its unnormalized Gram–Schmidt residuals.
For an independent family they form an upper unitriangular matrix. This matrix varies
continuously in an independent family, so it can be used to change frames continuously.
-/

public section

open Finset
open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The coefficient of the `j`th Gram–Schmidt residual in the expansion of the `i`th input.
For a zero residual the coefficient is set to zero. -/
noncomputable def gramSchmidtCoeffs (f : ι → E) : Matrix ι ι 𝕜 :=
  Matrix.of fun j i ↦ ⟪gramSchmidt 𝕜 f j, f i⟫_𝕜 / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2

/-- The coefficient of a residual is the pairing divided by its squared length. -/
theorem gramSchmidtCoeffs_apply (f : ι → E) (j i : ι) :
    gramSchmidtCoeffs (𝕜 := 𝕜) f j i =
      ⟪gramSchmidt 𝕜 f j, f i⟫_𝕜 / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2 := (rfl)

/-- The coefficient matrix of an independent family is upper unitriangular. -/
theorem isUpperUnitriangular_gramSchmidtCoeffs {f : ι → E} (hf : LinearIndependent 𝕜 f) :
    (gramSchmidtCoeffs (𝕜 := 𝕜) f).IsUpperUnitriangular := by
  refine (Matrix.isUpperUnitriangular_iff _).mpr ⟨fun {i j} h ↦ ?_, fun i ↦ ?_⟩
  · simp [gramSchmidtCoeffs_apply, gramSchmidt_inv_triangular 𝕜 f h]
  · rw [gramSchmidtCoeffs_apply, inner_gramSchmidt_eq_norm_sq]
    exact div_self (pow_ne_zero _ (by simp [gramSchmidt_ne_zero i hf]))

/-- Reconstruct each input from the residuals up to its index, even for dependent inputs. -/
theorem eq_sum_gramSchmidtCoeffs_smul (f : ι → E) (i : ι) :
    f i = ∑ j ∈ Iic i, gramSchmidtCoeffs (𝕜 := 𝕜) f j i • gramSchmidt 𝕜 f j := by
  classical
  rw [← Finset.insert_Iio, sum_insert (by simp)]
  have hdiag : gramSchmidtCoeffs (𝕜 := 𝕜) f i i • gramSchmidt 𝕜 f i = gramSchmidt 𝕜 f i := by
    by_cases h : gramSchmidt 𝕜 f i = 0
    · simp [h]
    · rw [gramSchmidtCoeffs_apply, inner_gramSchmidt_eq_norm_sq,
        div_self (pow_ne_zero _ (by simp [h])), one_smul]
  rw [hdiag]
  exact gramSchmidt_def'' 𝕜 f i

end InnerProductSpace

open InnerProductSpace

/-- The Gram–Schmidt coefficient matrix depends continuously on a continuous family of
linearly independent inputs. This uses the entrywise topology on matrices. -/
theorem Continuous.gramSchmidtCoeffs {𝕜 E ι Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [LinearOrder ι] [LocallyFiniteOrderBot ι] [TopologicalSpace Y]
    {f : Y → ι → E} (hf : Continuous f) (hind : ∀ y, LinearIndependent 𝕜 (f y)) :
    Continuous (fun y ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (f y)) := by
  have hv := continuous_pi_iff.mp hf
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  simp only [gramSchmidtCoeffs_apply]
  have hj : Continuous (fun y ↦ gramSchmidt 𝕜 (f y) j) := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [← continuousWithinAt_univ]
    exact ContinuousWithinAt.gramSchmidt (v := fun i y ↦ f y i) j
      (fun i _ ↦ (hv i).continuousWithinAt) ((hind y).linearIndepOn _)
  refine (hj.inner (hv i)).div ((RCLike.continuous_ofReal.comp hj.norm).pow _) ?_
  intro y
  exact pow_ne_zero _ (by simp [gramSchmidt_ne_zero j (hind y)])
