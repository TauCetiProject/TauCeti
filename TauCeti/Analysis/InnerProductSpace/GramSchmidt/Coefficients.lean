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

section Continuity

variable {𝕜 E ι Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι] [TopologicalSpace Y] {f : Y → ι → E}
  {s : Set Y} {x : Y}

/-- The Gram–Schmidt coefficient matrix is continuous within a set at a parameter where the
input family is continuous within the set and linearly independent. -/
theorem ContinuousWithinAt.gramSchmidtCoeffs (hf : ContinuousWithinAt f s x)
    (hind : LinearIndependent 𝕜 (f x)) :
    ContinuousWithinAt (fun y ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (f y)) s x := by
  have hv := continuousWithinAt_pi.mp hf
  refine continuousWithinAt_pi.mpr fun j ↦ continuousWithinAt_pi.mpr fun i ↦ ?_
  simp only [gramSchmidtCoeffs_apply]
  have hj := ContinuousWithinAt.gramSchmidt (v := fun i y ↦ f y i) j
    (fun i _ ↦ hv i) (hind.linearIndepOn (Set.Iio j))
  have hn : ContinuousWithinAt
      (fun y ↦ (‖InnerProductSpace.gramSchmidt 𝕜 (f y) j‖ : 𝕜)) s x :=
    RCLike.continuous_ofReal.continuousAt.comp_continuousWithinAt hj.norm
  exact (hj.inner (hv i)).div (hn.pow _) (pow_ne_zero _ (by simp [gramSchmidt_ne_zero j hind]))

/-- The Gram–Schmidt coefficient matrix is continuous at a parameter where the input family
is continuous and linearly independent. -/
theorem ContinuousAt.gramSchmidtCoeffs (hf : ContinuousAt f x)
    (hind : LinearIndependent 𝕜 (f x)) :
    ContinuousAt (fun y ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (f y)) x := by
  rw [← continuousWithinAt_univ] at hf ⊢
  exact hf.gramSchmidtCoeffs hind

/-- The Gram–Schmidt coefficient matrix is continuous on a set where the input family is
continuous and pointwise linearly independent. -/
theorem ContinuousOn.gramSchmidtCoeffs (hf : ContinuousOn f s)
    (hind : ∀ y ∈ s, LinearIndependent 𝕜 (f y)) :
    ContinuousOn (fun y ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (f y)) s :=
  fun y hy ↦ (hf y hy).gramSchmidtCoeffs (hind y hy)

/-- The Gram–Schmidt coefficient matrix depends continuously on a continuous family of
linearly independent inputs. This uses the entrywise topology on matrices. -/
theorem Continuous.gramSchmidtCoeffs (hf : Continuous f) (hind : ∀ y, LinearIndependent 𝕜 (f y)) :
    Continuous (fun y ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (f y)) :=
  continuous_iff_continuousAt.mpr fun y ↦ hf.continuousAt.gramSchmidtCoeffs (hind y)

end Continuity
