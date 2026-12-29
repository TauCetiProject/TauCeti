/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Change of coordinates for Gram–Schmidt

The projection coefficients express each input in its unnormalized Gram–Schmidt residuals.
For an independent family they form an upper unitriangular matrix. This matrix varies
continuously in an independent family, so it can be used to change frames continuously.

In these coordinates the Gram matrix of a finite family `f` is `Gᴴ * D * G`, where `G` is the matrix
of coefficients and `D` is the diagonal matrix of the squared lengths of the residuals
(`InnerProductSpace.gram_eq_conjTranspose_gramSchmidtCoeffs_mul`).
-/

public section

open Finset
open scoped InnerProductSpace Matrix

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

/-- An input has no component along the later residuals, even for dependent inputs. -/
theorem isUpperTriangular_gramSchmidtCoeffs (f : ι → E) :
    (gramSchmidtCoeffs (𝕜 := 𝕜) f).IsUpperTriangular := fun j i (h : i < j) ↦ by
  rw [gramSchmidtCoeffs_apply, gramSchmidt_inv_triangular 𝕜 f h, zero_div]

/-- The coefficient matrix of an independent family is upper unitriangular. -/
theorem isUpperUnitriangular_gramSchmidtCoeffs {f : ι → E} (hf : LinearIndependent 𝕜 f) :
    (gramSchmidtCoeffs (𝕜 := 𝕜) f).IsUpperUnitriangular := by
  refine (Matrix.isUpperUnitriangular_def _).mpr
    ⟨isUpperTriangular_gramSchmidtCoeffs f, fun i ↦ ?_⟩
  rw [gramSchmidtCoeffs_apply, inner_gramSchmidt_eq_norm_sq]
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

/-- **The Gram matrix in Gram–Schmidt coordinates.** The Gram matrix of a finite ordered family is
`Gᴴ * D * G`, where `G` is the matrix of its Gram–Schmidt coefficients and `D` is the diagonal
matrix of the squared lengths of its residuals. The family may be dependent. -/
theorem gram_eq_conjTranspose_gramSchmidtCoeffs_mul [Fintype ι] (f : ι → E) :
    Matrix.gram 𝕜 f = (gramSchmidtCoeffs (𝕜 := 𝕜) f)ᴴ *
      Matrix.diagonal (fun i ↦ (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2) * gramSchmidtCoeffs (𝕜 := 𝕜) f := by
  have hsum : f = fun i ↦ ∑ j, (gramSchmidtCoeffs (𝕜 := 𝕜) f)ᵀ i j • gramSchmidt 𝕜 f j := by
    funext i
    conv_lhs => rw [eq_sum_gramSchmidtCoeffs_smul (𝕜 := 𝕜) f i]
    refine sum_subset (subset_univ _) fun j _ hj ↦ ?_
    rw [isUpperTriangular_gramSchmidtCoeffs f (not_le.mp (by simpa using hj)), zero_smul]
  have hdiag : Matrix.gram 𝕜 (gramSchmidt 𝕜 f) =
      Matrix.diagonal fun i ↦ (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp [inner_self_eq_norm_sq_to_K]
    · simp [hij, gramSchmidt_orthogonal 𝕜 f hij]
  have hconj : (gramSchmidtCoeffs (𝕜 := 𝕜) f)ᵀ.map (starRingEnd 𝕜) =
      (gramSchmidtCoeffs (𝕜 := 𝕜) f)ᴴ := by
    ext i j
    simp
  conv_lhs => rw [hsum, Matrix.gram_sum_smul, hdiag, hconj, Matrix.transpose_transpose]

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
