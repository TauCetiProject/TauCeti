/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Componentwise Serre differentiation

Finite-source rectangular matrix transport, scalar-vector Leibniz rules,
coordinatewise holomorphy, integral-weight slash covariance and preservation
of each real exponential growth rate.

The covariance normalization follows Gannon, *The theory of vector-valued modular forms
for the modular group*, arXiv:1310.4458v1, §2.4, equation (15), p.7; the paper assumes
semisimple translation on p.6, while the finite-coordinate transport here is algebraic.
-/

open Complex Filter Real UpperHalfPlane
open scoped Manifold Matrix MatrixGroups ModularForm
namespace TauCeti
public noncomputable section
variable {ι : Type*}

/-- Apply the native scalar Serre derivative to each coordinate of an indexed complex function. -/
def componentwiseSerreDerivative (k : ℂ) (F : UpperHalfPlane → ι → ℂ) :
    UpperHalfPlane → ι → ℂ :=
  fun z i ↦ Derivative.serreDerivative k (fun τ ↦ F τ i) z

/-- A coordinate of the componentwise operator is the native scalar Serre derivative. -/
@[simp] theorem componentwiseSerreDerivative_apply (k : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (z : UpperHalfPlane) (i : ι) :
    componentwiseSerreDerivative k F z i = Derivative.serreDerivative k (fun τ ↦ F τ i) z := (rfl)

/-- Componentwise Serre differentiation preserves sums of holomorphic functions. -/
theorem componentwiseSerreDerivative_add (k : ℂ) (F G : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) (hG : ∀ i, MDiff fun z ↦ G z i) :
    componentwiseSerreDerivative k (F + G) =
      componentwiseSerreDerivative k F + componentwiseSerreDerivative k G := by
  ext z i
  exact congrFun (Derivative.serreDerivative_add k (hF i) (hG i)) z

/-- Constant complex scaling commutes with componentwise Serre differentiation,
without a holomorphy assumption. -/
theorem componentwiseSerreDerivative_smul (k c : ℂ) (F : UpperHalfPlane → ι → ℂ) :
    componentwiseSerreDerivative k (c • F) = c • componentwiseSerreDerivative k F := by
  ext z i
  exact congrFun (TauCeti.serreDerivative_smul' k c (fun τ ↦ F τ i)) z

/-- The scalar-vector product obeys the Serre Leibniz rule with additive weights. -/
theorem componentwiseSerreDerivative_mul (k₁ k₂ : ℂ) (f : UpperHalfPlane → ℂ)
    (F : UpperHalfPlane → ι → ℂ) (hf : MDiff f) (hF : ∀ i, MDiff fun z ↦ F z i) :
    componentwiseSerreDerivative (k₁ + k₂) (fun z i ↦ f z * F z i) =
      fun z i ↦ Derivative.serreDerivative k₁ f z * F z i +
        f z * componentwiseSerreDerivative k₂ F z i := by
  ext z i
  exact congrFun (Derivative.serreDerivative_mul k₁ k₂ hf (hF i)) z

/-- Each differentiated coordinate remains holomorphic. -/
theorem componentwiseSerreDerivative_mdifferentiable (k : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) :
    ∀ i, MDiff fun z ↦ componentwiseSerreDerivative k F z i :=
  fun i ↦ Derivative.serreDerivative_mdifferentiable k (hF i)

/-- Componentwise Serre differentiation commutes with a constant complex matrix.

This is the finite-coordinate form of basis independence; no invertibility or unitarity of the
matrix is required. -/
theorem componentwiseSerreDerivative_mulVec [Fintype ι] {ο : Type*} (k : ℂ)
    (M : Matrix ο ι ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) :
    componentwiseSerreDerivative k (fun z ↦ M.mulVec (F z)) =
      fun z ↦ M.mulVec (componentwiseSerreDerivative k F z) := by
  funext z i
  simp only [componentwiseSerreDerivative, Matrix.mulVec_apply_eq_sum]
  have hsum := TauCeti.serreDerivative_sum (s := Finset.univ)
    (F := fun j ↦ M i j • (fun y ↦ F y j))
    (fun j _ ↦ (hF j).const_smul (M i j)) k
  have hsumFun : (fun y ↦ ∑ j, M i j * F y j) =
      ∑ j, M i j • (fun y ↦ F y j) := by ext y; simp [smul_eq_mul]
  rw [hsumFun, hsum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simpa [smul_eq_mul] using
    congrFun (TauCeti.serreDerivative_smul' k (M i j) (fun y ↦ F y j)) z

/-- Native slash covariance, coordinatewise, preserves a constant matrix representation.

If the coordinates of `F` transform at weight `k` by `ρ`, then their componentwise Serre
derivative transforms at weight `k + 2` by the same matrix `ρ`. The matrix need not be
semisimple or unitary. -/
theorem componentwiseSerreDerivative_slash_equivariant [Fintype ι] (k : ℤ)
    (ρ : Matrix ι ι ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) (γ : SL(2, ℤ))
    (hslash : ∀ i, (fun z ↦ F z i) ∣[k] γ = fun z ↦ (ρ.mulVec (F z)) i) :
    ∀ i, (fun z ↦ componentwiseSerreDerivative k F z i) ∣[k + 2] γ =
      fun z ↦ (ρ.mulVec (componentwiseSerreDerivative k F z)) i := by
  have hA : ∀ i, (fun z ↦ F z i) ∣[k] γ = ∑ l, ρ i l • (fun z ↦ F z l) := by
    intro i
    rw [hslash i]
    ext z
    simp [Matrix.mulVec_apply_eq_sum, smul_eq_mul]
  intro i
  calc
    _ = ∑ l, ρ i l • (fun z ↦ componentwiseSerreDerivative k F z l) := by
      simpa [serreIter_one, componentwiseSerreDerivative] using
        (serreIter_slash_eq_sum (F := fun i z ↦ F z i) hF hA 1 i)
    _ = _ := by
      ext z
      simp [Matrix.mulVec_apply_eq_sum, smul_eq_mul]

/-- Each component retains its own supplied exponential growth rate at i∞. -/
theorem isBigO_exp_componentwiseSerreDerivative (k : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) (C : ι → ℝ)
    (hgrowth : ∀ i, (fun z ↦ F z i) =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C i * z.im)) :
    ∀ i, (fun z ↦ componentwiseSerreDerivative k F z i) =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C i * z.im) :=
  fun i ↦ isBigO_exp_serreDerivative k (hF i) (hgrowth i)

end
end TauCeti
