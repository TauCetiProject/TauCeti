/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Field
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The broken gradient in L²

Assembling the cell gradients places the volume term of a discontinuous Galerkin form
in the same inner product space as the weak gradient of a continuous solution. No
distributional derivative across the skeleton is included.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict (M.domainOpens : Set 𝔼)

/-- The piecewise polynomial gradient, assembled as an L² vector field. -/
def brokenGradientL2 : M.CellPolynomials →ₗ[ℝ] Lp 𝔼 2 μ :=
  M.brokenPolyFieldToL2.comp (LinearMap.pi fun i ↦ polyGradient.comp (LinearMap.proj i))

theorem brokenGradientL2_apply (v : M.CellPolynomials) :
    M.brokenGradientL2 v = M.brokenPolyFieldToL2 (fun i ↦ polyGradient (v i)) := (rfl)

/-- On a closed cell the broken gradient agrees almost everywhere with the formal
partial derivatives of the cell polynomial. -/
theorem coeFn_brokenGradientL2 (v : M.CellPolynomials) (i : Fin M.numCells) :
    ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, ∀ l,
      M.brokenGradientL2 v x l = polynomialEvalₗ (Fin d) (pderiv l (v i)) x := by
  rcases eq_zero_or_neZero d with rfl | _
  · simp
  simpa only [brokenGradientL2_apply, polyGradient_apply] using
    M.coeFn_brokenPolyFieldToL2 (fun j ↦ polyGradient (v j)) i

/-- Pairing a field with a broken gradient gives the sum of the volume terms. -/
theorem inner_brokenGradientL2 (g : Lp 𝔼 2 μ) (v : M.CellPolynomials) :
    ⟪g, M.brokenGradientL2 v⟫ = ∑ i, ∫ x in (M.cell i).closedInterior,
      ∑ l, g x l * polynomialEvalₗ (Fin d) (pderiv l (v i)) x := by
  rcases eq_zero_or_neZero d with rfl | _
  · simp [L2.inner_def, PiLp.inner_apply]
  have hi := L2.integrable_inner (𝕜 := ℝ) g (M.brokenGradientL2 v)
  rw [L2.inner_def]
  simp only [M.restrict_domainOpens, M.restrict_domain] at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [M.coeFn_brokenGradientL2 v i] with x hx
  simp [PiLp.inner_apply, hx, mul_comm]

/-- Write the volume form as a sum of integrals of coordinate products. -/
theorem brokenGradientForm_eq_sum_setIntegral (u v : M.CellPolynomials) :
    M.brokenGradientForm u v = ∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
      polynomialEvalₗ (Fin d) (pderiv l (u i)) x *
        polynomialEvalₗ (Fin d) (pderiv l (v i)) x := by
  rw [brokenGradientForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Affine.Simplex.polynomialGradientForm_apply, Affine.Simplex.polynomialL2_apply]
  rw [← integral_finsetSum _ fun _ _ ↦ (M.cell i).integrableOn_polynomialEvalₗ_mul _ _,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- The broken gradient form is the L² inner product of the assembled gradients. -/
theorem brokenGradientForm_eq_inner (u v : M.CellPolynomials) :
    M.brokenGradientForm u v = ⟪M.brokenGradientL2 u, M.brokenGradientL2 v⟫ := by
  rw [brokenGradientForm_eq_sum_setIntegral, inner_brokenGradientL2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [M.coeFn_brokenGradientL2 u i] with x hx
  simp only [hx]

/-- Squared L² error against a broken gradient as a sum of squared component errors. -/
theorem norm_sub_brokenGradientL2_sq (g : Lp 𝔼 2 μ) (v : M.CellPolynomials) :
    ‖g - M.brokenGradientL2 v‖ ^ 2 = ∑ i, ∫ x in (M.cell i).closedInterior,
      ∑ l, (g x l - polynomialEvalₗ (Fin d) (pderiv l (v i)) x) ^ 2 := by
  rcases eq_zero_or_neZero d with rfl | _
  · simp [← Lp.integral_norm_sq_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  have hi := (Lp.memLp (g - M.brokenGradientL2 v)).integrable_norm_pow two_ne_zero
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  simp only [M.restrict_domainOpens, M.restrict_domain] at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [M.coeFn_brokenGradientL2 v i,
    M.ae_restrict_domainOpens_iff.mp (Lp.coeFn_sub g (M.brokenGradientL2 v)) i] with x hx he
  rw [he, Pi.sub_apply, PiLp.norm_sq_eq_of_L2]
  simp [hx]

end TauCeti.SimplicialMesh
