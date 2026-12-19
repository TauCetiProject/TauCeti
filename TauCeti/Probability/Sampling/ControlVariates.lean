/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.Spatial.Kriging.Simple

/-!
# Optimal linear control variates

For square-integrable observations and controls, the covariance normal equations have a
solution, including for singular covariance matrices. Every solution attains the least residual
variance. An invertible covariance matrix gives the
explicit coefficient and minimum from Art B. Owen, *Monte Carlo theory, methods and examples*,
Chapter 8, equations (8.31) and (8.32).
-/

public section

open MeasureTheory Matrix TauCeti
open scoped Matrix

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Ω → ℝ} {Z : ι → Ω → ℝ}

variable [Fintype ι] [IsFiniteMeasure P]

/-- Completing the residual-variance square for any finite measure. The error for a
coefficient other than a solution is the covariance quadratic form of the difference. -/
private theorem variance_sub_controls_eq {b : ι → ℝ} (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P)
    (hb : obsCov P Z id *ᵥ b = fun i ↦ covariance Y (Z i) P) (a : ι → ℝ) :
    variance (Y - ∑ i, fun ω ↦ a i * Z i ω) P =
      variance Y P - b ⬝ᵥ (fun i ↦ covariance Y (Z i) P) +
        (a - b) ⬝ᵥ (obsCov P Z id *ᵥ (a - b)) := by
  have he : (∑ i, fun ω ↦ a i * Z i ω) = (fun ω ↦ ∑ i, a i * Z i ω) := by
    funext ω
    simp only [Finset.sum_apply]
  have hvar := (dotProduct_obsCov_mulVec (isSecondOrderField_iff.2 hZ) id a).symm
  simp only [id_eq] at hvar
  have hcross : b ⬝ᵥ (obsCov P Z id *ᵥ a) = a ⬝ᵥ (fun i ↦ covariance Y (Z i) P) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, obsCov_transpose, hb, dotProduct_comm]
  rw [variance_sub hY (memLp_finsetSum' _ fun i _ ↦ (hZ i).const_mul _),
    covariance_sum_right (fun i ↦ (hZ i).const_mul (a i)) hY, he]
  simp only [covariance_const_mul_right]
  rw [hvar, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hb]
  simp only [dotProduct]
  ring

/-- Every solution of the covariance normal equations minimizes residual variance, including for
singular covariance matrices. The minimum equals the response variance minus the gain from the
controls. -/
theorem isLeast_variance_sub_controls_of_mulVec (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) {b : ι → ℝ}
    (hb : obsCov P Z id *ᵥ b = fun i ↦ covariance Y (Z i) P) :
    IsLeast (Set.range fun a : ι → ℝ ↦ variance (Y - ∑ i, fun ω ↦ a i * Z i ω) P)
      (variance Y P - b ⬝ᵥ fun i ↦ covariance Y (Z i) P) ∧
      variance (Y - ∑ i, fun ω ↦ b i * Z i ω) P =
        variance Y P - b ⬝ᵥ fun i ↦ covariance Y (Z i) P := by
  have hv := variance_sub_controls_eq hY hZ hb b
  simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero] at hv
  refine ⟨⟨⟨b, hv⟩, ?_⟩, hv⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [variance_sub_controls_eq hY hZ hb a]
  apply le_add_of_nonneg_right
  simpa using (posSemidef_obsCov (isSecondOrderField_iff.2 hZ) id).dotProduct_mulVec_nonneg (a-b)

/-- With invertible covariance, the optimal coefficient is the inverse covariance matrix
applied to the vector of response-control covariances. -/
theorem isLeast_variance_sub_controls [DecidableEq ι] (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hdet : IsUnit (obsCov P Z id).det) :
    IsLeast (Set.range fun a : ι → ℝ ↦ variance (Y - ∑ i, fun ω ↦ a i * Z i ω) P)
      (variance Y P - ((obsCov P Z id)⁻¹ *ᵥ fun i ↦ covariance Y (Z i) P) ⬝ᵥ
          fun i ↦ covariance Y (Z i) P) ∧
      variance (Y - ∑ i, fun ω ↦
        ((obsCov P Z id)⁻¹ *ᵥ fun i ↦ covariance Y (Z i) P) i * Z i ω) P =
        variance Y P - ((obsCov P Z id)⁻¹ *ᵥ fun i ↦ covariance Y (Z i) P) ⬝ᵥ
          fun i ↦ covariance Y (Z i) P := by
  apply isLeast_variance_sub_controls_of_mulVec hY hZ
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- A coefficient minimizes the residual variance exactly when it solves the normal equations. -/
theorem isLeast_variance_sub_controls_iff (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) (b : ι → ℝ) :
    IsLeast (Set.range fun a : ι → ℝ ↦ variance (Y - ∑ i, fun ω ↦ a i * Z i ω) P)
      (variance (Y - ∑ i, fun ω ↦ b i * Z i ω) P) ↔
      obsCov P Z id *ᵥ b = fun i ↦ covariance Y (Z i) P := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_crossCov Sum.inl (Sum.inr ())
      ((isSecondOrderField_iff.2 hZ).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hY))
    have hmat : obsCov P (Sum.elim Z (fun _ : Unit ↦ Y)) Sum.inl = obsCov P Z id := by
      ext i j
      simp
    rw [hmat] at hv
    have hv' : obsCov P Z id *ᵥ v = fun i ↦ covariance Y (Z i) P := by
      funext i
      simpa [covariance_comm (Z i) Y] using congrFun hv i
    have hle := h.2 (Set.mem_range_self v)
    rw [variance_sub_controls_eq hY hZ hv' b, variance_sub_controls_eq hY hZ hv' v] at hle
    simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero] at hle
    have hpos := posSemidef_obsCov (isSecondOrderField_iff.2 hZ) id
    have hz : (b - v) ⬝ᵥ (obsCov P Z id *ᵥ (b - v)) = 0 := by
      have hnon : 0 ≤ (b - v) ⬝ᵥ (obsCov P Z id *ᵥ (b - v)) := by
        simpa using hpos.dotProduct_mulVec_nonneg (b - v)
      linarith
    have hker : obsCov P Z id *ᵥ (b - v) = 0 :=
      hpos.dotProduct_mulVec_zero_iff.mp (by simpa using hz)
    rw [mulVec_sub, sub_eq_zero] at hker
    exact hker.trans hv'
  · intro hb
    obtain ⟨h, e⟩ := isLeast_variance_sub_controls_of_mulVec hY hZ hb
    exact e.symm ▸ h

end ProbabilityTheory
