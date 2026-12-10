/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance

/-!
# Optimal linear control variates

For square-integrable observations and controls, every solution of the covariance normal
equations attains the least residual variance. An invertible covariance matrix gives the
explicit coefficient and minimum from Art B. Owen, *Monte Carlo theory, methods and examples*,
Chapter 8, equations (8.31) and (8.32).
-/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Ω → ℝ} {Z : ι → Ω → ℝ}

/-- The covariance matrix of a family of controls on a common sample space. -/
noncomputable def controlCovMatrix (P : Measure Ω) (Z : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ covariance (Z i) (Z j) P

/-- The entries of the control covariance matrix. -/
@[simp] theorem controlCovMatrix_apply (P : Measure Ω) (Z : ι → Ω → ℝ) (i j : ι) :
    controlCovMatrix P Z i j = covariance (Z i) (Z j) P := by
  rfl

/-- Interchanging the two controls preserves their covariance. -/
theorem controlCovMatrix_apply_comm (P : Measure Ω) (Z : ι → Ω → ℝ) (i j : ι) :
    controlCovMatrix P Z i j = controlCovMatrix P Z j i := by
  simpa only [controlCovMatrix_apply] using covariance_comm (μ := P) (Z i) (Z j)

/-- The covariance matrix is Hermitian over the reals. -/
theorem isHermitian_controlCovMatrix (P : Measure Ω) (Z : ι → Ω → ℝ) :
    (controlCovMatrix P Z).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  exact fun i j ↦ controlCovMatrix_apply_comm P Z j i

/-- For coordinatewise almost-everywhere measurable controls, this matrix agrees with the
covariance matrix of their joint law on Euclidean space. -/
theorem controlCovMatrix_eq_covMatrix_map [Finite ι] (hZ : ∀ i, AEMeasurable (Z i) P) :
    controlCovMatrix P Z = TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω))) := by
  let := Fintype.ofFinite ι
  have hm : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval hZ)
  ext i j
  rw [controlCovMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map_fun (by fun_prop) (by fun_prop) hm]

/-- The covariance matrix of square-integrable controls is positive semidefinite. -/
theorem posSemidef_controlCovMatrix [Finite ι] [IsFiniteMeasure P] (hZ : ∀ i, MemLp (Z i) 2 P) :
    (controlCovMatrix P Z).PosSemidef := by
  let := Fintype.ofFinite ι
  rw [controlCovMatrix_eq_covMatrix_map (fun i ↦ (hZ i).aemeasurable)]
  exact TauCeti.posSemidef_covMatrix_map (MemLp.of_eval_piLp hZ)

variable [Fintype ι]

private noncomputable def linControl (Z : ι → Ω → ℝ) (b : ι → ℝ) : Ω → ℝ :=
  ∑ i, fun ω ↦ b i * Z i ω

omit [MeasurableSpace Ω] in
private theorem linControl_def (Z : ι → Ω → ℝ) (b : ι → ℝ) :
    linControl Z b = ∑ i, fun ω ↦ b i * Z i ω := rfl

private theorem linControl_memLp (hZ : ∀ i, MemLp (Z i) 2 P) (b : ι → ℝ) :
    MemLp (linControl Z b) 2 P := memLp_finsetSum' _ fun i _ ↦ (hZ i).const_mul _

private theorem covariance_linControl [IsFiniteMeasure P] (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) (b : ι → ℝ) :
    covariance Y (linControl Z b) P = b ⬝ᵥ (fun i ↦ covariance Y (Z i) P) := by
  rw [linControl, covariance_sum_right (fun i ↦ (hZ i).const_mul (b i)) hY]
  simp only [covariance_const_mul_right, dotProduct]

/-- Every solution of the covariance normal equations minimizes residual variance, including for
singular covariance matrices. The minimum equals the response variance minus the gain from the
controls. -/
theorem isLeast_variance_sub_controls_of_mulVec [IsFiniteMeasure P] (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) {b : ι → ℝ}
    (hb : controlCovMatrix P Z *ᵥ b = fun i ↦ covariance Y (Z i) P) :
    IsLeast (Set.range fun a : ι → ℝ ↦ variance (Y - ∑ i, fun ω ↦ a i * Z i ω) P)
      (variance Y P - b ⬝ᵥ fun i ↦ covariance Y (Z i) P) ∧
      variance (Y - ∑ i, fun ω ↦ b i * Z i ω) P =
        variance Y P - b ⬝ᵥ fun i ↦ covariance Y (Z i) P := by
  set R := Y - linControl Z b with hR
  have hm : MemLp R 2 P := hY.sub (linControl_memLp hZ b)
  have hc (i) : covariance R (Z i) P = 0 := by
    rw [hR, covariance_sub_left hY (linControl_memLp hZ b) (hZ i)]
    rw [covariance_comm (linControl Z b), covariance_linControl (hZ i) hZ]
    rw [← congrFun hb i]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hcov (a : ι → ℝ) : covariance R (linControl Z a) P = 0 := by
    rw [covariance_linControl hm hZ, show (fun i ↦ covariance R (Z i) P) = 0 from funext hc]
    simp
  have hv : variance R P = variance Y P - b ⬝ᵥ (fun i ↦ covariance Y (Z i) P) := by
    have e := hcov b
    rw [hR, covariance_sub_left hY (linControl_memLp hZ b)
      (linControl_memLp hZ b), covariance_self (linControl_memLp hZ b).aemeasurable] at e
    rw [hR, variance_sub hY (linControl_memLp hZ b),
      ← covariance_linControl hY hZ b]
    linarith
  refine ⟨?_, hv⟩
  rw [← hv]
  refine ⟨⟨b, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  have he : Y - linControl Z a = R - linControl Z (a - b) := by
    ext ω
    simp only [R, linControl, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  dsimp only
  rw [← linControl_def Z a, he, variance_sub hm (linControl_memLp hZ _), hcov]
  linarith [variance_nonneg (linControl Z (a - b)) P]

/-- With invertible covariance, the optimal coefficient is the inverse covariance matrix
applied to the vector of response-control covariances. -/
theorem isLeast_variance_sub_controls [DecidableEq ι] [IsFiniteMeasure P] (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hdet : IsUnit (controlCovMatrix P Z).det) :
    IsLeast (Set.range fun a : ι → ℝ ↦ variance (Y - ∑ i, fun ω ↦ a i * Z i ω) P)
      (variance Y P - ((controlCovMatrix P Z)⁻¹ *ᵥ fun i ↦ covariance Y (Z i) P) ⬝ᵥ
          fun i ↦ covariance Y (Z i) P) ∧
      variance (Y - ∑ i, fun ω ↦
        ((controlCovMatrix P Z)⁻¹ *ᵥ fun i ↦ covariance Y (Z i) P) i * Z i ω) P =
        variance Y P - ((controlCovMatrix P Z)⁻¹ *ᵥ fun i ↦ covariance Y (Z i) P) ⬝ᵥ
          fun i ↦ covariance Y (Z i) P := by
  apply isLeast_variance_sub_controls_of_mulVec hY hZ
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end ProbabilityTheory
