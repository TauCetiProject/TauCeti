/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.CompensatedCompactness.DivCurl
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Piola identity and the Coifman–Lions–Meyer–Semmes Jacobian estimate

This file proves the Piola identity for the first-row cofactor vector of a `C²` map
`u : ℝ^{n+1} → ℝ^{n+1}` and deduces the Coifman–Lions–Meyer–Semmes `H¹` maximal-function bound
for the Jacobian determinant `det ∇u`.

## Main results

* `TauCeti.fderivMatrix`: the Jacobian matrix `(∂_j u^i(x))_{i, j}` of a map
  `u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`.
* `TauCeti.cofactorVector`: the first-row cofactor vector `σ(x)` of `fderivMatrix u x`,
  defined via column `0` of `Matrix.adjugate`.
* `TauCeti.det_fderivMatrix_eq_inner_cofactorVector_gradient`: Laplace expansion
  `det (fderivMatrix u x) = ⟪cofactorVector u x, ∇ (fun y => u y 0) x⟫`.
* `TauCeti.sum_fderiv_cofactorVector_eq_zero`: the **Piola identity**
  `∑ j, ∂_j (cofactorVector u · j)(x) = 0` at any point where `u` is `C²`.
* `TauCeti.isSolenoidalOn_cofactorVector`: the cofactor vector of a `C²` map is solenoidal on
  any open set with respect to any additive Haar measure.
* `TauCeti.norm_cofactorVector_le`: pointwise bound
  `‖cofactorVector u x‖ ≤ (n + 1) * n! * ‖fderiv ℝ u x‖ ^ n`.
* `TauCeti.exists_lintegral_mollifierMaximalFunction_det_fderivMatrix_le`: for `n ≥ 1` (so
  dimension `n + 1 ≥ 2`), an additive Haar measure `μ`, and `φ ∈ C_c¹(B(0, 1))` with
  `‖∇φ‖ ≤ M`, there is a finite constant `C = C(n, M, μ)` such that every `C²` map
  `u : ℝ^{n+1} → ℝ^{n+1}` satisfies `∫⁻ x, M_φ(det ∇u)(x) ∂μ ≤ C · ‖Du‖_{L^{n+1}(μ)}^{n+1}`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set
open scoped ENNReal Gradient Matrix RealInnerProductSpace

section Definitions

variable {n : ℕ}

/-- The Jacobian matrix `(∂_j u^i(x))_{i, j}` of a map
`u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fderivMatrix
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun y => u y i) x (EuclideanSpace.single j 1)

/-- Entrywise unfolding lemma for `TauCeti.fderivMatrix`. -/
theorem fderivMatrix_apply
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderivMatrix u x i j = fderiv ℝ (fun y => u y i) x (EuclideanSpace.single j 1) := by
  rw [fderivMatrix]; rfl

/-- The first-row cofactor vector of the Jacobian matrix of `u : ℝ^{n+1} → ℝ^{n+1}`:
its `j`-th entry is `(fderivMatrix u x).adjugate j 0`. -/
noncomputable def cofactorVector
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j : Fin (n + 1) => (fderivMatrix u x).adjugate j 0

/-- Componentwise unfolding lemma for `TauCeti.cofactorVector`. -/
theorem cofactorVector_apply
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    cofactorVector u x j = (fderivMatrix u x).adjugate j 0 := by
  rw [cofactorVector]

/-- **Laplace expansion of the Jacobian determinant.** For any map `u`,
`det (fderivMatrix u x) = ⟪cofactorVector u x, ∇ (fun y => u y 0) x⟫`. -/
theorem det_fderivMatrix_eq_inner_cofactorVector_gradient
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fderivMatrix u x).det = ⟪cofactorVector u x, ∇ (fun y => u y 0) x⟫ := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ 0, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, cofactorVector_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hgrad : ∇ (fun y => u y 0) x j = fderivMatrix u x 0 j := by
    rw [fderivMatrix_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [hgrad, mul_comm]

/-- Each entry of `fderivMatrix u` is `C^k` when `u` is `C^{k+1}`. -/
private theorem contDiff_fderivMatrix_entry {m : ℕ} {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hu : ContDiff ℝ (k + 1) u)
    (i j : Fin m) :
    ContDiff ℝ k (fun x => fderivMatrix u x i j) := by
  have hcd : ContDiff ℝ (k + 1) (fun x => u x i) := ((contDiff_piLp (p := 2)).1 hu) i
  have hfd : ContDiff ℝ k (fderiv ℝ (fun x => u x i)) := hcd.fderiv_right le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hfd

/-- The cofactor vector of a `C^{k+1}` map is `C^k`. -/
theorem contDiff_cofactorVector {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ContDiff ℝ (k + 1) u) :
    ContDiff ℝ k (cofactorVector u) := by
  rw [contDiff_piLp (p := 2)]
  intro j
  have hsub : (fun x => cofactorVector u x j) =
      fun x => (-1 : ℝ) ^ (0 + (j : ℕ)) *
        ((fderivMatrix u x).submatrix Fin.succ j.succAbove).det := funext fun x => by
    rw [cofactorVector_apply, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero,
      Fin.succAbove_zero]
  rw [hsub]
  refine contDiff_const.mul ?_
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ => contDiff_fderivMatrix_entry hu (σ i).succ (j.succAbove i)

/-- Mixed partial derivatives of `u` commute at any point where `u` is `C²`. -/
private theorem fderiv_fderivMatrix_symm
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiffAt ℝ 2 u x)
    (r j₁ j₂ : Fin (n + 1)) :
    fderiv ℝ (fun y => fderivMatrix u y r j₁) x (EuclideanSpace.single j₂ 1) =
      fderiv ℝ (fun y => fderivMatrix u y r j₂) x (EuclideanSpace.single j₁ 1) := by
  have hcd : ContDiffAt ℝ 2 (fun y => u y r) x := ((contDiffAt_piLp (p := 2)).1 hu) r
  have hfd1 : ∀ j : Fin (n + 1),
      fderiv ℝ (fun y => fderivMatrix u y r j) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fun y => u y r)) x) := fun j => by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y => u y r)) x :=
      (hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
  rw [hfd1 j₁, hfd1 j₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hcd.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j₂ 1)
    (EuclideanSpace.single j₁ 1)

/-- **The Piola identity.** At any point `x` where `u : ℝ^{n+1} → ℝ^{n+1}` is `C²`,
the classical divergence of the first-row cofactor vector vanishes:
`∑ j, ∂_j (cofactorVector u · j)(x) = 0`. -/
theorem sum_fderiv_cofactorVector_eq_zero
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiffAt ℝ 2 u x) :
    ∑ j : Fin (n + 1),
      fderiv ℝ (fun y => cofactorVector u y j) x (EuclideanSpace.single j 1) = 0 := by
  have hco : ∀ j, (fun y => cofactorVector u y j) =
      fun y => (fderivMatrix u y)ᵀ.adjugate 0 j := fun j => funext fun y => by
    rw [cofactorVector_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  simp_rw [hco]
  refine Matrix.sum_fderiv_adjugate_eq_zero_of_comm (fun y => (fderivMatrix u y)ᵀ)
    (fun j => EuclideanSpace.single j 1) x (fun k l => ?_)
    (fun j k l => fderiv_fderivMatrix_symm hu l k j) 0
  have hcd : ContDiffAt ℝ 2 (fun y => u y l) x := ((contDiffAt_piLp (p := 2)).1 hu) l
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y => u y l)) x :=
    (hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).differentiableAt.comp
    x hfd

/-- The cofactor vector of a `C²` map `u : ℝ^{n+1} → ℝ^{n+1}` is solenoidal on every open set
with respect to any additive Haar measure. -/
theorem isSolenoidalOn_cofactorVector
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [μ.IsAddHaarMeasure]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u) :
    IsSolenoidalOn μ Ω (cofactorVector u) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine (contDiff_cofactorVector (k := 1) hu).contDiffOn.isSolenoidalOn_iff.mpr fun x _ => ?_
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hproj : ∀ j : Fin (n + 1),
      ⟪b j, (fderiv ℝ (cofactorVector u) x).toLinearMap (b j)⟫ =
        fderiv ℝ (fun y => cofactorVector u y j) x (EuclideanSpace.single j 1) := fun j => by
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hbj, ContinuousLinearMap.coe_coe, real_inner_comm]
    have hcomp : fderiv ℝ (fun y => cofactorVector u y j) x =
        (PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) j).comp (fderiv ℝ (cofactorVector u) x) :=
      ((PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) j).hasFDerivAt.comp x
        ((contDiff_cofactorVector (k := 1) hu).differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      EuclideanSpace.inner_single_right]
    simp
  simp_rw [hproj]
  exact sum_fderiv_cofactorVector_eq_zero hu.contDiffAt

/-- Pointwise bound on the cofactor vector in terms of `‖fderiv ℝ u x‖ ^ n`. -/
theorem norm_cofactorVector_le
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hu : DifferentiableAt ℝ u x) :
    ‖cofactorVector u x‖ ≤
      ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) * ‖fderiv ℝ u x‖ ^ n := by
  -- Bound each Jacobian matrix entry by `‖fderiv ℝ u x‖`.
  have hentry : ∀ i j : Fin (n + 1), |fderivMatrix u x i j| ≤ ‖fderiv ℝ u x‖ := fun i j => by
    have hcomp : fderiv ℝ (fun y => u y i) x =
        (PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) i).comp (fderiv ℝ u x) :=
      ((PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) i).hasFDerivAt.comp x
        hu.hasFDerivAt).fderiv
    rw [fderivMatrix_apply, hcomp, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    calc |fderiv ℝ u x (EuclideanSpace.single j 1) i|
        = ‖fderiv ℝ u x (EuclideanSpace.single j 1) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ := by simp [PiLp.norm_single]
  -- Bound each `n × n` minor determinant via `Matrix.det_le`.
  have hcomp_bd : ∀ j : Fin (n + 1),
      |cofactorVector u x j| ≤ (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := fun j => by
    rw [cofactorVector_apply, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero,
      Fin.succAbove_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa [Fintype.card_fin, nsmul_eq_mul] using
      Matrix.det_le (A := (fderivMatrix u x).submatrix Fin.succ j.succAbove)
        (abv := AbsoluteValue.abs) (fun i k => hentry _ _)
  -- Combine the `n + 1` components via `‖v‖₂ ≤ ∑ j, ‖v j‖`.
  calc ‖cofactorVector u x‖
      ≤ ∑ j : Fin (n + 1), ‖cofactorVector u x j‖ := by
        have hsq : ‖cofactorVector u x‖ ^ 2 = ∑ j : Fin (n + 1), ‖cofactorVector u x j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        have hle : ∑ j : Fin (n + 1), ‖cofactorVector u x j‖ ^ 2 ≤
            (∑ j : Fin (n + 1), ‖cofactorVector u x j‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
        nlinarith [norm_nonneg (cofactorVector u x),
          Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (n + 1)) _ =>
            norm_nonneg (cofactorVector u x j)]
    _ ≤ ∑ _j : Fin (n + 1), (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [Real.norm_eq_abs] using hcomp_bd j
    _ = ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) * ‖fderiv ℝ u x‖ ^ n := by
        simp [mul_assoc]

/-- `L^((n+1)/n)` bound for the cofactor vector in terms of `‖fderiv ℝ u‖_{L^{n+1}}^n`. -/
theorem eLpNorm_cofactorVector_le (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 1 u) :
    eLpNorm (cofactorVector u) (ENNReal.ofReal ((n + 1 : ℝ) / (n : ℝ))) μ ≤
      ENNReal.ofReal ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, div_zero, ENNReal.ofReal_zero,
      eLpNorm_exponent_zero
        (contDiff_cofactorVector (k := 0) (by simpa using hu)).continuous.aestronglyMeasurable,
      zero_le]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  -- Raise the pointwise cofactor bound to the power `p = (n + 1) / n` and integrate.
  set p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  set K : ℝ := (n + 1 : ℝ) * (Nat.factorial n : ℝ)
  have hp_pos : 0 < p := div_pos (by positivity) (by exact_mod_cast hn)
  have hp'_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hfu_meas : AEStronglyMeasurable (fderiv ℝ u) μ :=
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hσ_meas : AEStronglyMeasurable (cofactorVector u) μ :=
    (contDiff_cofactorVector (k := 0) (by simpa using hu)).continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hσ_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hfu_meas,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hp'_pos.le, one_div, one_div]
  have hpt : ∀ x, ‖cofactorVector u x‖ₑ ^ p ≤
      ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) := fun x => by
    have h2 : ‖cofactorVector u x‖ₑ ≤ ENNReal.ofReal K * ‖fderiv ℝ u x‖ₑ ^ n := by
      simp only [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal (norm_cofactorVector_le (hu.differentiable one_ne_zero x))
    calc ‖cofactorVector u x‖ₑ ^ p
        ≤ (ENNReal.ofReal K * ‖fderiv ℝ u x‖ₑ ^ n) ^ p := by gcongr
      _ = ENNReal.ofReal K ^ p * (‖fderiv ℝ u x‖ₑ ^ n) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      _ = ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 2; simp only [p]; field_simp
  calc (∫⁻ x, ‖cofactorVector u x‖ₑ ^ p ∂μ) ^ p⁻¹
      ≤ (∫⁻ x, ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ p⁻¹ := by
        gcongr with x; exact hpt x
    _ = (ENNReal.ofReal K ^ p * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ p⁻¹ := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
    _ = (ENNReal.ofReal K ^ p) ^ p⁻¹ *
          (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ p⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp_pos.le)
    _ = ENNReal.ofReal K *
          ((∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ ((n + 1 : ℝ)⁻¹)) ^ n := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 2; simp only [p]; field_simp

/-- Helper: the `L^{n+1}` norm of `∇(u · 0)` is at most that of `fderiv ℝ u`. -/
private theorem eLpNorm_gradient_coord_zero_le (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 1 u) :
    eLpNorm (∇ (fun z => u z 0)) (ENNReal.ofReal (n + 1 : ℝ)) μ ≤
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ := by
  refine eLpNorm_mono
    ((((contDiff_piLp (p := 2)).1 hu) 0).continuous_gradient one_ne_zero).aestronglyMeasurable
    fun x => ?_
  rw [norm_gradient_eq_norm_fderiv]
  have hcomp : fderiv ℝ (fun y => u y 0) x =
      (PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) 0).comp (fderiv ℝ u x) :=
    ((PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt.comp x
      (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [hcomp]
  calc ‖(PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))).comp (fderiv ℝ u x)‖
      ≤ ‖PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))‖ * ‖fderiv ℝ u x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ u x‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa using PiLp.norm_apply_le v (0 : Fin (n + 1))
    _ = ‖fderiv ℝ u x‖ := one_mul _

/-- **The Coifman–Lions–Meyer–Semmes Jacobian estimate in `H¹` (maximal-function form).**
For `n ≥ 1` (dimension `n + 1 ≥ 2`), an additive Haar measure `μ`, and `φ ∈ C_c¹(B(0, 1))` with
`‖∇φ‖ ≤ M`, there exists a finite constant `C = C(n, M, μ)` such that every `C²` map
`u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))` satisfies

`∫⁻ x, M_φ(det ∇u)(x) ∂μ ≤ C · ‖Du‖_{L^{n+1}(μ)}^{n+1}`. -/
theorem exists_lintegral_mollifierMaximalFunction_det_fderivMatrix_le
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [μ.IsAddHaarMeasure]
    (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
        ContDiff ℝ 2 u →
        ∫⁻ x, mollifierMaximalFunction μ φ
            (fun y => (fderivMatrix u y).det) x ∂μ ≤
          C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  set p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  have hp : p.HolderConjugate (n + 1 : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hn_pos).2 (by linarith), ?_⟩
    simp only [p]; field_simp
  obtain ⟨C₁, hC₁_ne, hC₁⟩ :=
    exists_lintegral_mollifierMaximalFunction_inner_gradient_le μ hdim hp hφ hsupp hM
  set K : ℝ := (n + 1 : ℝ) * (Nat.factorial n : ℝ)
  refine ⟨C₁ * ENNReal.ofReal K, ENNReal.mul_ne_top hC₁_ne ENNReal.ofReal_ne_top, fun {u} hu => ?_⟩
  have hdet_eq :
      (fun y => (fderivMatrix u y).det) =
        fun y => ⟪cofactorVector u y, ∇ (fun z => u z 0) y⟫ :=
    funext fun y => det_fderivMatrix_eq_inner_cofactorVector_gradient u y
  rw [hdet_eq]
  have hmain := hC₁ (isSolenoidalOn_cofactorVector μ ⊤ hu)
    ((((contDiff_piLp (p := 2)).1 hu) 0).of_le one_le_two)
  have hσ_norm := eLpNorm_cofactorVector_le μ (hu.of_le one_le_two)
  have hgrad0_norm := eLpNorm_gradient_coord_zero_le μ (hu.of_le one_le_two)
  calc ∫⁻ x, mollifierMaximalFunction μ φ
          (fun y => ⟪cofactorVector u y, ∇ (fun z => u z 0) y⟫) x ∂μ
      ≤ C₁ * eLpNorm (cofactorVector u) (ENNReal.ofReal p) μ *
          eLpNorm (∇ (fun z => u z 0)) (ENNReal.ofReal (n + 1 : ℝ)) μ := hmain
    _ ≤ C₁ * (ENNReal.ofReal K * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ n) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ := by gcongr
    _ = C₁ * ENNReal.ofReal K *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ (n + 1) := by
        rw [pow_succ]; ring

end Definitions

end TauCeti
