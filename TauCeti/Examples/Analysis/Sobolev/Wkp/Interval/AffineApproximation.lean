/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.Sobolev.Wkp.Interval.SquareBoundaryValues
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Best affine approximation to the square on the unit interval

In the graph norm of `W^{2,2}(0,1)`, the closest affine function to `x²` is `x - 1/6`.
The error splits into three orthogonal contributions in the value component, two in
the first derivative, and a fixed second derivative. This gives both the quotient norm
`√(781/180)` modulo affine functions and the descended second-order seminorm `2`.
-/

public section

open MeasureTheory Real TauCeti.PDE

namespace TauCeti.Examples.UnitIntervalSquare

open Wkp

local notation "H" => Wkp volume (intervalDomain 0 1) 2 2
local notation "μ" => volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))

private theorem error_seminorm_sq {u : H} {a b : ℝ}
    (hu : (value 2 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ]
      fun x => x 0 ^ 2 - (a * x 0 + b)) {j : ℕ} (hj : j ≤ 2) :
    seminorm 2 j hj u ^ 2 =
      ∫ t in (0 : ℝ)..1, iteratedDeriv j (fun s : ℝ => s ^ 2 - (a * s + b)) t ^ 2 := by
  let f := fun s : ℝ => s ^ 2 - (a * s + b)
  have hf : ContDiff ℝ j (f ∘ lineEquiv.symm) := by unfold f; fun_prop
  have he : (value 2 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ] f ∘ lineEquiv.symm := by
    simpa only [Function.comp_def, lineEquiv_symm_apply, f] using hu
  rw [seminorm_sq_eq_integral_norm_iteratedFDeriv_sq_of_contDiffOn hj u hf.contDiffOn he]
  simp only [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, lineEquiv_symm_apply,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, sq_abs]
  rw [setIntegral_intervalDomain (fun t => iteratedDeriv j f t ^ 2),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- The three squared seminorms of the error against `a x + b`, in terms of its
slope defect and mean error. -/
theorem seminorms_sq_of_value_ae_eq_square_sub_affine {u : H} {a b : ℝ}
    (hu : (value 2 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ]
      fun x => x 0 ^ 2 - (a * x 0 + b)) :
    seminorm 2 0 (by decide) u ^ 2 = 1 / 180 + (a - 1) ^ 2 / 12 + (a / 2 + b - 1 / 3) ^ 2 ∧
    seminorm 2 1 (by decide) u ^ 2 = 1 / 3 + (a - 1) ^ 2 ∧
    seminorm 2 2 le_rfl u ^ 2 = 4 := by
  have hd : deriv (fun s : ℝ => s ^ 2 - (a * s + b)) = fun s => 2 * s - a := by
    ext s
    rw [deriv_fun_sub] <;> first | fun_prop | simp
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [error_seminorm_sq hu]
  on_goal 3 => norm_num [iteratedDeriv_succ, hd]
  on_goal 1 =>
    have expand (t : ℝ) : (t ^ 2 - (a * t + b)) ^ 2 =
        t ^ 4 + (-2 * a) * t ^ 3 + (a ^ 2 - 2 * b) * t ^ 2 + (2 * a * b) * t + b ^ 2 := by
      ring
    simp only [iteratedDeriv_zero, expand]
  on_goal 2 =>
    have expand (t : ℝ) : (2 * t - a) ^ 2 = 4 * t ^ 2 + (-4 * a) * t + a ^ 2 := by ring
    simp only [iteratedDeriv_one, hd, expand]
  -- Integrate the two expanded squares term by term.
  all_goals
    repeat' rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_const_mul _ (fun x : ℝ => x)]
    norm_num [intervalIntegral.integral_const_mul, integral_pow, integral_id]
    ring

/-- The order zero, one and two seminorms of the square itself. -/
theorem seminorms_squareClass :
    seminorm 2 0 (by decide) (squareClass 2) = 1 / √5 ∧
    seminorm 2 1 (by decide) (squareClass 2) = 2 / √3 ∧
    seminorm 2 2 le_rfl (squareClass 2) = 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := seminorms_sq_of_value_ae_eq_square_sub_affine
    (u := squareClass 2) (a := 0) (b := 0) (by simpa using value_squareClass_ae 2)
  have hfour : √(4 : ℝ) = 2 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (apply_nonneg _ _), h₀]
    norm_num
  · rw [← Real.sqrt_sq (apply_nonneg _ _), h₁]
    norm_num [hfour]
  · rw [← Real.sqrt_sq (apply_nonneg _ _), h₂]
    norm_num [hfour]

/-- Modulo affine functions the second-order seminorm of the square is still `2`. -/
theorem quotientSeminorm_squareClass :
    quotientSeminorm 1 (Submodule.Quotient.mk (squareClass 2)) = 2 :=
  (quotientSeminorm_mk 1 (squareClass 2)).trans seminorms_squareClass.2.2

/-- The squared distance to an affine function, minimized at slope `1` and intercept `-1/6`. -/
theorem dist_sq_squareClass_of_affine {v : H} {a b : ℝ}
    (hv : (value 2 v : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ] fun x => a * x 0 + b) :
    dist (squareClass 2) v ^ 2 =
      781 / 180 + 13 / 12 * (a - 1) ^ 2 + (a / 2 + b - 1 / 3) ^ 2 := by
  have he := (value_sub_ae 2 (squareClass 2) v).trans ((value_squareClass_ae 2).sub hv)
  obtain ⟨h₀, h₁, h₂⟩ := seminorms_sq_of_value_ae_eq_square_sub_affine
    (u := squareClass 2 - v) (a := a) (b := b) he
  rw [dist_eq_norm, norm_sq_eq_sum_seminorm_sq, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h₀, h₁, h₂]
  ring

private theorem affine_coefficients {v : H} (hv : v ∈ polynomialClasses 2 1) :
    ∃ a b : ℝ, (value 2 v : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ] fun x => a * x 0 + b := by
  obtain ⟨q, hq, hvq⟩ := mem_polynomialClasses_iff.mp hv
  obtain ⟨g, rfl⟩ := mem_polynomialsDegLE_one_iff.mp hq
  refine ⟨g.linear (lineEquiv 1), g 0, hvq.trans (Filter.Eventually.of_forall fun x => ?_)⟩
  have hx : x 0 • lineEquiv 1 = x := by rw [← map_smul]; simp
  have hlin : g.linear x = g.linear (lineEquiv 1) * x 0 := by
    calc g.linear x = g.linear (x 0 • lineEquiv 1) := congrArg g.linear hx.symm
         _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]
  simpa only [vadd_eq_add, add_zero, hlin] using g.map_vadd 0 x

/-- The graph norm of the class of the square modulo all affine functions. -/
theorem norm_mkQL_squareClass :
    ‖(polynomialClasses 2 1).mkQL (squareClass 2)‖ = √(781 / 180) := by
  rw [Submodule.norm_mkQL_apply]
  apply le_antisymm
  · let q : polynomialsDegLE (Fin 1) 1 :=
      ⟨fun x => x 0 - 1 / 6, (polynomialsDegLE (Fin 1) 1).sub_mem
        ((coordinate_mem_polynomialsDegLE_iff (Fin 1) 1 0).2 le_rfl)
        (const_mem_polynomialsDegLE (Fin 1) 1 (1 / 6))⟩
    let v : H := polynomialL isBounded_intervalDomain 2 1 q
    have hv : (value 2 v : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ] q :=
      value_polynomialL_ae isBounded_intervalDomain 2 1 q
    have hmem : v ∈ polynomialClasses 2 1 := mem_polynomialClasses_iff.mpr ⟨q, q.property, hv⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    have he := dist_sq_squareClass_of_affine (v := v) (a := 1) (b := -(1 / 6))
      (by simpa [sub_eq_add_neg, q] using hv)
    rw [← Real.sqrt_sq dist_nonneg, he]
    norm_num
  · refine (Metric.le_infDist (Submodule.nonempty _)).mpr fun v hv => ?_
    obtain ⟨a, b, hab⟩ := affine_coefficients hv
    rw [Real.sqrt_le_iff, dist_sq_squareClass_of_affine hab]
    exact ⟨dist_nonneg, (le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (sq_nonneg _))⟩

end TauCeti.Examples.UnitIntervalSquare
