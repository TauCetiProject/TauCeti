/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Analysis.Normed.Group.Pi

/-!
# A closest-scalar prescription that fails subadditivity

For the pointwise `Algebra` on `Fin 3 → ℂ`, `scaledNorm` is twice the sup norm.
The extreme value theorem and strict convexity of complex disks give the unique
`closestScalar`. The resulting prescription `q` fails the triangle inequality.
-/

public section
namespace TauCeti.ClosestScalarExample

local notation "diagonal" => algebraMap ℂ (Fin 3 → ℂ)

/-- Twice the sup norm on the pointwise algebra `Fin 3 → ℂ`. -/
noncomputable def scaledNorm (x : Fin 3 → ℂ) : ℝ := 2 * ‖x‖

/-- The value of `scaledNorm` is twice the sup norm. -/
@[simp] theorem scaledNorm_apply (x : Fin 3 → ℂ) : scaledNorm x = 2 * ‖x‖ := (rfl)

/-- Every triple has a unique scalar minimizing its distance to the diagonal. -/
theorem existsUnique_closestScalar (x : Fin 3 → ℂ) :
    ∃! c : ℂ, ∀ d : ℂ, scaledNorm (x - diagonal c) ≤ scaledNorm (x - diagonal d) := by
  simp only [scaledNorm_apply, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  let f : ℂ → ℝ := fun c ↦ ‖x - diagonal c‖
  have hcont : Continuous f := (continuous_const.sub (continuous_pi fun _ ↦ continuous_id)).norm
  have hbound (c : ℂ) : dist (x 0) c ≤ f c := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (x - diagonal c) 0
  obtain ⟨c, hc⟩ := hcont.exists_forall_le
    (Filter.tendsto_atTop_mono hbound (tendsto_dist_left_cocompact_atTop (x 0)))
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  have hd' : ∀ t, f d ≤ f t := hd
  by_contra hne
  have hdist (z : ℂ) (i : Fin 3) : dist z (x i) ≤ f z := by
    rw [dist_comm, dist_eq_norm]
    exact norm_le_pi_norm (x - diagonal z) i
  let m : ℂ := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  have hm (i : Fin 3) : dist m (x i) < f c :=
    Metric.mem_ball.mp
      (combo_mem_ball_of_ne (Metric.mem_closedBall.mpr (hdist c i))
        (Metric.mem_closedBall.mpr ((hdist d i).trans (hd' c))) (Ne.symm hne)
        (by norm_num) (by norm_num) (by norm_num))
  have hpos : 0 < f c := (dist_nonneg (x := m) (y := x 0)).trans_lt (hm 0)
  have hlt : f m < f c := (pi_norm_lt_iff hpos).2 fun i ↦ by
    have hi := hm i
    rw [dist_comm, dist_eq_norm] at hi
    exact hi
  exact (not_lt_of_ge (hc m)) hlt

/-- The unique scalar minimizing the `scaledNorm` distance to the diagonal. -/
noncomputable def closestScalar (x : Fin 3 → ℂ) : ℂ :=
  (existsUnique_closestScalar x).exists.choose

/-- The `scaledNorm` distance to `closestScalar x` is no larger than to any scalar `d`. -/
theorem closestScalar_min (x : Fin 3 → ℂ) (d : ℂ) :
    scaledNorm (x - diagonal (closestScalar x)) ≤ scaledNorm (x - diagonal d) :=
  (existsUnique_closestScalar x).exists.choose_spec d

/-- If the distance to `c` is at most the distance between two coordinates, then it is
equal to that distance and `c` is the closest scalar. -/
theorem closestScalar_eq_and_scaledNorm_sub_eq_of_le
    (x : Fin 3 → ℂ) {c : ℂ} (i j : Fin 3)
    (h : scaledNorm (x - diagonal c) ≤ ‖x i - x j‖) :
    closestScalar x = c ∧ scaledNorm (x - diagonal c) = ‖x i - x j‖ := by
  have hlower (d : ℂ) : ‖x i - x j‖ ≤ scaledNorm (x - diagonal d) := by
    have hdiff : ‖(x i - d) - (x j - d)‖ ≤ scaledNorm (x - diagonal d) :=
      Pi.norm_sub_le_two_mul_norm (x - diagonal d) i j
    rwa [sub_sub_sub_cancel_right] at hdiff
  have hmin (d : ℂ) : scaledNorm (x - diagonal c) ≤ scaledNorm (x - diagonal d) :=
    h.trans (hlower d)
  obtain ⟨z, _, hz⟩ := existsUnique_closestScalar x
  exact ⟨(hz _ (closestScalar_min x)).trans (hz _ hmin).symm, le_antisymm h (hlower c)⟩

/-- The triple with coordinates `-1`, `1`, and `Complex.I`. -/
def a : Fin 3 → ℂ := ![-1, 1, Complex.I]

/-- The coordinates of `a`. -/
@[simp] theorem a_apply (i : Fin 3) : a i = ![-1, 1, Complex.I] i := (rfl)

/-- The triple with coordinates `1`, `1`, and `Complex.I`. -/
def b : Fin 3 → ℂ := ![1, 1, Complex.I]

/-- The coordinates of `b`. -/
@[simp] theorem b_apply (i : Fin 3) : b i = ![1, 1, Complex.I] i := (rfl)

/-- The prescription adds the distance to the diagonal and the modulus of the closest scalar. -/
noncomputable def q (x : Fin 3 → ℂ) : ℝ :=
  scaledNorm (x - diagonal (closestScalar x)) + ‖closestScalar x‖

/-- The value of `q` is the sum of the distance and the modulus of the closest scalar. -/
@[simp] theorem q_apply (x : Fin 3 → ℂ) :
    q x = scaledNorm (x - diagonal (closestScalar x)) + ‖closestScalar x‖ := (rfl)

/-- The closest scalar to `a` is zero, at distance `2`. -/
theorem closestScalar_a_and_distance : closestScalar a = 0 ∧ scaledNorm (a - diagonal 0) = 2 := by
  have hdiam : ‖a 0 - a 1‖ = 2 := by
    have h : a 0 - a 1 = -2 := by norm_num
    rw [h, norm_neg]
    norm_num [Complex.norm_natCast]
  rw [← hdiam]
  apply closestScalar_eq_and_scaledNorm_sub_eq_of_le a 0 1
  rw [hdiam, scaledNorm_apply, ← le_div_iff₀' (by norm_num : (0 : ℝ) < 2), div_self two_ne_zero]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  fin_cases i <;> norm_num [Pi.sub_apply]

/-- The closest scalar to `b` is the midpoint of `1` and `Complex.I`, at distance `√2`. -/
theorem closestScalar_b_and_distance :
    closestScalar b = (1 + Complex.I) / 2 ∧
      scaledNorm (b - diagonal ((1 + Complex.I) / 2)) = Real.sqrt 2 := by
  have hdiam : ‖b 0 - b 2‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [← hdiam]
  apply closestScalar_eq_and_scaledNorm_sub_eq_of_le b 0 2
  rw [hdiam, scaledNorm_apply, ← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases i <;>
    norm_num [Pi.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- The closest scalar to `a + b` is `1 + Complex.I`, at distance `2 * √2`. -/
theorem closestScalar_add_and_distance :
    closestScalar (a + b) = 1 + Complex.I ∧
      scaledNorm (a + b - diagonal (1 + Complex.I)) = 2 * Real.sqrt 2 := by
  have hdiam : ‖(a + b) 1 - (a + b) 2‖ = 2 * Real.sqrt 2 := by
    rw [Complex.norm_def]
    have hsq : Complex.normSq ((a + b) 1 - (a + b) 2) = 4 * 2 := by
      norm_num [Pi.add_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
    have hfour : Real.sqrt 4 = 2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    rw [hsq, Real.sqrt_mul (by norm_num), hfour]
  rw [← hdiam]
  apply closestScalar_eq_and_scaledNorm_sub_eq_of_le (a + b) 1 2
  rw [hdiam, scaledNorm_apply, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).2
  rw [Complex.sq_norm]
  fin_cases i <;>
    norm_num [Pi.add_apply, Pi.sub_apply, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im]

/-- The closest scalar to `a` is zero. -/
@[simp] theorem closestScalar_a : closestScalar a = 0 := closestScalar_a_and_distance.1

/-- The closest scalar to `b` is the midpoint of `1` and `Complex.I`. -/
@[simp] theorem closestScalar_b : closestScalar b = (1 + Complex.I) / 2 :=
  closestScalar_b_and_distance.1

/-- The closest scalar to `a + b` is `1 + Complex.I`. -/
@[simp] theorem closestScalar_add : closestScalar (a + b) = 1 + Complex.I :=
  closestScalar_add_and_distance.1

/-- The prescription takes the value `2` at `a`. -/
theorem q_a : q a = 2 := by
  simp only [q_apply, closestScalar_a, closestScalar_a_and_distance.2, norm_zero, add_zero]

/-- The prescription takes the value `3 * Real.sqrt 2 / 2` at `b`. -/
theorem q_b : q b = 3 * Real.sqrt 2 / 2 := by
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num [Complex.norm_natCast]
  have hcenter : ‖((1 + Complex.I) / 2 : ℂ)‖ = Real.sqrt 2 / 2 := by
    rw [norm_div, htwo]
    congr 1
    simpa [one_add_one_eq_two] using Complex.norm_add_mul_I 1 1
  rw [q_apply, closestScalar_b, closestScalar_b_and_distance.2, hcenter]
  ring

/-- The prescription takes the value `3 * Real.sqrt 2` at `a + b`. -/
theorem q_add : q (a + b) = 3 * Real.sqrt 2 := by
  have hcenter : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    simpa [one_add_one_eq_two] using Complex.norm_add_mul_I 1 1
  rw [q_apply, closestScalar_add, closestScalar_add_and_distance.2, hcenter]
  ring

/-- The prescription `q` violates the triangle inequality at `a` and `b`. -/
theorem q_triangle_counterexample : q a + q b < q (a + b) := by
  rw [q_a, q_b, q_add]
  have h : (4 : ℝ) / 3 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

end TauCeti.ClosestScalarExample
