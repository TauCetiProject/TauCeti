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

For a unital Banach algebra whose unit does not have norm one, a proposed renorming adds
the distance to the scalar multiples of the unit and the modulus of a closest scalar.
On `Fin 3 → ℂ` with pointwise multiplication, `scaledNorm` is the submultiplicative Banach
algebra norm given by twice the sup norm, so the unit has norm two. The minimizer
`closestScalar` is unique, so the failure of the triangle inequality for `q`, proved in
`q_triangle_counterexample`, is independent of any choice of minimizer.
-/

public section
namespace TauCeti.ClosestScalarExample

local notation "diagonal" => algebraMap ℂ (Fin 3 → ℂ)

/-- Twice the sup norm on `Fin 3 → ℂ`, giving the unit norm two. -/
noncomputable def scaledNorm (x : Fin 3 → ℂ) : ℝ := 2 * ‖x‖

/-- The value of `scaledNorm` is twice the sup norm. -/
@[simp] theorem scaledNorm_apply (x : Fin 3 → ℂ) : scaledNorm x = 2 * ‖x‖ := (rfl)

/-- Subtracting a diagonal scalar subtracts it from each coordinate. -/
@[simp] theorem sub_diagonal_apply (x : Fin 3 → ℂ) (c : ℂ) (i : Fin 3) :
    (x - diagonal c) i = x i - c := by simp [Pi.algebraMap_apply]

/-- Every triple has a unique scalar minimizing its distance to the diagonal. -/
theorem existsUnique_closestScalar (x : Fin 3 → ℂ) :
    ∃! c : ℂ, ∀ d : ℂ, scaledNorm (x - diagonal c) ≤ scaledNorm (x - diagonal d) := by
  simp only [scaledNorm_apply, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  let f : ℂ → ℝ := fun c ↦ ‖x - diagonal c‖
  have hcont : Continuous f := (continuous_pi fun i ↦ by
    simp only [sub_diagonal_apply]
    exact continuous_const.sub continuous_id).norm
  have hbound (c : ℂ) (i : Fin 3) : dist c (x i) ≤ f c := by
    have h := norm_le_pi_norm (x - diagonal c) i
    simpa only [dist_comm c, dist_eq_norm, sub_diagonal_apply] using h
  obtain ⟨c, hc⟩ := hcont.exists_forall_le
    (Filter.tendsto_atTop_mono (fun d ↦ hbound d 0) (tendsto_dist_right_cocompact_atTop (x 0)))
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  by_contra hne
  let m : ℂ := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  have hm (i : Fin 3) : dist m (x i) < f c :=
    Metric.mem_ball.mp
      (combo_mem_ball_of_ne (Metric.mem_closedBall.mpr (hbound c i))
        (Metric.mem_closedBall.mpr ((hbound d i).trans (hd c))) (Ne.symm hne)
        (by norm_num) (by norm_num) (by norm_num))
  refine (not_lt_of_ge (hc m)) ((pi_norm_lt_iff (dist_nonneg.trans_lt (hm 0))).2 fun i ↦ ?_)
  simpa only [dist_comm m, dist_eq_norm, sub_diagonal_apply] using hm i

/-- The unique scalar minimizing the `scaledNorm` distance to the diagonal. -/
noncomputable def closestScalar (x : Fin 3 → ℂ) : ℂ := (existsUnique_closestScalar x).exists.choose

/-- The `scaledNorm` distance to `closestScalar x` is no larger than to any scalar `d`. -/
theorem closestScalar_min (x : Fin 3 → ℂ) (d : ℂ) :
    scaledNorm (x - diagonal (closestScalar x)) ≤ scaledNorm (x - diagonal d) :=
  (existsUnique_closestScalar x).exists.choose_spec d

/-- A scalar minimizing the distance to the diagonal equals `closestScalar x`. -/
theorem closestScalar_eq_of_forall_le {x : Fin 3 → ℂ} {c : ℂ}
    (h : ∀ d : ℂ, scaledNorm (x - diagonal c) ≤ scaledNorm (x - diagonal d)) :
    closestScalar x = c :=
  (existsUnique_closestScalar x).unique (closestScalar_min x) h

/-- The gap between two coordinates bounds the scaled distance to any diagonal scalar below. -/
theorem norm_sub_le_scaledNorm_sub_diagonal (x : Fin 3 → ℂ) (c : ℂ) (i j : Fin 3) :
    ‖x i - x j‖ ≤ scaledNorm (x - diagonal c) := by
  simpa only [scaledNorm_apply, sub_diagonal_apply, sub_sub_sub_cancel_right]
    using Pi.norm_sub_le_two_mul_norm (x - diagonal c) i j

/-- A scalar attaining at most the coordinate gap is the closest scalar. -/
theorem closestScalar_eq_of_le {x : Fin 3 → ℂ} {c : ℂ} {i j : Fin 3}
    (h : scaledNorm (x - diagonal c) ≤ ‖x i - x j‖) : closestScalar x = c :=
  closestScalar_eq_of_forall_le fun d ↦ h.trans (norm_sub_le_scaledNorm_sub_diagonal x d i j)

/-- A scaled distance at most the coordinate gap is equal to that gap. -/
theorem scaledNorm_sub_diagonal_eq_of_le {x : Fin 3 → ℂ} {c : ℂ} {i j : Fin 3}
    (h : scaledNorm (x - diagonal c) ≤ ‖x i - x j‖) :
    scaledNorm (x - diagonal c) = ‖x i - x j‖ :=
  h.antisymm (norm_sub_le_scaledNorm_sub_diagonal x c i j)

/-- The triple with coordinates `-1`, `1`, and `Complex.I`. -/
def a : Fin 3 → ℂ := ![-1, 1, Complex.I]

/-- The coordinates of `a`. -/
@[simp] theorem a_apply (i : Fin 3) : a i = ![-1, 1, Complex.I] i := (rfl)

/-- The triple with coordinates `1`, `1`, and `Complex.I`. -/
def b : Fin 3 → ℂ := ![1, 1, Complex.I]

/-- The coordinates of `b`. -/
@[simp] theorem b_apply (i : Fin 3) : b i = ![1, 1, Complex.I] i := (rfl)

/-- The proposed renorming adds the distance to the diagonal and the modulus of the minimizer. -/
noncomputable def q (x : Fin 3 → ℂ) : ℝ :=
  scaledNorm (x - diagonal (closestScalar x)) + ‖closestScalar x‖

/-- The value of `q` is the sum of the distance and the modulus of the closest scalar. -/
@[simp] theorem q_apply (x : Fin 3 → ℂ) :
    q x = scaledNorm (x - diagonal (closestScalar x)) + ‖closestScalar x‖ := (rfl)

/-- The first two coordinates of `a` are separated by `2`. -/
theorem norm_a_sub : ‖a 0 - a 1‖ = 2 := by
  have h : a 0 - a 1 = -(2 : ℂ) := by norm_num
  rw [h, norm_neg, Complex.norm_two]

/-- The scaled distance from `a` to the zero diagonal is `2`. -/
theorem scaledNorm_sub_diagonal_a : scaledNorm (a - diagonal 0) = 2 := by
  refine (scaledNorm_sub_diagonal_eq_of_le (i := 0) (j := 1) ?_).trans norm_a_sub
  rw [norm_a_sub, scaledNorm_apply, ← le_div_iff₀' zero_lt_two, div_self two_ne_zero]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by fin_cases i <;> norm_num

/-- The closest scalar to `a` is zero. -/
@[simp] theorem closestScalar_a : closestScalar a = 0 :=
  closestScalar_eq_of_le (scaledNorm_sub_diagonal_a.trans norm_a_sub.symm).le

/-- The gap between the first and third coordinates of `b` has the modulus of `1 + Complex.I`. -/
theorem norm_b_sub_eq_norm_one_add_I : ‖b 0 - b 2‖ = ‖(1 + Complex.I : ℂ)‖ := by
  rw [← Complex.norm_conj (1 + Complex.I)]
  congr 1; simp [Matrix.cons_val_two, Complex.conj_I, sub_eq_add_neg]

/-- The first and third coordinates of `b` are separated by `Real.sqrt 2`. -/
theorem norm_b_sub : ‖b 0 - b 2‖ = Real.sqrt 2 := by
  rw [norm_b_sub_eq_norm_one_add_I]
  simpa only [Complex.ofReal_one, one_mul, one_pow, one_add_one_eq_two] using
    Complex.norm_add_mul_I 1 1

/-- The scaled distance from `b` to the diagonal of `(1 + Complex.I) / 2` is `Real.sqrt 2`. -/
theorem scaledNorm_sub_diagonal_b :
    scaledNorm (b - diagonal ((1 + Complex.I) / 2)) = Real.sqrt 2 := by
  refine (scaledNorm_sub_diagonal_eq_of_le (i := 0) (j := 2) ?_).trans norm_b_sub
  rw [norm_b_sub, scaledNorm_apply, ← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [sub_diagonal_apply, Complex.sq_norm, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases i <;>
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- The closest scalar to `b` is the midpoint of `1` and `Complex.I`. -/
@[simp] theorem closestScalar_b : closestScalar b = (1 + Complex.I) / 2 :=
  closestScalar_eq_of_le (scaledNorm_sub_diagonal_b.trans norm_b_sub.symm).le

/-- The last two coordinates of `a + b` are separated by `2 * Real.sqrt 2`. -/
theorem norm_a_add_b_sub : ‖(a + b) 1 - (a + b) 2‖ = 2 * Real.sqrt 2 := by
  have h : (a + b) 1 - (a + b) 2 = 2 * (b 0 - b 2) := by
    simp only [Pi.add_apply, a_apply, b_apply, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h, norm_mul, Complex.norm_two, norm_b_sub]

/-- The scaled distance from `a + b` to the diagonal of `1 + Complex.I` is `2 * Real.sqrt 2`. -/
theorem scaledNorm_sub_diagonal_a_add_b :
    scaledNorm (a + b - diagonal (1 + Complex.I)) = 2 * Real.sqrt 2 := by
  refine (scaledNorm_sub_diagonal_eq_of_le (i := 1) (j := 2) ?_).trans norm_a_add_b_sub
  rw [norm_a_add_b_sub, scaledNorm_apply, mul_le_mul_iff_right₀ (by norm_num)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).2
  rw [sub_diagonal_apply, Complex.sq_norm]
  fin_cases i <;>
    norm_num [Pi.add_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]

/-- The closest scalar to `a + b` is `1 + Complex.I`. -/
@[simp] theorem closestScalar_a_add_b : closestScalar (a + b) = 1 + Complex.I :=
  closestScalar_eq_of_le (scaledNorm_sub_diagonal_a_add_b.trans norm_a_add_b_sub.symm).le

/-- The prescription takes the value `2` at `a`. -/
theorem q_a : q a = 2 := by
  simp only [q_apply, closestScalar_a, scaledNorm_sub_diagonal_a, norm_zero, add_zero]

/-- The prescription takes the value `3 * Real.sqrt 2 / 2` at `b`. -/
theorem q_b : q b = 3 * Real.sqrt 2 / 2 := by
  rw [q_apply, closestScalar_b, scaledNorm_sub_diagonal_b]
  rw [norm_div, Complex.norm_two, ← norm_b_sub_eq_norm_one_add_I, norm_b_sub]
  ring

/-- The prescription takes the value `3 * Real.sqrt 2` at `a + b`. -/
theorem q_a_add_b : q (a + b) = 3 * Real.sqrt 2 := by
  rw [q_apply, closestScalar_a_add_b, scaledNorm_sub_diagonal_a_add_b,
    ← norm_b_sub_eq_norm_one_add_I, norm_b_sub]
  ring

/-- The prescription `q` violates the triangle inequality at `a` and `b`. -/
theorem q_triangle_counterexample : q a + q b < q (a + b) := by
  rw [q_a, q_b, q_a_add_b]
  linarith [(Real.lt_sqrt (by norm_num : 0 ≤ (4 : ℝ) / 3)).2 (by norm_num : ((4 : ℝ) / 3)^2 < 2)]

end TauCeti.ClosestScalarExample
