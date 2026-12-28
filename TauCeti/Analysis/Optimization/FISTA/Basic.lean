/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Optimization.GradientDescent.Convex

/-!
# FISTA and Nesterov's accelerated gradient method

FISTA (the fast iterative shrinkage-thresholding algorithm of Beck and Teboulle) accelerates a
step map `T : E → E`, usually a proximal gradient step, by extrapolation. Starting from `x₀` and
`t₁ = 1`, it sets `x_k = T y_k`, `t_{k+1} = (1 + √(1 + 4 t_k ^ 2)) / 2` and
`y_{k+1} = x_k + ((t_k - 1) / t_{k+1}) • (x_k - x_{k-1})`, with `y₁ = x₀`.
Here the method is iterated on the state `(x_k, x_{k-1}, t_k)` from `(x₀, x₀, 0)`: the first step
gives `(T x₀, x₀, 1)`, and the `k`-th state holds `x_k` for every `k`.

The only property of `T` the convergence proof uses is the **descent inequality** at a step
size `η > 0`:

`2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2`

for all `y` and all `x` in a set `S` containing the values of `T`. For a convex `K`-smooth `f`
and `η * K ≤ 1`, the gradient step `T = gradientStep f η` satisfies it with `F = f` and
`S = Set.univ` (`ConvexOn.mul_apply_gradientStep_sub_le`), and FISTA is then Nesterov's
accelerated gradient method. For a proximal gradient step this is the fundamental inequality of
Beck (2017, Theorem 10.16), with `F = f + g` and `S` the effective domain of `g`.

From the descent inequality at `x = x_k` and at a comparison point `z ∈ S`, and the identity
`t_{k+1} ^ 2 - t_{k+1} = t_k ^ 2`, the quantity

`2 * η * t_k ^ 2 * (F x_k - F z) + ‖t_k • x_k - (t_k - 1) • x_{k-1} - z‖ ^ 2`

is nonincreasing in `k`, so it is at most `‖x₀ - z‖ ^ 2`. As `t_k ≥ (k + 1) / 2` for `k ≥ 1`, this
gives the `O(1 / k ^ 2)` rate

`F x_k - F z ≤ 2 * ‖x₀ - z‖ ^ 2 / (η * (k + 1) ^ 2)`,

against `O(1 / k)` for gradient descent (`TauCeti.gradientDescent_convex_rate`). The comparison
point need not be a minimizer; taking a minimizer `z = x⋆` gives the rate on the suboptimality.

## Main definitions

* `TauCeti.fistaMomentum`: the momentum sequence `t_k`, with `t₀ = 0` and `t₁ = 1`.
* `TauCeti.fistaStep`: one step of FISTA on the state `(x_k, x_{k-1}, t_k)`.
* `TauCeti.fista`: the `k`-th state of FISTA from `x₀`.

## Main statements

* `TauCeti.fistaMomentum_succ_sq_sub`: `t_{k+1} ^ 2 - t_{k+1} = t_k ^ 2`.
* `TauCeti.add_one_div_two_le_fistaMomentum`: `t_k ≥ (k + 1) / 2` for `k ≥ 1`.
* `TauCeti.fista_lyapunov_le`: the Lyapunov function of FISTA stays below its initial value.
* `TauCeti.fista_rate_of_descent`: the `O(1 / k ^ 2)` rate of FISTA for a step map with the
  descent inequality.
* `TauCeti.fista_gradientStep_convex_rate`: the `O(1 / k ^ 2)` rate of Nesterov's accelerated
  gradient method on a convex `K`-smooth function with `η * K ≤ 1`.

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. **2** (2009), 183–202, Lemmas 4.1–4.3 and Theorem 4.4.
* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorems 10.16 and 10.34.
* Yu. Nesterov, *A method for solving the convex programming problem with convergence rate
  `O(1/k²)`*, Dokl. Akad. Nauk SSSR **269** (1983), 543–547.
-/

public section

open scoped NNReal RealInnerProductSpace

namespace TauCeti

/-! ### The momentum sequence -/

/-- The momentum sequence of FISTA: `t₀ = 0` and `t_{k+1} = (1 + √(1 + 4 * t_k ^ 2)) / 2`, so that
`t₁ = 1`. -/
noncomputable def fistaMomentum : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + √(1 + 4 * fistaMomentum k ^ 2)) / 2

@[simp]
theorem fistaMomentum_zero : fistaMomentum 0 = 0 :=
  (rfl)

theorem fistaMomentum_succ (k : ℕ) :
    fistaMomentum (k + 1) = (1 + √(1 + 4 * fistaMomentum k ^ 2)) / 2 :=
  (rfl)

@[simp]
theorem fistaMomentum_one : fistaMomentum 1 = 1 := by
  norm_num [fistaMomentum_succ]

/-- **The defining identity of the FISTA momentum**: `t_{k+1} ^ 2 - t_{k+1} = t_k ^ 2`. -/
theorem fistaMomentum_succ_sq_sub (k : ℕ) :
    fistaMomentum (k + 1) ^ 2 - fistaMomentum (k + 1) = fistaMomentum k ^ 2 := by
  have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * fistaMomentum k ^ 2)
  rw [fistaMomentum_succ]
  linear_combination h / 4

/-- Each step increases the FISTA momentum by at least `1 / 2`. -/
theorem fistaMomentum_add_half_le (k : ℕ) : fistaMomentum k + 1 / 2 ≤ fistaMomentum (k + 1) := by
  rw [fistaMomentum_succ]
  have h : |2 * fistaMomentum k| ≤ √(1 + 4 * fistaMomentum k ^ 2) :=
    Real.abs_le_sqrt (by nlinarith)
  linarith [le_abs_self (2 * fistaMomentum k)]

theorem fistaMomentum_nonneg (k : ℕ) : 0 ≤ fistaMomentum k := by
  induction k with
  | zero => simp
  | succ k ih => linarith [fistaMomentum_add_half_le k]

/-- **Growth of the FISTA momentum**: `(k + 1) / 2 ≤ t_k` for `k ≥ 1`. -/
theorem add_one_div_two_le_fistaMomentum {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) / 2 ≤ fistaMomentum k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    push_cast
    linarith [fistaMomentum_add_half_le k]

theorem one_le_fistaMomentum {k : ℕ} (hk : 1 ≤ k) : 1 ≤ fistaMomentum k := by
  have h := add_one_div_two_le_fistaMomentum hk
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-! ### The iteration -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of FISTA for the step map `T` on the state `(x_k, x_{k-1}, t_k)`: with
`t_{k+1} = (1 + √(1 + 4 * t_k ^ 2)) / 2` and the extrapolated point
`y = x_k + ((t_k - 1) / t_{k+1}) • (x_k - x_{k-1})`, the new state is `(T y, x_k, t_{k+1})`. -/
noncomputable def fistaStep (T : E → E) (s : E × E × ℝ) : E × E × ℝ :=
  let t' := (1 + √(1 + 4 * s.2.2 ^ 2)) / 2
  (T (s.1 + ((s.2.2 - 1) / t') • (s.1 - s.2.1)), s.1, t')

/-- The `k`-th state `(x_k, x_{k-1}, t_k)` of FISTA for the step map `T`, started from
`(x₀, x₀, 0)`. The first step gives `(T x₀, x₀, 1)` (`TauCeti.fista_one`). -/
noncomputable def fista (T : E → E) (x₀ : E) (k : ℕ) : E × E × ℝ :=
  (fistaStep T)^[k] (x₀, x₀, 0)

theorem fistaStep_def (T : E → E) (s : E × E × ℝ) :
    fistaStep T s = (T (s.1 + ((s.2.2 - 1) / ((1 + √(1 + 4 * s.2.2 ^ 2)) / 2)) • (s.1 - s.2.1)),
      s.1, (1 + √(1 + 4 * s.2.2 ^ 2)) / 2) :=
  (rfl)

@[simp]
theorem fista_zero (T : E → E) (x₀ : E) : fista T x₀ 0 = (x₀, x₀, 0) :=
  (rfl)

theorem fista_succ (T : E → E) (x₀ : E) (k : ℕ) :
    fista T x₀ (k + 1) = fistaStep T (fista T x₀ k) := by
  rw [fista, fista, Function.iterate_succ_apply']

/-- The third component of the FISTA state is the momentum `t_k`. -/
@[simp]
theorem fista_snd_snd (T : E → E) (x₀ : E) (k : ℕ) : (fista T x₀ k).2.2 = fistaMomentum k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fista_succ, fistaStep_def, fistaMomentum_succ, ih]

/-- The second component of the state after `k + 1` steps is the iterate `x_k`. -/
@[simp]
theorem fista_succ_snd_fst (T : E → E) (x₀ : E) (k : ℕ) :
    (fista T x₀ (k + 1)).2.1 = (fista T x₀ k).1 := by
  rw [fista_succ, fistaStep_def]

/-- The iterate `x_{k+1}` of FISTA is the step map applied to the extrapolated point
`x_k + ((t_k - 1) / t_{k+1}) • (x_k - x_{k-1})`. -/
theorem fista_succ_fst (T : E → E) (x₀ : E) (k : ℕ) :
    (fista T x₀ (k + 1)).1 = T ((fista T x₀ k).1 + ((fistaMomentum k - 1) /
      fistaMomentum (k + 1)) • ((fista T x₀ k).1 - (fista T x₀ k).2.1)) := by
  rw [fista_succ, fistaStep_def, fistaMomentum_succ, fista_snd_snd]

/-- The first step of FISTA is a plain step of `T`. -/
@[simp]
theorem fista_one (T : E → E) (x₀ : E) : fista T x₀ 1 = (T x₀, x₀, 1) := by
  rw [fista_succ, fistaStep_def]
  norm_num

/-! ### The rate -/

/-- The weighted identity behind the FISTA Lyapunov function: the differences
`‖y - a‖ ^ 2 - ‖p - a‖ ^ 2` and `‖y - z‖ ^ 2 - ‖p - z‖ ^ 2`, summed with weights `t - 1` and `1`
and multiplied by `t`, give `‖t • y - c‖ ^ 2 - ‖t • p - c‖ ^ 2` with `c = (t - 1) • a + z`. -/
private theorem mul_add_norm_sq_sub_norm_sq (t : ℝ) (y p a z : E) :
    t * ((t - 1) * (‖y - a‖ ^ 2 - ‖p - a‖ ^ 2) + (‖y - z‖ ^ 2 - ‖p - z‖ ^ 2)) =
      ‖t • y - (t - 1) • a - z‖ ^ 2 - ‖t • p - (t - 1) • a - z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, real_inner_comm, RCLike.conj_to_real]
  ring

variable {F : E → ℝ} {T : E → E} {S : Set E} {η : ℝ}

/-- One step of the FISTA Lyapunov function: it does not increase from `k` to `k + 1`. -/
private theorem fista_lyapunov_succ_le
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {z : E} (hz : z ∈ S) (x₀ : E) (k : ℕ) :
    2 * η * fistaMomentum (k + 1) ^ 2 * (F (fista T x₀ (k + 1)).1 - F z) +
        ‖fistaMomentum (k + 1) • (fista T x₀ (k + 1)).1 -
          (fistaMomentum (k + 1) - 1) • (fista T x₀ (k + 1)).2.1 - z‖ ^ 2 ≤
      2 * η * fistaMomentum k ^ 2 * (F (fista T x₀ k).1 - F z) +
        ‖fistaMomentum k • (fista T x₀ k).1 -
          (fistaMomentum k - 1) • (fista T x₀ k).2.1 - z‖ ^ 2 := by
  have haS (j : ℕ) : (fista T x₀ (j + 1)).1 ∈ S := by
    rw [fista_succ_fst]
    exact hTS _
  set a := (fista T x₀ k).1
  set b := (fista T x₀ k).2.1
  set t := fistaMomentum k
  set t' := fistaMomentum (k + 1)
  set y := a + ((t - 1) / t') • (a - b)
  have hp : (fista T x₀ (k + 1)).1 = T y := fista_succ_fst T x₀ k
  rw [fista_succ_snd_fst, hp]
  have ht' : 1 ≤ t' := one_le_fistaMomentum le_add_self
  have hid : t' ^ 2 - t' = t ^ 2 := fistaMomentum_succ_sq_sub k
  have hty : t' • y - (t' - 1) • a - z = t • a - (t - 1) • b - z := by
    simp only [y, smul_add, smul_smul, mul_div_cancel₀ _ (by positivity : t' ≠ 0)]
    module
  have hcomb := mul_add_norm_sq_sub_norm_sq t' y (T y) a z
  rw [hty] at hcomb
  have hzT := hT y z hz
  -- At `k = 0` the iterate `a = x₀` need not lie in `S`, but then its weight `t' - 1` is `0`.
  have haT : (t' - 1) * (2 * η * (F (T y) - F a)) ≤ (t' - 1) * (‖y - a‖ ^ 2 - ‖T y - a‖ ^ 2) := by
    rcases k with _ | k
    · simp [t']
    · exact mul_le_mul_of_nonneg_left (hT y a (haS k)) (by linarith)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add haT hzT) (by linarith : 0 ≤ t')
  linear_combination hsum + hcomb + 2 * η * (F a - F z) * hid

/-- **The Lyapunov function of FISTA.** Let `T` satisfy the descent inequality
`2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2` for all `y` and all `x ∈ S`, where `S`
contains the values of `T` and the comparison point `z`. Then along FISTA, for every `k`,
`2 * η * t_k ^ 2 * (F x_k - F z) + ‖t_k • x_k - (t_k - 1) • x_{k-1} - z‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2`. -/
theorem fista_lyapunov_le
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {z : E} (hz : z ∈ S) (x₀ : E) (k : ℕ) :
    2 * η * fistaMomentum k ^ 2 * (F (fista T x₀ k).1 - F z) +
        ‖fistaMomentum k • (fista T x₀ k).1 - (fistaMomentum k - 1) • (fista T x₀ k).2.1 - z‖ ^ 2 ≤
      ‖x₀ - z‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => exact (fista_lyapunov_succ_le hT hTS hz x₀ k).trans ih

/-- **The `O(1 / k ^ 2)` rate of FISTA.** Let `0 < η` and let `T` satisfy the descent inequality
`2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2` for all `y` and all `x ∈ S`, where `S`
contains the values of `T` and the comparison point `z`. Then for `k ≥ 1` the `k`-th iterate of
FISTA satisfies `F x_k - F z ≤ 2 * ‖x₀ - z‖ ^ 2 / (η * (k + 1) ^ 2)`. -/
theorem fista_rate_of_descent (hη : 0 < η)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {z : E} (hz : z ∈ S) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    F (fista T x₀ k).1 - F z ≤ 2 * ‖x₀ - z‖ ^ 2 / (η * (k + 1) ^ 2) := by
  have hL := fista_lyapunov_le hT hTS hz x₀ k
  have ht := add_one_div_two_le_fistaMomentum hk
  set d := F (fista T x₀ k).1 - F z
  set t := fistaMomentum k
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt d 0 with hd | hd
  · nlinarith [sq_nonneg ‖x₀ - z‖, mul_nonpos_of_nonpos_of_nonneg hd
      (by positivity : 0 ≤ η * ((k : ℝ) + 1) ^ 2)]
  · have h2 : (k : ℝ) + 1 ≤ 2 * t := by linarith
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ 4 * t ^ 2 := by
      nlinarith [mul_le_mul h2 h2 (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hη hd).le,
      sq_nonneg ‖t • (fista T x₀ k).1 - (t - 1) • (fista T x₀ k).2.1 - z‖]

/-- **The `O(1 / k ^ 2)` rate of Nesterov's accelerated gradient method.** Let `f` be convex and
`K`-smooth, and `0 < η` with `η * K ≤ 1`. Then for `k ≥ 1` the `k`-th iterate of FISTA with the
gradient step `gradientStep f η` satisfies
`f x_k - f u ≤ 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2)` for every `u`; taking `u` a minimizer bounds
the suboptimality. -/
theorem fista_gradientStep_convex_rate [CompleteSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) (hη : 0 < η) (hηK : η * K ≤ 1)
    (x₀ u : E) {k : ℕ} (hk : 1 ≤ k) :
    f (fista (gradientStep f η) x₀ k).1 - f u ≤ 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2) :=
  fista_rate_of_descent hη
    (fun _ _ _ ↦ hc.mul_apply_gradientStep_sub_le hf hη.le hηK (Set.mem_univ _) (Set.mem_univ _))
    (fun _ ↦ Set.mem_univ _) (Set.mem_univ u) x₀ hk

end TauCeti

end
