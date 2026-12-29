/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Analysis.ODE.OneStep.Basic
import TauCeti.Analysis.ODE.Gronwall.Discrete

/-!
# Meshwise residual certificates for ODE reconstructions

Let `y` solve `y' = f (t, y)` on `[a, t_N]`, where `t_n = TauCeti.meshNode a h n` are the nodes of
a mesh with nonnegative steps `h n`. Suppose that a numerical method supplies, on each interval
`[t_n, t_(n+1)]`, a continuous curve `U n` with a right derivative `U' n` on `[t_n, t_(n+1))`
whose *residual* `‖U' n t - f t (U n t)‖` is bounded by `ε n`, and that consecutive curves agree at
the common node. If `f t` is `K`-Lipschitz, Grönwall's inequality bounds the error of the
reconstruction on every interval by an explicitly computable quantity: the *residual budget*

`B 0 = δ ≥ ‖y a - U 0 a‖`, `B (n + 1) = gronwallBound (B n) K (ε n) (h n)`,

propagated from interval to interval. On `[t_n, t_(n+1)]` the error is at most
`gronwallBound (B n) K (ε n) (t - t_n)`, at the node `t_(n+1)` it is at most `B (n + 1)`, and on
the whole mesh it is at most `B N`. The derivatives of consecutive curves need not agree at the
nodes. The bound is an a posteriori certificate: computing the budget requires only the initial
error bound `δ`, the steps of the mesh, the residual bounds `ε n` and the Lipschitz constant `K`,
never values of the (unknown) exact solution after the initial time.

Unrolling the recursion, the budget is the propagated initial error plus the residual
contributions of the intervals, each propagated from the end of its interval to `t_N`:

`B N = exp (K (t_N - a)) δ + ∑ j < N, exp (K (t_N - t_(j+1))) gronwallBound 0 K (ε j) (h j)`,

which for `K = 0` is `δ + ∑ j < N, ε j h j`: every residual is weighted by the length of its own
interval.

## Main definitions

* `TauCeti.residualBudget δ K h ε n`: the budget `B n` above.

## Main results

* `TauCeti.residualBudget_eq_mul_exp_add_sum`, `TauCeti.residualBudget_K0`: the unrolled formula
  for the budget, and its form for `K = 0`.
* `TauCeti.residualBudget_const`: with one residual bound `τ` on every interval, the budget is
  `gronwallBound δ K τ (t_N - a)`.
* `TauCeti.meshwise_reconstruction_error_le_of_mem`, `TauCeti.meshwise_reconstruction_error_le`:
  the error bound on each interval of the mesh, for a field that is Lipschitz on time-dependent
  sets containing both curves, and for a field that is Lipschitz on the whole space.
* `TauCeti.norm_smul_eq_gronwallBound_residualBudget`: the bound is attained for the zero field
  and a linear reconstruction.
* `TauCeti.norm_sub_le_residualBudget_succ_of_mem`, `TauCeti.norm_sub_le_residualBudget_succ`:
  the nodal bound `‖y t_(n+1) - U n t_(n+1)‖ ≤ B (n + 1)`.
* `TauCeti.norm_sub_le_residualBudget_of_mem`, `TauCeti.norm_sub_le_residualBudget`: the uniform
  bound `‖y t - U n t‖ ≤ B N` on every interval of the mesh.
* `TauCeti.exists_glued_reconstruction_error_le_of_mem`,
  `TauCeti.exists_glued_reconstruction_error_le`: the curves glue to a reconstruction continuous on
  `[a, t_N]`, starting at `U 0 a`, and within `B N` of the solution there.

## References

* H. Ranocha and J. Giesselmann, *Stability of step size control based on a posteriori error
  estimates*, arXiv:2307.12677v3, 2024, Section 2: residual indicators of continuous
  reconstructions. The piecewise bound here applies Mathlib's Lipschitz trajectory estimate
  `dist_le_of_approx_trajectories_ODE_of_mem` on each interval.
-/

public section

open Finset Real
open Set (Icc Ico Ici)
open scoped NNReal

namespace TauCeti

/-- The *residual budget* of a mesh with steps `h` and residual bounds `ε`, for a field with
Lipschitz constant `K` and initial error at most `δ`: `B 0 = δ` and
`B (n + 1) = gronwallBound (B n) K (ε n) (h n)`. It bounds the error at the `n`-th node of a
reconstruction whose residual on the `j`-th interval is at most `ε j`; see
`TauCeti.norm_sub_le_residualBudget_succ`. -/
noncomputable def residualBudget (δ K : ℝ) (h ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => δ
  | n + 1 => gronwallBound (residualBudget δ K h ε n) K (ε n) (h n)

@[simp]
theorem residualBudget_zero (δ K : ℝ) (h ε : ℕ → ℝ) : residualBudget δ K h ε 0 = δ := (rfl)

@[simp]
theorem residualBudget_succ (δ K : ℝ) (h ε : ℕ → ℝ) (n : ℕ) :
    residualBudget δ K h ε (n + 1) =
      gronwallBound (residualBudget δ K h ε n) K (ε n) (h n) := (rfl)

/-- The unrolled residual budget: the initial error propagated over the whole mesh, plus the
residual contribution `gronwallBound 0 K (ε j) (h j)` of each interval propagated from its end
node `t_(j+1)` to `t_N`, over the remaining length `h (j + 1) + ⋯ + h (N - 1)`. -/
theorem residualBudget_eq_mul_exp_add_sum (δ K : ℝ) (h ε : ℕ → ℝ) (N : ℕ) :
    residualBudget δ K h ε N = δ * exp (K * ∑ i ∈ range N, h i) +
      ∑ j ∈ range N, exp (K * ∑ i ∈ Ico (j + 1) N, h i) * gronwallBound 0 K (ε j) (h j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsum : ∀ j ∈ range N, exp (K * ∑ i ∈ Ico (j + 1) (N + 1), h i) *
        gronwallBound 0 K (ε j) (h j) =
          exp (K * ∑ i ∈ Ico (j + 1) N, h i) * gronwallBound 0 K (ε j) (h j) * exp (K * h N) :=
      fun j hj ↦ by rw [sum_Ico_succ_top (mem_range.1 hj), mul_add, exp_add]; ring
    -- One step of the recursion propagates the previous budget over `h N`.
    rw [residualBudget_succ, ← zero_add (residualBudget δ K h ε N), gronwallBound_add_δ, ih]
    -- Split off the last step from the sums.
    rw [sum_range_succ, sum_range_succ _ N, sum_congr rfl hsum, ← sum_mul]
    simp only [Ico_self, sum_empty, mul_zero, exp_zero, one_mul, mul_add K, exp_add]
    ring

/-- With Lipschitz constant `0`, the residual budget is the initial error plus the residual
bounds weighted by the lengths of their intervals. -/
theorem residualBudget_K0 (δ : ℝ) (h ε : ℕ → ℝ) (N : ℕ) :
    residualBudget δ 0 h ε N = δ + ∑ j ∈ range N, ε j * h j := by
  simpa [gronwallBound_K0] using residualBudget_eq_mul_exp_add_sum δ 0 h ε N

/-- With the same residual bound `τ` on every interval, the residual budget is the Grönwall bound
over the total length of the mesh: the intervals act as one interval of length
`h 0 + ⋯ + h (N - 1)`, whatever the individual steps. -/
theorem residualBudget_const (δ K τ : ℝ) (h : ℕ → ℝ) (N : ℕ) :
    residualBudget δ K h (fun _ ↦ τ) N = gronwallBound δ K τ (∑ i ∈ range N, h i) := by
  induction N with
  | zero => simp [gronwallBound_x0]
  | succ N ih => rw [residualBudget_succ, ih, gronwallBound_gronwallBound, sum_range_succ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {y : ℝ → E} {U U' : ℕ → ℝ → E} {S : ℝ → Set E}
  {a δ : ℝ} {h ε : ℕ → ℝ} {K : ℝ≥0} {N : ℕ}

/-- **Meshwise residual certificate**, for a field that is `K`-Lipschitz on sets `S t` containing
both curves. Let `y` solve `y' = f (t, y)` (with right derivatives) on `[a, t_N]`, for the nodes
`t_n = meshNode a h n` of a mesh with nonnegative steps. On each interval `[t_n, t_(n+1)]` let
`U n` be continuous, with right derivative `U' n` and residual
`‖U' n t - f t (U n t)‖ ≤ ε n` on `[t_n, t_(n+1))`, and let consecutive curves agree at the
common node. If `‖y a - U 0 a‖ ≤ δ`, then on `[t_n, t_(n+1)]` the error is at most
`gronwallBound (B n) K (ε n) (t - t_n)`, for the residual budget `B = residualBudget δ K h ε`. -/
theorem meshwise_reconstruction_error_le_of_mem (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hUS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)), U n t ∈ S t)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤
        gronwallBound (residualBudget δ K h ε n) K (ε n) (t - meshNode a h n) := by
  -- Each interval of the mesh lies in `[a, t_N]`.
  have hIcc : ∀ n < N, Icc (meshNode a h n) (meshNode a h (n + 1)) ⊆ Icc a (meshNode a h N) :=
    fun n hn ↦ Set.Icc_subset_Icc (self_le_meshNode hh hn.le) (meshNode_le_meshNode_of_le hh hn)
  have hIco : ∀ n < N, Ico (meshNode a h n) (meshNode a h (n + 1)) ⊆ Ico a (meshNode a h N) :=
    fun n hn ↦ Set.Ico_subset_Ico (self_le_meshNode hh hn.le) (meshNode_le_meshNode_of_le hh hn)
  -- Grönwall's inequality on the `n`-th interval, from any bound on the error at its left node.
  have key : ∀ n < N, ∀ B : ℝ, ‖y (meshNode a h n) - U n (meshNode a h n)‖ ≤ B →
      ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
        ‖y t - U n t‖ ≤ gronwallBound B K (ε n) (t - meshNode a h n) := by
    intro n hn B hB t ht
    have := dist_le_of_approx_trajectories_ODE_of_mem (εf := 0) (εg := ε n) (δ := B)
      (fun t ht ↦ hf t (hIco n hn ht)) (hy.mono (hIcc n hn))
      (fun t ht ↦ hy' t (hIco n hn ht)) (fun t _ ↦ by rw [dist_self])
      (fun t ht ↦ hyS t (hIco n hn ht)) (hU n hn) (hU' n hn)
      (fun t ht ↦ by rw [dist_eq_norm]; exact hres n hn t ht) (hUS n hn)
      (by rwa [dist_eq_norm]) t ht
    rwa [dist_eq_norm, zero_add] at this
  -- By induction, the error at the left node of the `n`-th interval is at most `B n`.
  have hnode : ∀ n < N, ‖y (meshNode a h n) - U n (meshNode a h n)‖ ≤
      residualBudget δ K h ε n := by
    intro n
    induction n with
    | zero => simpa using fun _ ↦ hinit
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      have hright := key n hn' _ (ih hn') (meshNode a h (n + 1))
        ⟨(meshNode_succ a h n).symm ▸ le_add_of_nonneg_right (hh n hn'), le_rfl⟩
      rwa [meshNode_succ, add_sub_cancel_left, ← residualBudget_succ, ← meshNode_succ,
        ← hjoin n hn] at hright
  exact fun n hn ↦ key n hn _ (hnode n hn)

/-- **Meshwise residual certificate** for a field that is `K`-Lipschitz on the whole space: on
`[t_n, t_(n+1)]` the error of the reconstruction is at most
`gronwallBound (B n) K (ε n) (t - t_n)`. See `TauCeti.meshwise_reconstruction_error_le_of_mem`
for the hypotheses. -/
theorem meshwise_reconstruction_error_le (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzWith K (f t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤
        gronwallBound (residualBudget δ K h ε n) K (ε n) (t - meshNode a h n) :=
  meshwise_reconstruction_error_le_of_mem (S := fun _ ↦ Set.univ) hh
    (fun t ht ↦ (hf t ht).lipschitzOnWith) hy hy' (fun _ _ ↦ Set.mem_univ _) hU hU' hres
    (fun _ _ _ _ ↦ Set.mem_univ _) hjoin hinit

/-- **Sharpness of the meshwise certificate.** For the field `f = 0` with solution `y = 0`, the
reconstruction `U n t = (t - a) • v` has residual `‖v‖` on every interval and no initial error.
Its error `‖(t - a) • v‖` at every `t ≥ a`, in particular on every interval `[t_n, t_(n+1)]` of a
mesh with nonnegative steps, equals the bound `gronwallBound (B n) 0 ‖v‖ (t - t_n)` of
`TauCeti.meshwise_reconstruction_error_le`. -/
theorem norm_smul_eq_gronwallBound_residualBudget {n : ℕ} (v : E) {t : ℝ} (ha : a ≤ t) :
    ‖(t - a) • v‖ =
      gronwallBound (residualBudget 0 0 h (fun _ ↦ ‖v‖) n) 0 ‖v‖ (t - meshNode a h n) := by
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha), residualBudget_K0, gronwallBound_K0,
    ← mul_sum, ← meshNode_sub_self a h n]
  ring

/-- **Nodal residual certificate**, for a field that is `K`-Lipschitz on sets containing both
curves: at the end node `t_(n+1)` of the `n`-th interval the error of the reconstruction is at
most the residual budget `B (n + 1)`. See `TauCeti.meshwise_reconstruction_error_le_of_mem` for
the hypotheses. -/
theorem norm_sub_le_residualBudget_succ_of_mem (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hUS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)), U n t ∈ S t)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) {n : ℕ} (hn : n < N) :
    ‖y (meshNode a h (n + 1)) - U n (meshNode a h (n + 1))‖ ≤
      residualBudget δ K h ε (n + 1) := by
  have := meshwise_reconstruction_error_le_of_mem hh hf hy hy' hyS hU hU' hres hUS hjoin hinit n
    hn (meshNode a h (n + 1))
    ⟨(meshNode_succ a h n).symm ▸ le_add_of_nonneg_right (hh n hn), le_rfl⟩
  rwa [meshNode_succ, add_sub_cancel_left, ← residualBudget_succ, ← meshNode_succ] at this

/-- **Nodal residual certificate** for a field that is `K`-Lipschitz on the whole space: at the
end node `t_(n+1)` of the `n`-th interval the error of the reconstruction is at most the residual
budget `B (n + 1)`. See `TauCeti.meshwise_reconstruction_error_le_of_mem` for the hypotheses. -/
theorem norm_sub_le_residualBudget_succ (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzWith K (f t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) {n : ℕ} (hn : n < N) :
    ‖y (meshNode a h (n + 1)) - U n (meshNode a h (n + 1))‖ ≤
      residualBudget δ K h ε (n + 1) :=
  norm_sub_le_residualBudget_succ_of_mem (S := fun _ ↦ Set.univ) hh
    (fun t ht ↦ (hf t ht).lipschitzOnWith) hy hy' (fun _ _ ↦ Set.mem_univ _) hU hU' hres
    (fun _ _ _ _ ↦ Set.mem_univ _) hjoin hinit hn

/-- **Uniform residual certificate**, for a field that is `K`-Lipschitz on sets containing both
curves: on every interval of the mesh the error of the reconstruction is at most the final
residual budget `B N`. See `TauCeti.meshwise_reconstruction_error_le_of_mem` for the
hypotheses. -/
theorem norm_sub_le_residualBudget_of_mem (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hUS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)), U n t ∈ S t)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤ residualBudget δ K h ε N := by
  have hmesh := meshwise_reconstruction_error_le_of_mem hh hf hy hy' hyS hU hU' hres hUS hjoin
    hinit
  -- The budget bounds a norm at each left node, so it is nonnegative there, and an interval of
  -- positive length has a nonnegative residual bound.
  have hB : ∀ k < N, 0 ≤ residualBudget δ K h ε k := fun k hk ↦ by
    have := hmesh k hk (meshNode a h k)
      ⟨le_rfl, (meshNode_succ a h k).symm ▸ le_add_of_nonneg_right (hh k hk)⟩
    rw [sub_self, gronwallBound_x0] at this
    exact (norm_nonneg _).trans this
  have hε : ∀ k < N, 0 < h k → 0 ≤ ε k := fun k hk hk' ↦
    (norm_nonneg _).trans <| hres k hk (meshNode a h k)
      ⟨le_rfl, (meshNode_succ a h k).symm ▸ lt_add_of_pos_right _ hk'⟩
  -- Hence on the `k`-th interval the Grönwall bound increases from `B k` to `B (k + 1)`.
  have hgron : ∀ k < N, ∀ x ∈ Icc 0 (h k),
      gronwallBound (residualBudget δ K h ε k) K (ε k) x ≤ residualBudget δ K h ε (k + 1) := by
    intro k hk x hx
    rw [residualBudget_succ]
    rcases (hh k hk).eq_or_lt with hk' | hk'
    · rw [← hk', le_antisymm (hk' ▸ hx.2) hx.1]
    · exact gronwallBound_mono (hB k hk) (hε k hk hk') K.coe_nonneg hx.2
  -- The budget does not decrease along the mesh.
  have hmono : MonotoneOn (residualBudget δ K h ε) (Set.Iic N) :=
    monotoneOn_of_le_add_one Set.ordConnected_Iic fun m _ _ hm ↦ by
      have hm : m < N := Set.mem_Iic.1 hm
      simpa only [gronwallBound_x0] using hgron m hm 0 ⟨le_rfl, hh m hm⟩
  intro n hn t ht
  refine (hmesh n hn t ht).trans <| (hgron n hn _ ⟨sub_nonneg.2 ht.1, ?_⟩).trans <|
    hmono (Set.mem_Iic.2 hn) (Set.mem_Iic.2 le_rfl) hn
  rw [sub_le_iff_le_add', ← meshNode_succ]
  exact ht.2

/-- **Uniform residual certificate** for a field that is `K`-Lipschitz on the whole space: on
every interval of the mesh the error of the reconstruction is at most the final residual budget
`B N`. See `TauCeti.meshwise_reconstruction_error_le_of_mem` for the hypotheses. -/
theorem norm_sub_le_residualBudget (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzWith K (f t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤ residualBudget δ K h ε N :=
  norm_sub_le_residualBudget_of_mem (S := fun _ ↦ Set.univ) hh
    (fun t ht ↦ (hf t ht).lipschitzOnWith) hy hy' (fun _ _ ↦ Set.mem_univ _) hU hU' hres
    (fun _ _ _ _ ↦ Set.mem_univ _) hjoin hinit

/-- **Glued residual certificate**, for a field that is `K`-Lipschitz on sets containing both
curves: the curves `U n` glue to a reconstruction `V` that is continuous on `[a, t_N]`, starts at
`V a = U 0 a` (also when `N = 0`), is equal to `U n` on the `n`-th interval, and is within the
final residual budget `B N` of the solution on the whole of `[a, t_N]`. See
`TauCeti.meshwise_reconstruction_error_le_of_mem` for the hypotheses. -/
theorem exists_glued_reconstruction_error_le_of_mem (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hUS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)), U n t ∈ S t)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∃ V : ℝ → E, ContinuousOn V (Icc a (meshNode a h N)) ∧ V a = U 0 a ∧
      (∀ n < N, Set.EqOn V (U n) (Icc (meshNode a h n) (meshNode a h (n + 1)))) ∧
      ∀ t ∈ Icc a (meshNode a h N), ‖y t - V t‖ ≤ residualBudget δ K h ε N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · -- Without intervals, `[a, t_0]` is the initial time alone.
    refine ⟨U 0, ?_, rfl, fun _ hn ↦ absurd hn (Nat.not_lt_zero _), fun t ht ↦ ?_⟩
    · simp
    · rw [meshNode_zero, Set.Icc_self, Set.mem_singleton_iff] at ht
      simpa [ht] using hinit
  obtain ⟨V, hV, hVU⟩ := exists_continuousOn_eqOn_meshNode hh hU hjoin
  refine ⟨V, hV, hVU 0 hN ⟨(meshNode_zero a h).le, ?_⟩, hVU, fun t ht ↦ ?_⟩
  · simpa using hh 0 hN
  obtain ⟨n, hn, htn⟩ := exists_mem_Icc_meshNode hN ht
  rw [hVU n hn htn]
  exact norm_sub_le_residualBudget_of_mem hh hf hy hy' hyS hU hU' hres hUS hjoin hinit n hn t htn

/-- **Glued residual certificate** for a field that is `K`-Lipschitz on the whole space: the
curves `U n` glue to a reconstruction `V` that is continuous on `[a, t_N]`, starts at
`V a = U 0 a`, is equal to `U n` on the `n`-th interval, and is within the final residual budget
`B N` of the solution on the whole of `[a, t_N]`. See
`TauCeti.meshwise_reconstruction_error_le_of_mem` for the hypotheses. -/
theorem exists_glued_reconstruction_error_le (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzWith K (f t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ ε n)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∃ V : ℝ → E, ContinuousOn V (Icc a (meshNode a h N)) ∧ V a = U 0 a ∧
      (∀ n < N, Set.EqOn V (U n) (Icc (meshNode a h n) (meshNode a h (n + 1)))) ∧
      ∀ t ∈ Icc a (meshNode a h N), ‖y t - V t‖ ≤ residualBudget δ K h ε N :=
  exists_glued_reconstruction_error_le_of_mem (S := fun _ ↦ Set.univ) hh
    (fun t ht ↦ (hf t ht).lipschitzOnWith) hy hy' (fun _ _ ↦ Set.mem_univ _) hU hU' hres
    (fun _ _ _ _ ↦ Set.mem_univ _) hjoin hinit

end TauCeti
