/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.OneStep.Stability
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.UniformTime

/-!
# Euler polygons in a Lipschitz rectangle

The Euler polygon of a field `f : ℝ → E → E` on a mesh with nodes `t_k` and steps `h k`, started
at `y₀`, is the piecewise linear curve through the explicit Euler values
`Y (k + 1) = Y k + h k • f (t_k) (Y k)`: on `[t_k, t_(k+1)]` it is
`Y k + (t - t_k) • f (t_k) (Y k)`.
It is written as `y₀ + ∑ k < N, min (max (t - t_k) 0) (h k) • f (t_k) (Y k)`, which also defines
it outside the mesh.

On the rectangle `D = [t₀, t₀ + a] × closedBall y₀ b`, if `‖f‖ ≤ A` on `D` with `0 ≤ A` and
`A a ≤ b`, the Euler values and the polygon never leave the ball, and the polygon moves at speed
at most `A`. If `f` is moreover continuous in time and `L`-Lipschitz in the state on `D`, then on
a complete space the Euler polygons converge uniformly, as the largest step tends to `0`, to a
solution of `y' = f (t, y)` with graph in `D`. The proof does not use uniform continuity of `f` on
`D`, so it needs no finite dimension: the solution comes from Picard–Lindelöf, the time variation of
`s ↦ f (s, y s)` bounds the local defects of `y`, and the discrete stability of one-step methods,
in the form that only compares the two sequences, bounds the error at the nodes.

## Main results

* `TauCeti.eulerPolygon`: the Euler polygon.
* `TauCeti.eulerPolygon_meshNode`: at the nodes the polygon takes the explicit Euler values.
* `TauCeti.norm_eulerPolygon_sub_le`: the polygon moves at speed at most a bound for the slopes.
* `TauCeti.eulerPolygon_mem_closedBall`: the Euler values and polygons stay in the rectangle.
* `TauCeti.norm_eulerPolygon_sub_le_of_isIntegralCurveOn`: an explicit bound for the distance
  between an Euler polygon and a solution, in terms of the largest step and a modulus of
  continuity of `s ↦ f (s, y s)`.
* `TauCeti.exists_eulerPolygon_uniform_limit`: uniform convergence of Euler polygons to a solution.

## References

* E. Hairer, S. P. Nørsett, G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Section I.7: (7.3a), Lemma 7.1 and Theorem 7.3.
-/

@[expose] public section

open Finset Metric
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Mesh lemmas -/

/-- The value of the numerical solution of a one-step method as the initial value plus the sum
of the increments. -/
theorem oneStepSeq_eq_add_sum (Φ : ℝ → E → ℝ → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    oneStepSeq Φ t₀ h y₀ n =
      y₀ + ∑ k ∈ range n, h k • Φ (meshNode t₀ h k) (oneStepSeq Φ t₀ h y₀ k) (h k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [oneStepSeq_succ, sum_range_succ, ← add_assoc, ← ih]

/-- For a nonnegative step, the length of the part of `[t_k, t_(k+1)]` to the left of `t` is
`min t t_(k+1) - min t t_k`. -/
theorem min_max_sub_meshNode_eq {t₀ t : ℝ} {h : ℕ → ℝ} {k : ℕ} (hk : 0 ≤ h k) :
    min (max (t - meshNode t₀ h k) 0) (h k) =
      min t (meshNode t₀ h (k + 1)) - min t (meshNode t₀ h k) := by
  rw [meshNode_succ]
  rcases le_total t (meshNode t₀ h k) with ht | ht
  · rw [max_eq_right (by linarith), min_eq_left hk, min_eq_left ht, min_eq_left (by linarith),
      sub_self]
  rcases le_total t (meshNode t₀ h k + h k) with ht' | ht'
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left ht', min_eq_right ht]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right ht', min_eq_right ht]
    ring

/-- If the steps are bounded by `δ ≥ 0`, every time `t ∈ [t₀, t_N]` lies at most `δ` to the right
of some node `t_n` with `n ≤ N`. -/
theorem exists_meshNode_le_sub_le {t₀ δ t : ℝ} {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, h k ≤ δ)
    (hδ : 0 ≤ δ) (ht : t ∈ Set.Icc t₀ (meshNode t₀ h N)) :
    ∃ n ≤ N, meshNode t₀ h n ≤ t ∧ t - meshNode t₀ h n ≤ δ := by
  -- The last node at most `t`.
  set n := Nat.findGreatest (fun n : ℕ ↦ meshNode t₀ h n ≤ t) N
  have hn : meshNode t₀ h n ≤ t := Nat.findGreatest_spec (P := fun n : ℕ ↦ meshNode t₀ h n ≤ t)
    (Nat.zero_le N) (by simpa using ht.1)
  have hnle : n ≤ N := Nat.findGreatest_le N
  refine ⟨n, hnle, hn, ?_⟩
  rcases hnle.lt_or_eq with hnN | hnN
  · have hlt := Nat.findGreatest_is_greatest (P := fun n : ℕ ↦ meshNode t₀ h n ≤ t)
      n.lt_succ_self hnN
    rw [not_le, meshNode_succ] at hlt
    linarith [hh n hnN]
  · have : meshNode t₀ h n = t := le_antisymm hn (hnN ▸ ht.2)
    linarith

/-! ### The Euler polygon -/

/-- The Euler polygon of `f` on the mesh with first node `t₀`, steps `h` and `N` steps, started at
`y₀`: on `[t_k, t_(k+1)]` it is `Y k + (t - t_k) • f (t_k) (Y k)`, where `Y` are the explicit Euler
values. Before `t₀` it is `y₀` and after `t_N` it is `Y N`, for nonnegative steps. -/
def eulerPolygon (f : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (N : ℕ) (t : ℝ) : E :=
  y₀ + ∑ k ∈ range N, min (max (t - meshNode t₀ h k) 0) (h k) •
    f (meshNode t₀ h k) (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ k)

theorem eulerPolygon_def (f : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (N : ℕ) (t : ℝ) :
    eulerPolygon f t₀ h y₀ N t = y₀ + ∑ k ∈ range N, min (max (t - meshNode t₀ h k) 0) (h k) •
      f (meshNode t₀ h k) (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ k) :=
  rfl

@[simp]
theorem eulerPolygon_zero (f : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (t : ℝ) :
    eulerPolygon f t₀ h y₀ 0 t = y₀ := by
  simp [eulerPolygon_def]

/-- On a mesh with nonnegative steps, the Euler polygon takes the explicit Euler value `Y n` at
the node `t_n`, for `n ≤ N`. -/
theorem eulerPolygon_meshNode {f : ℝ → E → E} {t₀ : ℝ} {h : ℕ → ℝ} {y₀ : E} {N n : ℕ}
    (hh : ∀ k < N, 0 ≤ h k) (hn : n ≤ N) :
    eulerPolygon f t₀ h y₀ N (meshNode t₀ h n) = oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n := by
  have hmono := monotoneOn_meshNode (t₀ := t₀) hh
  -- The steps after `t_n` are not taken.
  have hzero : ∑ k ∈ Ico n N, min (max (meshNode t₀ h n - meshNode t₀ h k) 0) (h k) •
      f (meshNode t₀ h k) (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ k) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hnk, hkN⟩ := mem_Ico.1 hk
    rw [min_max_sub_meshNode_eq (hh k hkN),
      min_eq_left (hmono (Set.mem_Iic.2 hn) (Set.mem_Iic.2 hkN) (hnk.trans k.le_succ)),
      min_eq_left (hmono (Set.mem_Iic.2 hn) (Set.mem_Iic.2 hkN.le) hnk), sub_self, zero_smul]
  rw [eulerPolygon_def, oneStepSeq_eq_add_sum, ← sum_range_add_sum_Ico _ hn, hzero, add_zero]
  -- The steps before `t_n` are taken in full.
  refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
  have hk := mem_range.1 hk
  rw [min_max_sub_meshNode_eq (hh k (hk.trans_le hn)),
    min_eq_right (hmono (Set.mem_Iic.2 (hk.trans_le hn)) (Set.mem_Iic.2 hn) hk),
    min_eq_right (hmono (Set.mem_Iic.2 (hk.le.trans hn)) (Set.mem_Iic.2 hn) hk.le),
    meshNode_succ, add_sub_cancel_left]

/-- **The Euler polygon moves at speed at most `A`.** On a mesh with nonnegative steps, if the
slopes satisfy `‖f (t_k) (Y k)‖ ≤ A` for `k < N`, then for `t₀ ≤ s ≤ t`,
`‖y_h(t) - y_h(s)‖ ≤ A (min t t_N - min s t_N)`. -/
theorem norm_eulerPolygon_sub_le {f : ℝ → E → E} {t₀ A s t : ℝ} {h : ℕ → ℝ} {y₀ : E} {N : ℕ}
    (hh : ∀ k < N, 0 ≤ h k)
    (hf : ∀ k < N, ‖f (meshNode t₀ h k) (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ k)‖ ≤ A)
    (hs : t₀ ≤ s) (hst : s ≤ t) :
    ‖eulerPolygon f t₀ h y₀ N t - eulerPolygon f t₀ h y₀ N s‖ ≤
      A * (min t (meshNode t₀ h N) - min s (meshNode t₀ h N)) := by
  have hmono := monotoneOn_meshNode (t₀ := t₀) hh
  -- The increment of the coefficient of the `k`-th slope, which is nonnegative.
  set c : ℕ → ℝ := fun k ↦ (min t (meshNode t₀ h (k + 1)) - min t (meshNode t₀ h k)) -
    (min s (meshNode t₀ h (k + 1)) - min s (meshNode t₀ h k))
  have hc : ∀ k < N, 0 ≤ c k := fun k hk ↦ by
    have := hmono (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hk) k.le_succ
    simp only [c, min_def]
    split_ifs <;> linarith
  have hsum : ∑ k ∈ range N, c k = min t (meshNode t₀ h N) - min s (meshNode t₀ h N) := by
    simp only [c, sum_sub_distrib, sum_range_sub (fun k ↦ min t (meshNode t₀ h k)),
      sum_range_sub (fun k ↦ min s (meshNode t₀ h k)), meshNode_zero, min_eq_right hs,
      min_eq_right (hs.trans hst)]
    ring
  have heq : eulerPolygon f t₀ h y₀ N t - eulerPolygon f t₀ h y₀ N s = ∑ k ∈ range N,
      c k • f (meshNode t₀ h k) (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ k) := by
    rw [eulerPolygon_def, eulerPolygon_def, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← sub_smul, min_max_sub_meshNode_eq (hh k (mem_range.1 hk)),
      min_max_sub_meshNode_eq (hh k (mem_range.1 hk))]
  rw [heq, ← hsum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hc k (mem_range.1 hk))]
  exact (mul_le_mul_of_nonneg_left (hf k (mem_range.1 hk)) (hc k (mem_range.1 hk))).trans_eq
    (mul_comm _ _)

/-- **Euler polygons stay in the rectangle.** Let `0 ≤ A`, `A a ≤ b` and `‖f t u‖ ≤ A` on
`[t₀, t₀ + a] × closedBall y₀ b`. On a mesh with nonnegative steps and `t_N ≤ t₀ + a`, the explicit
Euler values `Y n` with `n ≤ N` lie in `closedBall y₀ b`, and the Euler polygon satisfies
`‖y_h(t) - y₀‖ ≤ A (t - t₀)` for `t ∈ [t₀, t_N]`. No continuity of `f` is needed. -/
theorem eulerPolygon_mem_closedBall {f : ℝ → E → E} {t₀ a b A : ℝ} {y₀ : E} (hA : 0 ≤ A)
    (hAa : A * a ≤ b)
    (hbd : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ u ∈ closedBall y₀ b, ‖f t u‖ ≤ A)
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k) (hN : meshNode t₀ h N ≤ t₀ + a) :
    (∀ n ≤ N, oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n ∈ closedBall y₀ b) ∧
      ∀ t ∈ Set.Icc t₀ (meshNode t₀ h N), ‖eulerPolygon f t₀ h y₀ N t - y₀‖ ≤ A * (t - t₀) := by
  have hnode : ∀ n ≤ N, meshNode t₀ h n ∈ Set.Icc t₀ (t₀ + a) := fun n hn ↦
    ⟨self_le_meshNode hh hn,
      (monotoneOn_meshNode hh (Set.mem_Iic.2 hn) (Set.mem_Iic.2 le_rfl) hn).trans hN⟩
  have hAb : ∀ n ≤ N, A * (meshNode t₀ h n - t₀) ≤ b := fun n hn ↦
    (mul_le_mul_of_nonneg_left (by linarith [(hnode n hn).2]) hA).trans hAa
  -- The Euler values move at speed at most `A`, so they stay in the ball.
  have hY : ∀ n ≤ N,
      ‖oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n - y₀‖ ≤ A * (meshNode t₀ h n - t₀) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hnN : n < N := hn
      have hmem := mem_closedBall_iff_norm.2 ((ih hnN.le).trans (hAb n hnN.le))
      have hstep := norm_add_le (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n - y₀)
        (h n • f (meshNode t₀ h n) (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n))
      rw [norm_smul, Real.norm_of_nonneg (hh n hnN), sub_add_eq_add_sub] at hstep
      rw [oneStepSeq_succ, meshNode_succ]
      nlinarith [hbd _ (hnode n hnN.le) _ hmem, ih hnN.le, hh n hnN]
  have hYb : ∀ n ≤ N, oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n ∈ closedBall y₀ b := fun n hn ↦
    mem_closedBall_iff_norm.2 ((hY n hn).trans (hAb n hn))
  refine ⟨hYb, fun t ht ↦ ?_⟩
  have := norm_eulerPolygon_sub_le (N := N) (y₀ := y₀) hh
    (fun k hk ↦ hbd _ (hnode k hk.le) _ (hYb k hk.le)) le_rfl ht.1
  have h0 := eulerPolygon_meshNode (f := f) (t₀ := t₀) (y₀ := y₀) hh (Nat.zero_le N)
  rw [meshNode_zero, oneStepSeq_zero] at h0
  rwa [h0, min_eq_left ht.2, min_eq_left (self_le_meshNode hh le_rfl)] at this

/-! ### Convergence -/

/-- **The defect of a solution under the explicit Euler step.** Let `y` be a solution of
`y' = f (t, y)` on `[a, b]`, and let `a ≤ t`, `0 ≤ s` and `t + s ≤ b`. If `f (r, y r)` stays within
`η` of `f (t, y t)` for `r ∈ [t, t + s]`, the defect of `y` under the explicit Euler step from `t`
with step `s` is at most `s η`. -/
theorem norm_oneStepDefect_le_of_isIntegralCurveOn {f : ℝ → E → E} {y : ℝ → E} {a b t s η : ℝ}
    (hy : IsIntegralCurveOn y f (Set.Icc a b)) (ht : a ≤ t) (hs : 0 ≤ s) (hts : t + s ≤ b)
    (hη : ∀ r ∈ Set.Icc t (t + s), ‖f r (y r) - f t (y t)‖ ≤ η) :
    ‖oneStepDefect (fun r u _ ↦ f r u) y t s‖ ≤ s * η := by
  have hsub : Set.Icc t (t + s) ⊆ Set.Icc a b := Set.Icc_subset_Icc ht hts
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le' (f := y)
    (fun r hr ↦ (hy r (hsub hr)).mono hsub) hη (convex_Icc t (t + s))
    (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  rw [oneStepDefect_def]
  rwa [add_sub_cancel_left, Real.norm_of_nonneg hs, mul_comm] at this

/-- **The error of the Euler values at the nodes.** In the setting of
`TauCeti.eulerPolygon_mem_closedBall`, let `f t` be `L`-Lipschitz on `closedBall y₀ b` for
`t ∈ [t₀, t₀ + a]`, and let `y` be a solution on `[t₀, t₀ + a]` with `y t₀ = y₀` and values in the
ball, such that `f (s, y s)` and `f (s', y s')` are within `η` whenever `|s - s'| ≤ δ`. On a mesh
with steps in `[0, δ]` and `t_N ≤ t₀ + a`, the explicit Euler values satisfy
`‖y (t_n) - Y n‖ ≤ gronwallBound 0 L η (t_n - t₀)` for `n ≤ N`. -/
theorem norm_sub_oneStepSeq_le_of_isIntegralCurveOn {f : ℝ → E → E} {y : ℝ → E}
    {t₀ a b A δ η : ℝ} {L : ℝ≥0} {y₀ : E} (hAa : A * a ≤ b)
    (hbd : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ u ∈ closedBall y₀ b, ‖f t u‖ ≤ A)
    (hL : ∀ t ∈ Set.Icc t₀ (t₀ + a), LipschitzOnWith L (f t) (closedBall y₀ b))
    (hy₀ : y t₀ = y₀) (hy : IsIntegralCurveOn y f (Set.Icc t₀ (t₀ + a)))
    (hyb : ∀ t ∈ Set.Icc t₀ (t₀ + a), y t ∈ closedBall y₀ b)
    (hω : ∀ s ∈ Set.Icc t₀ (t₀ + a), ∀ s' ∈ Set.Icc t₀ (t₀ + a), dist s s' ≤ δ →
      dist (f s (y s)) (f s' (y s')) ≤ η)
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ δ) (hN : meshNode t₀ h N ≤ t₀ + a)
    {n : ℕ} (hn : n ≤ N) :
    ‖y (meshNode t₀ h n) - oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n‖ ≤
      gronwallBound 0 L η (meshNode t₀ h n - t₀) := by
  have hh' : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  have hnode : ∀ k ≤ N, meshNode t₀ h k ∈ Set.Icc t₀ (t₀ + a) := fun k hk ↦
    ⟨self_le_meshNode hh' hk,
      (monotoneOn_meshNode hh' (Set.mem_Iic.2 hk) (Set.mem_Iic.2 le_rfl) hk).trans hN⟩
  -- The bound `A` is nonnegative, since the ball contains `y t₀ = y₀`.
  have hA : 0 ≤ A := (norm_nonneg _).trans
    (hbd _ (hnode 0 (Nat.zero_le N)) y₀ (by simpa [hy₀] using hyb _ (hnode 0 (Nat.zero_le N))))
  have hYb := (eulerPolygon_mem_closedBall hA hAa hbd hh' hN).1
  have hdef : ∀ k < N, ‖y (meshNode t₀ h (k + 1)) - y (meshNode t₀ h k) -
      h k • f (meshNode t₀ h k) (y (meshNode t₀ h k))‖ ≤ h k * η := by
    intro k hk
    rw [meshNode_succ, ← oneStepDefect_def (fun r u _ ↦ f r u)]
    refine norm_oneStepDefect_le_of_isIntegralCurveOn hy (hnode k hk.le).1 (hh' k hk)
      (meshNode_succ t₀ h k ▸ (hnode (k + 1) hk).2) fun r hr ↦ ?_
    have hr' : r ∈ Set.Icc t₀ (t₀ + a) := Set.Icc_subset_Icc (hnode k hk.le).1
      (meshNode_succ t₀ h k ▸ (hnode (k + 1) hk).2) hr
    rw [← dist_eq_norm]
    refine hω r hr' _ (hnode k hk.le) ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2, (hh k hk).2]
  have := norm_sub_le_gronwallBound_of_oneStep_of_norm_sub_le (Φ := fun r u _ ↦ f r u)
    (z := fun k ↦ y (meshNode t₀ h k)) (ρ := fun _ ↦ 0) hh'
    (fun k hk ↦ (hL _ (hnode k hk.le)).norm_sub_le (hyb _ (hnode k hk.le)) (hYb k hk.le))
    hdef (fun k _ ↦ by simp) hn
  simpa [hy₀] using this

/-- **Distance between an Euler polygon and a solution.** In the setting of
`TauCeti.norm_sub_oneStepSeq_le_of_isIntegralCurveOn`, with `0 ≤ δ`, the Euler polygon satisfies
`‖y_h(t) - y t‖ ≤ 2 A δ + gronwallBound 0 L η a` for every `t ∈ [t₀, t_N]`. -/
theorem norm_eulerPolygon_sub_le_of_isIntegralCurveOn {f : ℝ → E → E} {y : ℝ → E}
    {t₀ a b A δ η : ℝ} {L : ℝ≥0} {y₀ : E} (hAa : A * a ≤ b)
    (hbd : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ u ∈ closedBall y₀ b, ‖f t u‖ ≤ A)
    (hL : ∀ t ∈ Set.Icc t₀ (t₀ + a), LipschitzOnWith L (f t) (closedBall y₀ b))
    (hy₀ : y t₀ = y₀) (hy : IsIntegralCurveOn y f (Set.Icc t₀ (t₀ + a)))
    (hyb : ∀ t ∈ Set.Icc t₀ (t₀ + a), y t ∈ closedBall y₀ b)
    (hω : ∀ s ∈ Set.Icc t₀ (t₀ + a), ∀ s' ∈ Set.Icc t₀ (t₀ + a), dist s s' ≤ δ →
      dist (f s (y s)) (f s' (y s')) ≤ η)
    (hδ : 0 ≤ δ) {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ δ)
    (hN : meshNode t₀ h N ≤ t₀ + a) {t : ℝ} (ht : t ∈ Set.Icc t₀ (meshNode t₀ h N)) :
    ‖eulerPolygon f t₀ h y₀ N t - y t‖ ≤ 2 * A * δ + gronwallBound 0 L η a := by
  have hh' : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  have hnode : ∀ k ≤ N, meshNode t₀ h k ∈ Set.Icc t₀ (t₀ + a) := fun k hk ↦
    ⟨self_le_meshNode hh' hk,
      (monotoneOn_meshNode hh' (Set.mem_Iic.2 hk) (Set.mem_Iic.2 le_rfl) hk).trans hN⟩
  have ht' : t ∈ Set.Icc t₀ (t₀ + a) := ⟨ht.1, ht.2.trans hN⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans
    (hbd _ (hnode 0 (Nat.zero_le N)) y₀ (by simpa [hy₀] using hyb _ (hnode 0 (Nat.zero_le N))))
  have hη : 0 ≤ η := dist_nonneg.trans (hω _ ht' _ ht' (by simpa using hδ))
  have hYb := (eulerPolygon_mem_closedBall hA hAa hbd hh' hN).1
  obtain ⟨n, hn, htn, htnδ⟩ := exists_meshNode_le_sub_le (fun k hk ↦ (hh k hk).2) hδ ht
  -- From `t_n` to `t` the polygon moves by at most `A δ`.
  have hpoly := norm_eulerPolygon_sub_le hh' (fun k hk ↦ hbd _ (hnode k hk.le) _ (hYb k hk.le))
    (hnode n hn).1 htn
  rw [eulerPolygon_meshNode hh' hn, min_eq_left ht.2,
    min_eq_left (monotoneOn_meshNode hh' (Set.mem_Iic.2 hn) (Set.mem_Iic.2 le_rfl) hn)] at hpoly
  -- From `t_n` to `t` the solution moves by at most `A δ`.
  have hsub : Set.Icc (meshNode t₀ h n) t ⊆ Set.Icc t₀ (t₀ + a) :=
    Set.Icc_subset_Icc (hnode n hn).1 ht'.2
  have hsol := (convex_Icc (meshNode t₀ h n) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hy r (hsub hr)).mono hsub) (fun r hr ↦ hbd r (hsub hr) _ (hyb r (hsub hr)))
    (Set.left_mem_Icc.2 htn) (Set.right_mem_Icc.2 htn)
  rw [Real.norm_of_nonneg (sub_nonneg.2 htn)] at hsol
  -- At the node the error is at most the Grönwall bound.
  have hna : meshNode t₀ h n - t₀ ≤ a := by linarith [(hnode n hn).2]
  have herr := (norm_sub_oneStepSeq_le_of_isIntegralCurveOn hAa hbd hL hy₀ hy hyb hω hh hN
    hn).trans (gronwallBound_mono le_rfl hη L.coe_nonneg hna)
  have hAδ : A * (t - meshNode t₀ h n) ≤ A * δ := mul_le_mul_of_nonneg_left htnδ hA
  calc ‖eulerPolygon f t₀ h y₀ N t - y t‖ = ‖eulerPolygon f t₀ h y₀ N t -
        oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n + (oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ n -
        y (meshNode t₀ h n)) + (y (meshNode t₀ h n) - y t)‖ := by congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ ≤ 2 * A * δ + gronwallBound 0 L η a := by
      rw [norm_sub_rev (oneStepSeq _ _ _ _ _), norm_sub_rev (y _) (y t)]
      linarith

/-- **Uniform convergence of Euler polygons.** Let `E` be complete, `0 ≤ A`, `A a ≤ b`, and on
`D = [t₀, t₀ + a] × closedBall y₀ b` let `f` be continuous in time, bounded by `A` and
`L`-Lipschitz in the state. Then there is a solution `y` of `y' = f (t, y)` on `[t₀, t₀ + a]` with
`y t₀ = y₀` and graph in `D`, and for every `ε > 0` there is `δ > 0` such that every Euler polygon
on a mesh of `[t₀, t₀ + a]` with steps in `[0, δ]` is uniformly within `ε` of `y`. -/
theorem exists_eulerPolygon_uniform_limit [CompleteSpace E] {f : ℝ → E → E} {t₀ a b A : ℝ}
    {L : ℝ≥0} {y₀ : E} (hA : 0 ≤ A) (hAa : A * a ≤ b)
    (hf : ∀ u ∈ closedBall y₀ b, ContinuousOn (f · u) (Set.Icc t₀ (t₀ + a)))
    (hbd : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ u ∈ closedBall y₀ b, ‖f t u‖ ≤ A)
    (hL : ∀ t ∈ Set.Icc t₀ (t₀ + a), LipschitzOnWith L (f t) (closedBall y₀ b)) :
    ∃ y : ℝ → E, y t₀ = y₀ ∧ (∀ t ∈ Set.Icc t₀ (t₀ + a), y t ∈ closedBall y₀ b) ∧
      IsIntegralCurveOn y f (Set.Icc t₀ (t₀ + a)) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (h : ℕ → ℝ) (N : ℕ), (∀ k < N, 0 ≤ h k ∧ h k ≤ δ) →
        meshNode t₀ h N = t₀ + a →
        ∀ t ∈ Set.Icc t₀ (t₀ + a), ‖eulerPolygon f t₀ h y₀ N t - y t‖ ≤ ε := by
  rcases lt_or_ge a 0 with ha | ha
  · -- For `a < 0` the time interval is empty.
    have hI : ∀ t, t ∉ Set.Icc t₀ (t₀ + a) := fun t ht ↦ by linarith [ht.1, ht.2]
    exact ⟨fun _ ↦ y₀, rfl, fun t ht ↦ (hI t ht).elim, fun t ht ↦ (hI t ht).elim,
      fun _ _ ↦ ⟨1, one_pos, fun _ _ _ _ t ht ↦ (hI t ht).elim⟩⟩
  have hb : 0 ≤ b := (mul_nonneg hA ha).trans hAa
  have hPL : IsPicardLindelof f (tmin := t₀) (tmax := t₀ + a)
      ⟨t₀, Set.left_mem_Icc.2 (by linarith)⟩ y₀ ⟨b, hb⟩ 0 ⟨A, hA⟩ L :=
    { lipschitzOnWith := hL
      continuousOn := hf
      norm_le := hbd
      mul_max_le := by
        simp only [NNReal.coe_zero, sub_zero, add_sub_cancel_left, sub_self,
          max_eq_left ha]
        exact hAa }
  obtain ⟨y, hy₀, hy⟩ :=
    hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem (x := y₀) (by simp)
  refine ⟨y, hy₀, fun t ht ↦ (hy t ht).2, fun t ht ↦ (hy t ht).1, fun ε hε ↦ ?_⟩
  -- `s ↦ f (s, y s)` is uniformly continuous on `[t₀, t₀ + a]`.
  have hg : ContinuousOn (fun s ↦ f s (y s)) (Set.Icc t₀ (t₀ + a)) :=
    hPL.continuousOn_uncurry.comp (continuousOn_id.prodMk fun s hs ↦
      (hy s hs).1.continuousWithinAt) fun s hs ↦ ⟨hs, (hy s hs).2⟩
  -- Choose the modulus `η > 0` so small that `gronwallBound 0 L η a ≤ ε / 2`.
  have hbound := (gronwallBound_continuous_ε 0 L a).tendsto 0
  rw [gronwallBound_ε0_δ0] at hbound
  obtain ⟨η, hηε, hη⟩ := ((hbound.eventually (Iic_mem_nhds (half_pos hε))).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨δ, hδ, hδη⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  refine ⟨min δ (ε / (4 * (A + 1))), by positivity, fun h N hh hN t ht ↦ ?_⟩
  have := norm_eulerPolygon_sub_le_of_isIntegralCurveOn hAa hbd hL hy₀
    (fun t ht ↦ (hy t ht).1) (fun t ht ↦ (hy t ht).2)
    (fun s hs s' hs' hss' ↦ hδη s hs s' hs' (hss'.trans (min_le_left _ _))) (by positivity) hh
    hN.le (hN ▸ ht)
  have hAδ : 2 * A * min δ (ε / (4 * (A + 1))) ≤ ε / 2 := by
    calc 2 * A * min δ (ε / (4 * (A + 1))) ≤ 2 * A * (ε / (4 * (A + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
  exact this.trans (by linarith [Set.mem_Iic.1 hηε])

end TauCeti
