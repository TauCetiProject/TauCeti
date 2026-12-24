/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.Optimization.Online.Regret
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Reddi–Kale–Kumar counterexample to the convergence of Adam

Reddi, Kale and Kumar exhibit linear online losses on `[-1, 1]` on which Adam, with the
exponential moving average of squared gradients, keeps returning to the worst point. Fix
`C ≥ 2`. The loss at round `t ≥ 1` is `f_t x = C * x` when `t % 3 = 1` and `f_t x = -x`
otherwise (`TauCeti.OnlineConvexOptimization.reddiLoss`), with derivative
`TauCeti.OnlineConvexOptimization.reddiGrad C t`. Over every block of three rounds the
losses add up to `(C - 2) * x`, so the best fixed point in `[-1, 1]` is `-1`.

Consider projected Adam with `β₁ = 0`, no bias correction and no `ε`, with step size `α / √t`
and second-moment decay rate `β₂ = 1 / (1 + C ^ 2)`: from `x 1 = 1` and `v 0 = 0`,

* `v t = β₂ * v (t - 1) + (1 - β₂) * g_t ^ 2`, with `g_t = reddiGrad C t`, and
* `x (t + 1) = max (-1) (min 1 (x t - α / √t * g_t / √(v t)))`.

For `0 ≤ α < √(1 - β₂)` the large gradient `C` of the first round of each block is damped by
the large second moment it creates, while the two small gradients `-1` that follow move the
iterate back up by at least as much. So `x (3 * s + 1) = 1` for every `s`, and the regret
against `-1` grows linearly: Adam does not converge to the optimum.

## Main definitions

* `TauCeti.OnlineConvexOptimization.reddiLoss C t`: the loss of round `t`.
* `TauCeti.OnlineConvexOptimization.reddiGrad C t`: its derivative.

## Main results

* `TauCeti.OnlineConvexOptimization.sum_range_reddiLoss`: the losses of the first `3 * n`
  rounds add up to `n * (C - 2) * y` at every point `y`.
* `TauCeti.OnlineConvexOptimization.isMinOn_sum_range_reddiLoss`: for `C ≥ 2`, the point `-1`
  minimizes this sum over `[-1, 1]`.
* `TauCeti.OnlineConvexOptimization.reddi_iterate`: the iterates of projected Adam stay in
  `(0, 1]` and return to `1` at every round `3 * s + 1`.
* `TauCeti.OnlineConvexOptimization.reddi_regret`: the regret of these iterates against `-1`
  after `3 * n` rounds is at least `(2 * C - 4) * n`.
* `TauCeti.OnlineConvexOptimization.reddi_not_tendsto_regret_div`: for `C > 2` their average
  regret against `-1` does not tend to `0`.

## Implementation notes

The estimate of Reddi, Kale and Kumar for the return to `1` fails in the first block, whose
second moments are computed exactly: with `β₂ = b`, `v 1 = (1 - b) * C ^ 2`,
`v 2 = (1 - b) * (2 - b)` and `v 3 = (1 - b) * (1 + 2 * b - b ^ 2)`. The later blocks use the
bounds `(1 - b) * C ^ 2 ≤ v (3 * s + 1)` and `v (3 * s + 2), v (3 * s + 3) ≤ 2 * (1 - b)`.

## References

* S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*, ICLR 2018,
  arXiv:1904.09237, Theorem 1 and Appendix A.
-/

public section

open Filter Finset Topology

namespace TauCeti.OnlineConvexOptimization

/-- The derivative of the Reddi–Kale–Kumar loss of round `t`: `C` when `t % 3 = 1` and `-1`
otherwise. -/
def reddiGrad (C : ℝ) (t : ℕ) : ℝ := if t % 3 = 1 then C else -1

/-- The Reddi–Kale–Kumar online loss of round `t` on `ℝ`: `C * x` when `t % 3 = 1` and `-x`
otherwise. -/
def reddiLoss (C : ℝ) (t : ℕ) (x : ℝ) : ℝ := if t % 3 = 1 then C * x else -x

@[simp]
theorem reddiGrad_of_mod_eq_one (C : ℝ) {t : ℕ} (h : t % 3 = 1) : reddiGrad C t = C := by
  simp [reddiGrad, h]

@[simp]
theorem reddiGrad_of_mod_ne_one (C : ℝ) {t : ℕ} (h : t % 3 ≠ 1) : reddiGrad C t = -1 := by
  simp [reddiGrad, h]

/-- The loss of round `t` is linear with slope `reddiGrad C t`. -/
theorem reddiLoss_eq_mul (C : ℝ) (t : ℕ) (x : ℝ) : reddiLoss C t x = reddiGrad C t * x := by
  unfold reddiLoss reddiGrad
  split_ifs <;> ring

/-- The derivative of the loss of round `t` is `reddiGrad C t` at every point. -/
theorem hasDerivAt_reddiLoss (C : ℝ) (t : ℕ) (x : ℝ) :
    HasDerivAt (reddiLoss C t) (reddiGrad C t) x := by
  simpa [funext (reddiLoss_eq_mul C t)] using (hasDerivAt_id x).const_mul (reddiGrad C t)

/-- A sum over the first `n + 1` blocks of three indices splits off the last block. -/
private lemma sum_range_three_mul_succ (F : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range (3 * (n + 1)), F t =
      ∑ t ∈ range (3 * n), F t + (F (3 * n) + F (3 * n + 1) + F (3 * n + 2)) := by
  rw [mul_add, mul_one, sum_range_add]
  simp [sum_range_succ, add_assoc]

/-- The Reddi–Kale–Kumar losses of rounds `1, …, 3 * n` add up to `n * (C - 2) * y`. -/
theorem sum_range_reddiLoss (C : ℝ) (n : ℕ) (y : ℝ) :
    ∑ t ∈ range (3 * n), reddiLoss C (t + 1) y = n * (C - 2) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_three_mul_succ, ih]
    simp only [reddiLoss_eq_mul, reddiGrad_of_mod_eq_one C (t := 3 * n + 1) (by omega),
      reddiGrad_of_mod_ne_one C (t := 3 * n + 1 + 1) (by omega),
      reddiGrad_of_mod_ne_one C (t := 3 * n + 2 + 1) (by omega)]
    push_cast
    ring

/-- For `C ≥ 2`, the point `-1` minimizes the total loss of rounds `1, …, 3 * n` over
`[-1, 1]`. -/
theorem isMinOn_sum_range_reddiLoss {C : ℝ} (hC : 2 ≤ C) (n : ℕ) :
    IsMinOn (fun y ↦ ∑ t ∈ range (3 * n), reddiLoss C (t + 1) y) (Set.Icc (-1) 1) (-1) := by
  intro y hy
  simp only [Set.mem_ofPred_eq, sum_range_reddiLoss]
  have : 0 ≤ (n : ℝ) * (C - 2) := mul_nonneg n.cast_nonneg (by linarith)
  nlinarith [hy.1]

/-- One block of three rounds of the clipped iteration. From `1`, a step down by `A < 1`
followed by two steps up by `B` and `D` with `A ≤ B + D` stays in `(0, 1]` and returns to `1`. -/
private lemma clip_block {A B D y₂ y₃ y₄ : ℝ} (hA : 0 ≤ A) (hA₁ : A < 1) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hABD : A ≤ B + D) (h₂ : y₂ = max (-1) (min 1 (1 - A)))
    (h₃ : y₃ = max (-1) (min 1 (y₂ + B))) (h₄ : y₄ = max (-1) (min 1 (y₃ + D))) :
    (0 < y₂ ∧ y₂ ≤ 1) ∧ (0 < y₃ ∧ y₃ ≤ 1) ∧ y₄ = 1 := by
  have e₂ : y₂ = 1 - A := by
    rw [h₂, min_eq_right (by linarith), max_eq_right (by linarith)]
  have e₃ : y₃ = min 1 (1 - A + B) := by
    rw [h₃, e₂, max_eq_right (le_min (by norm_num) (by linarith))]
  have hy₃ : 1 ≤ y₃ + D := by
    rcases min_cases 1 (1 - A + B) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [e₃, h] <;> linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [e₃]
    exact lt_min one_pos (by linarith)
  · rw [e₃]
    exact min_le_left _ _
  · rw [h₄, min_eq_left hy₃, max_eq_right (by norm_num)]

/-- If `l ^ 2 * C ^ 2 * Q ≤ P` and `(1 - l) ^ 2 * C ^ 2 * R ≤ P` for some `l ∈ [0, 1]`, then
`C / √P ≤ 1 / √Q + 1 / √R`. -/
private lemma div_sqrt_le_one_div_sqrt_add {C P Q R l : ℝ} (hC : 0 ≤ C) (hl₀ : 0 ≤ l)
    (hl₁ : l ≤ 1) (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hlQ : l ^ 2 * C ^ 2 * Q ≤ P)
    (hlR : (1 - l) ^ 2 * C ^ 2 * R ≤ P) :
    C / √P ≤ 1 / √Q + 1 / √R := by
  have key {m S : ℝ} (hm : 0 ≤ m) (hS : 0 < S) (h : m ^ 2 * C ^ 2 * S ≤ P) :
      m * C / √P ≤ 1 / √S := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hP) (Real.sqrt_pos.2 hS), one_mul,
      ← Real.sqrt_sq (mul_nonneg hm hC), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by rwa [mul_pow])
  calc C / √P = l * C / √P + (1 - l) * C / √P := by ring
    _ ≤ 1 / √Q + 1 / √R := add_le_add (key hl₀ hQ hlQ) (key (by linarith) hR hlR)

/-- Bounds on the second moments of the Reddi–Kale–Kumar sequence, with `β₂ = b` and
`b * C ^ 2 = 1 - b`: the moment of the first round of each block is at least `(1 - b) * C ^ 2`,
and the moments of the two other rounds lie between `1 - b` and `2 * (1 - b)`. -/
private lemma reddi_secondMoment_bounds {C b : ℝ} (hC : 2 ≤ C) (hb₀ : 0 < b)
    (hbC : b * C ^ 2 = 1 - b) {v : ℕ → ℝ} (hv₀ : v 0 = 0)
    (hv : ∀ t, v (t + 1) = b * v t + (1 - b) * reddiGrad C (t + 1) ^ 2) (s : ℕ) :
    (1 - b) * C ^ 2 ≤ v (3 * s + 1) ∧ (1 - b ≤ v (3 * s + 2) ∧ v (3 * s + 2) ≤ 2 * (1 - b)) ∧
      (1 - b ≤ v (3 * s + 3) ∧ v (3 * s + 3) ≤ 2 * (1 - b)) := by
  have hb₅ : b ≤ 1 / 5 := by nlinarith
  have hg : ∀ t, reddiGrad C t ^ 2 ≤ C ^ 2 := fun t ↦ by
    unfold reddiGrad
    split_ifs <;> nlinarith
  have hnn : ∀ t, 0 ≤ v t := fun t ↦ by
    induction t with
    | zero => exact hv₀.ge
    | succ t ih => rw [hv]; nlinarith [sq_nonneg (reddiGrad C (t + 1))]
  have hle : ∀ t, v t ≤ C ^ 2 := fun t ↦ by
    induction t with
    | zero => rw [hv₀]; positivity
    | succ t ih => rw [hv]; nlinarith [hg (t + 1)]
  have h₁ := hv (3 * s)
  have h₂ := hv (3 * s + 1)
  have h₃ := hv (3 * s + 2)
  rw [reddiGrad_of_mod_eq_one C (by omega)] at h₁
  rw [reddiGrad_of_mod_ne_one C (by omega)] at h₂ h₃
  rw [show 3 * s + 1 + 1 = 3 * s + 2 from rfl] at h₂
  rw [show 3 * s + 2 + 1 = 3 * s + 3 from rfl] at h₃
  have := hnn (3 * s)
  have := hle (3 * s + 1)
  have h₂le : v (3 * s + 2) ≤ 2 * (1 - b) := by nlinarith
  refine ⟨by nlinarith, ⟨by nlinarith [hnn (3 * s + 1)], h₂le⟩,
    ⟨by nlinarith [hnn (3 * s + 2)], by nlinarith⟩⟩

/-- The return estimate of the first block: with `β₂ = b ≤ 1 / 5` and the exact second
moments `v 1 = (1 - b) * C ^ 2`, `v 2 = (1 - b) * (2 - b)` and
`v 3 = (1 - b) * (1 + 2 * b - b ^ 2)`, the downward step of round `1` is at most the sum of the
upward steps of rounds `2` and `3`. -/
private lemma reddi_first_block_le {C b : ℝ} (hC : 0 < C) (hb₀ : 0 < b) (hb₅ : b ≤ 1 / 5) :
    C / √(1 * ((1 - b) * C ^ 2)) ≤
      1 / √(2 * ((1 - b) * (2 - b))) + 1 / √(3 * ((1 - b) * (1 + 2 * b - b ^ 2))) := by
  have h₁ : 0 < 1 - b := by linarith
  have hC₂ : 0 < (1 - b) * C ^ 2 := by positivity
  -- The weight `l = (4 + b) / 8` splits the downward step between the two upward steps.
  have hb₂ := mul_pos hb₀ hb₀
  have hb₃ := mul_pos hb₂ hb₀
  have hQ : ((4 + b) / 8) ^ 2 * (2 * (2 - b)) ≤ 1 := by nlinarith
  have hR : (1 - (4 + b) / 8) ^ 2 * (3 * (1 + 2 * b - b ^ 2)) ≤ 1 := by
    nlinarith [mul_pos hb₃ hb₀]
  refine div_sqrt_le_one_div_sqrt_add hC.le (l := (4 + b) / 8) (by linarith) (by linarith)
    (by positivity) (by nlinarith) (by nlinarith) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left hQ hC₂.le]
  · nlinarith [mul_le_mul_of_nonneg_left hR hC₂.le]

/-- The return estimate of the later blocks: if the round `t ≥ 2` opens a block, with second
moments `v₁ ≥ (1 - b) * C ^ 2` and `v₂, v₃ ≤ 2 * (1 - b)` at rounds `t`, `t + 1` and `t + 2`, then
the downward step of round `t` is at most the sum of the upward steps of rounds `t + 1` and
`t + 2`. -/
private lemma reddi_later_block_le {C b t v₁ v₂ v₃ : ℝ} (hC : 0 < C) (h₁b : 0 < 1 - b)
    (ht : 2 ≤ t) (hv₁ : (1 - b) * C ^ 2 ≤ v₁) (hv₂ : 1 - b ≤ v₂) (hv₂' : v₂ ≤ 2 * (1 - b))
    (hv₃ : 1 - b ≤ v₃) (hv₃' : v₃ ≤ 2 * (1 - b)) :
    C / √(t * v₁) ≤ 1 / √((t + 1) * v₂) + 1 / √((t + 2) * v₃) := by
  have hbC : 0 < (1 - b) * C ^ 2 := by positivity
  -- Each upward step is at least half the downward step.
  have half {T w : ℝ} (hT : T ≤ t + 2) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * (1 - b)) :
      (1 / 2) ^ 2 * C ^ 2 * (T * w) ≤ t * v₁ :=
    calc (1 / 2) ^ 2 * C ^ 2 * (T * w) ≤ (1 / 2) ^ 2 * C ^ 2 * ((t + 2) * (2 * (1 - b))) := by
          gcongr
      _ ≤ t * ((1 - b) * C ^ 2) := by nlinarith
      _ ≤ t * v₁ := by gcongr
  refine div_sqrt_le_one_div_sqrt_add hC.le (l := 1 / 2) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith) (half (by linarith) (by linarith) hv₂') ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact half le_rfl (by linarith) hv₃'

/-- The two step estimates of the Reddi–Kale–Kumar sequence in the block starting at round
`3 * s + 1`, for the step sizes `σ t = α / √t / √(v t)`: the downward step `C * σ (3 * s + 1)` is
less than `1`, and at most the sum of the two upward steps that follow. -/
private lemma reddi_step_le {C b α : ℝ} (hC : 2 ≤ C) (hb₀ : 0 < b) (hbC : b * C ^ 2 = 1 - b)
    (hα : 0 ≤ α) (hα' : α < √(1 - b)) {v : ℕ → ℝ} (hv₀ : v 0 = 0)
    (hv : ∀ t, v (t + 1) = b * v t + (1 - b) * reddiGrad C (t + 1) ^ 2) {σ : ℕ → ℝ}
    (hσ : ∀ t, σ t = α / √(t : ℝ) / √(v t)) (s : ℕ) :
    C * σ (3 * s + 1) < 1 ∧ C * σ (3 * s + 1) ≤ σ (3 * s + 2) + σ (3 * s + 3) := by
  obtain ⟨hv₁, ⟨hv₂, hv₂'⟩, hv₃, hv₃'⟩ := reddi_secondMoment_bounds hC hb₀ hbC hv₀ hv s
  have hC₀ : 0 < C := by linarith
  have hb₅ : b ≤ 1 / 5 := by nlinarith
  have h₁b : 0 < 1 - b := by linarith
  have hσ' (k : ℕ) : σ k = α * (1 / √((k : ℝ) * v k)) := by
    rw [hσ, Real.sqrt_mul k.cast_nonneg]
    ring
  have hP : (1 - b) * C ^ 2 ≤ ((3 * s + 1 : ℕ) : ℝ) * v (3 * s + 1) := by
    have : (1 : ℝ) ≤ ((3 * s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * s + 1)
    simpa using mul_le_mul this hv₁ (by positivity) (by positivity)
  have hP₀ : 0 < ((3 * s + 1 : ℕ) : ℝ) * v (3 * s + 1) := lt_of_lt_of_le (by positivity) hP
  rw [hσ', hσ', hσ', ← mul_assoc, mul_comm C α, mul_assoc, mul_one_div]
  constructor
  · rw [← mul_div_assoc, div_lt_one (Real.sqrt_pos.2 hP₀)]
    calc α * C < √(1 - b) * C := mul_lt_mul_of_pos_right hα' hC₀
      _ = √((1 - b) * C ^ 2) := by rw [Real.sqrt_mul h₁b.le, Real.sqrt_sq hC₀.le]
      _ ≤ _ := Real.sqrt_le_sqrt hP
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hα
  rcases s with _ | s
  · -- The first block, whose second moments are computed exactly.
    have e₁ : v 1 = (1 - b) * C ^ 2 := by
      rw [hv, hv₀, reddiGrad_of_mod_eq_one C (by norm_num)]
      ring
    have e₂ : v 2 = (1 - b) * (2 - b) := by
      rw [hv, e₁, reddiGrad_of_mod_ne_one C (by norm_num)]
      linear_combination (1 - b) * hbC
    have e₃ : v 3 = (1 - b) * (1 + 2 * b - b ^ 2) := by
      rw [hv, e₂, reddiGrad_of_mod_ne_one C (by norm_num)]
      ring
    simpa [e₁, e₂, e₃] using reddi_first_block_le hC₀ hb₀ hb₅
  · have e₂ : ((3 * (s + 1) + 2 : ℕ) : ℝ) = ((3 * (s + 1) + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have e₃ : ((3 * (s + 1) + 3 : ℕ) : ℝ) = ((3 * (s + 1) + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [e₂, e₃]
    refine reddi_later_block_le hC₀ h₁b ?_ hv₁ hv₂ hv₂' hv₃ hv₃'
    exact_mod_cast (by omega : 2 ≤ 3 * (s + 1) + 1)

/-- **The Reddi–Kale–Kumar counterexample.** Let `C ≥ 2`, `β₂ = 1 / (1 + C ^ 2)` and
`0 ≤ α < √(1 - β₂)`. Run projected Adam with `β₁ = 0`, without bias correction and `ε`, on the
losses `reddiLoss C t` over `[-1, 1]`, from `x 1 = 1` and `v 0 = 0`:
`v t = β₂ * v (t - 1) + (1 - β₂) * reddiGrad C t ^ 2` and
`x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad C t / √(v t)))` for `t ≥ 1`. Then
`x t ∈ (0, 1]` for every `t ≥ 1`, and `x (3 * s + 1) = 1` for every `s`. -/
theorem reddi_iterate {C α : ℝ} (hC : 2 ≤ C) (hα : 0 ≤ α) (hα' : α < √(1 - 1 / (1 + C ^ 2)))
    (x v : ℕ → ℝ) (hx1 : x 1 = 1) (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + C ^ 2) * v (t - 1) +
      (1 - 1 / (1 + C ^ 2)) * reddiGrad C t ^ 2)
    (hx : ∀ t, 1 ≤ t →
      x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad C t / √(v t)))) :
    (∀ t, 1 ≤ t → 0 < x t ∧ x t ≤ 1) ∧ ∀ s, x (3 * s + 1) = 1 := by
  set b := 1 / (1 + C ^ 2) with hb
  have hb₀ : 0 < b := by positivity
  have hbC : b * C ^ 2 = 1 - b := by
    rw [hb]
    field_simp
    ring
  have hv' (t : ℕ) : v (t + 1) = b * v t + (1 - b) * reddiGrad C (t + 1) ^ 2 := by
    simpa only [Nat.add_sub_cancel] using hv (t + 1) (by omega)
  set σ : ℕ → ℝ := fun t ↦ α / √(t : ℝ) / √(v t) with hσ
  have hstep (t : ℕ) (ht : 1 ≤ t) :
      x (t + 1) = max (-1) (min 1 (x t - reddiGrad C t * σ t)) := by
    rw [hx t ht, show α / √(t : ℝ) * reddiGrad C t / √(v t) = reddiGrad C t * σ t by
      simp only [hσ]
      ring]
  -- One block: from `x (3 * s + 1) = 1` the iterate stays in `(0, 1]` and returns to `1`.
  have hblock (s : ℕ) (hs : x (3 * s + 1) = 1) :
      (0 < x (3 * s + 2) ∧ x (3 * s + 2) ≤ 1) ∧ (0 < x (3 * s + 3) ∧ x (3 * s + 3) ≤ 1) ∧
        x (3 * s + 4) = 1 := by
    obtain ⟨hA, hABD⟩ := reddi_step_le hC hb₀ hbC hα hα' hv0 hv' (σ := σ) (fun _ ↦ rfl) s
    have hσ₀ (k : ℕ) : 0 ≤ σ k := by positivity
    have h₂ := hstep (3 * s + 1) (by omega)
    have h₃ := hstep (3 * s + 2) (by omega)
    have h₄ := hstep (3 * s + 3) (by omega)
    rw [hs, reddiGrad_of_mod_eq_one C (by omega)] at h₂
    rw [reddiGrad_of_mod_ne_one C (by omega), neg_one_mul, sub_neg_eq_add] at h₃ h₄
    exact clip_block (mul_nonneg (by linarith) (hσ₀ _)) hA (hσ₀ _) (hσ₀ _) hABD h₂ h₃ h₄
  have hret (s : ℕ) : x (3 * s + 1) = 1 := by
    induction s with
    | zero => simpa using hx1
    | succ s ih => simpa [show 3 * (s + 1) + 1 = 3 * s + 4 by ring] using (hblock s ih).2.2
  refine ⟨fun t ht ↦ ?_, hret⟩
  obtain ⟨s, rfl | rfl | rfl⟩ : ∃ s, t = 3 * s + 1 ∨ t = 3 * s + 2 ∨ t = 3 * s + 3 :=
    ⟨(t - 1) / 3, by omega⟩
  · rw [hret s]
    norm_num
  · exact (hblock s (hret s)).1
  · exact (hblock s (hret s)).2.1

/-- **The regret of Adam on the Reddi–Kale–Kumar losses grows linearly.** Under the
hypotheses of `TauCeti.OnlineConvexOptimization.reddi_iterate`, the regret of the iterates
against the point `-1` over the rounds `1, …, 3 * n`, that is
`∑_{t = 1}^{3 n} (reddiLoss C t (x t) - reddiLoss C t (-1))`, is at least `(2 * C - 4) * n`.
By `TauCeti.OnlineConvexOptimization.isMinOn_sum_range_reddiLoss`, `-1` is the best fixed point
in `[-1, 1]`, so for `C > 2` the average regret does not tend to `0`
(`TauCeti.OnlineConvexOptimization.reddi_not_tendsto_regret_div`). -/
theorem reddi_regret {C α : ℝ} (hC : 2 ≤ C) (hα : 0 ≤ α) (hα' : α < √(1 - 1 / (1 + C ^ 2)))
    (x v : ℕ → ℝ) (hx1 : x 1 = 1) (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + C ^ 2) * v (t - 1) +
      (1 - 1 / (1 + C ^ 2)) * reddiGrad C t ^ 2)
    (hx : ∀ t, 1 ≤ t →
      x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad C t / √(v t)))) (n : ℕ) :
    (2 * C - 4) * n ≤ regret (fun t ↦ reddiLoss C (t + 1)) (fun t ↦ x (t + 1)) (3 * n) (-1) := by
  obtain ⟨hbd, hret⟩ := reddi_iterate hC hα hα' x v hx1 hv0 hv hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [regret_def] at ih ⊢
    rw [sum_range_three_mul_succ]
    have h₂ := (hbd (3 * n + 1 + 1) (by omega)).2
    have h₃ := (hbd (3 * n + 2 + 1) (by omega)).2
    simp only [reddiLoss_eq_mul, reddiGrad_of_mod_eq_one C (t := 3 * n + 1) (by omega),
      reddiGrad_of_mod_ne_one C (t := 3 * n + 1 + 1) (by omega),
      reddiGrad_of_mod_ne_one C (t := 3 * n + 2 + 1) (by omega), hret n] at ih ⊢
    push_cast
    linarith

/-- **The average regret of Adam on the Reddi–Kale–Kumar losses does not tend to `0`.** Under
the hypotheses of `TauCeti.OnlineConvexOptimization.reddi_iterate` with `C > 2`, the regret of
the iterates against `-1` over the rounds `1, …, T`, divided by `T`, does not tend to `0`: by
`TauCeti.OnlineConvexOptimization.reddi_regret` it is at least `(2 * C - 4) / 3 > 0` at every
`T = 3 * n` with `n ≥ 1`. -/
theorem reddi_not_tendsto_regret_div {C α : ℝ} (hC : 2 < C) (hα : 0 ≤ α)
    (hα' : α < √(1 - 1 / (1 + C ^ 2))) (x v : ℕ → ℝ) (hx1 : x 1 = 1) (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + C ^ 2) * v (t - 1) +
      (1 - 1 / (1 + C ^ 2)) * reddiGrad C t ^ 2)
    (hx : ∀ t, 1 ≤ t →
      x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad C t / √(v t)))) :
    ¬Tendsto (fun T : ℕ ↦
      regret (fun t ↦ reddiLoss C (t + 1)) (fun t ↦ x (t + 1)) T (-1) / T) atTop (𝓝 0) := by
  intro h
  -- Along the rounds `T = 3 * n`, the average regret stays above `(2 * C - 4) / 3`.
  have h₃ : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have hle : (2 * C - 4) / 3 ≤ 0 := by
    refine ge_of_tendsto (h.comp h₃) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn : (0 : ℝ) < 3 * n := by positivity
    rw [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ hn]
    linarith [reddi_regret hC.le hα hα' x v hx1 hv0 hv hx n]
  linarith

end TauCeti.OnlineConvexOptimization
