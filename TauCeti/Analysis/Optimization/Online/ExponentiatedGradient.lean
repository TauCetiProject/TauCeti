/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.Online.MirrorDescent
public import TauCeti.GameTheory.Hedge
import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# Exponentiated gradient is mirror descent with the negative entropy

On the probability simplex `TauCeti.simplex ι` of a finite type `ι`, run mirror descent with the
negative entropy `q ↦ ∑ a, q a * log (q a)` as mirror map, a step `η` and continuous linear losses
`g t` on `ι → ℝ`. Write `g t (Pi.single a 1)` for the loss of the action `a`, so that
`g t q = ∑ a, q a * g t (Pi.single a 1)`. This file shows that, from a start with positive
coordinates, the iterates are those of the exponentiated gradient method: each step multiplies
the weight of every action `a` by `exp (-(η * g t (Pi.single a 1)))` and normalizes,

`x (t + 1) = normalizeWeights fun a ↦ x t a * exp (-(η * g t (Pi.single a 1)))`,

so that `x t` is `x 0` reweighted by the exponential of the cumulative losses. From the uniform
start these are exactly the strategies of Hedge, `TauCeti.hedge η`, played against the payoffs
`-g t (Pi.single a 1)`; so on the simplex mirror descent and follow the regularized leader with
the negative entropy coincide.

The step rests on the Bregman divergence of the negative entropy,
`TauCeti.bregmanDiv_sum_mul_log`: at a point `z` with positive coordinates, the objective
`y ↦ η * φ y + bregmanDiv ψ y z` is, on the simplex, the relative entropy of `y` against the
weights `z a * exp (-(η * φ (Pi.single a 1)))` up to an additive constant. The Gibbs inequality
on the simplex, `TauCeti.neg_log_sum_le_sum_mul_log_div`, and its equality case
`TauCeti.sum_mul_log_div_eq_neg_log_sum_iff` then show that the normalized weights are its only
minimizer over the simplex.

## Main results

* `TauCeti.OnlineConvexOptimization.isMinOn_mul_add_bregmanDiv_sum_mul_log_iff`: the step of
  mirror descent with the negative entropy from a point with positive coordinates has exactly one
  minimizer over the simplex, the multiplicative update.
* `TauCeti.OnlineConvexOptimization.isMirrorDescent_sum_mul_log_iff`: mirror descent with the
  negative entropy from a start with positive coordinates in the simplex is the exponentiated
  gradient recursion.
* `TauCeti.OnlineConvexOptimization.isMirrorDescent_sum_mul_log_iff_eq_normalizeWeights`: its
  iterates in closed form, the start reweighted by the exponential of the cumulative losses.
* `TauCeti.OnlineConvexOptimization.isMirrorDescent_sum_mul_log_iff_eq_hedge_play`: from the
  uniform start they are the strategies of Hedge against the negated losses.

## References

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Section 6.6 and
  Lemma 6.33, for online mirror descent with the negative entropy on the simplex.
* J. Kivinen and M. K. Warmuth, *Exponentiated gradient versus gradient descent for linear
  predictors*, Information and Computation **132** (1997), 1–63.
-/

public section

open Finset Real

namespace TauCeti.OnlineConvexOptimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the simplex, the objective of a step of mirror descent with the negative entropy from a
point `z` with positive coordinates is the relative entropy against the weights
`w a = z a * exp (-(η * φ (Pi.single a 1)))`, up to the constant `∑ a, z a - 1`. -/
private theorem mul_add_bregmanDiv_sum_mul_log_eq {z : ι → ℝ} (hz : ∀ a, 0 < z a) {η : ℝ}
    {φ : StrongDual ℝ (ι → ℝ)} {w : ι → ℝ} (hw : ∀ a, w a = z a * exp (-(η * φ (Pi.single a 1))))
    {y : ι → ℝ} (hy : y ∈ simplex ι) :
    η * φ y + bregmanDiv (fun q : ι → ℝ ↦ ∑ a, q a * log (q a)) y z =
      ∑ a, y a * log (y a / w a) + (∑ a, z a - 1) := by
  -- Termwise, `y * log (y / (z * exp (-c))) = y * (log (y / z) + c)`; a zero weight gives `0`.
  have hterm a : η * (y a * φ (Pi.single a 1)) + (y a * log (y a / z a) - y a + z a) =
      y a * log (y a / w a) + (z a - y a) := by
    rcases eq_or_ne (y a) 0 with hy0 | hy0
    · simp [hy0]
    · rw [hw, log_div hy0 (mul_pos (hz a) (exp_pos _)).ne', log_mul (hz a).ne' (exp_ne_zero _),
        log_exp, log_div hy0 (hz a).ne']
      ring
  -- The functional `φ` is the sum of the coordinates weighted by its values on the basis vectors.
  have hφ : φ y = ∑ a, y a * φ (Pi.single a 1) := by
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [bregmanDiv_sum_mul_log y fun a ↦ (hz a).ne', hφ, mul_sum,
    ← sum_add_distrib, sum_congr rfl fun a _ ↦ hterm a, sum_add_distrib, sum_sub_distrib,
    (mem_simplex_iff.1 hy).2]

/-- **A step of exponentiated gradient.** For a point `z` with positive coordinates, a point `y`
of the simplex minimizes the objective `y ↦ η * φ y + bregmanDiv ψ y z` of mirror descent with the
negative entropy `ψ` over the simplex exactly when it is the multiplicative update
`normalizeWeights fun a ↦ z a * exp (-(η * φ (Pi.single a 1)))`. -/
theorem isMinOn_mul_add_bregmanDiv_sum_mul_log_iff {z : ι → ℝ} (hz : ∀ a, 0 < z a) (η : ℝ)
    (φ : StrongDual ℝ (ι → ℝ)) {y : ι → ℝ} (hy : y ∈ simplex ι) :
    IsMinOn (fun y ↦ η * φ y + bregmanDiv (fun q : ι → ℝ ↦ ∑ a, q a * log (q a)) y z)
        (simplex ι) y ↔
      y = normalizeWeights fun a ↦ z a * exp (-(η * φ (Pi.single a 1))) := by
  set w : ι → ℝ := fun a ↦ z a * exp (-(η * φ (Pi.single a 1)))
  have hw a : 0 < w a := mul_pos (hz a) (exp_pos _)
  have hobj {q : ι → ℝ} (hq : q ∈ simplex ι) := mul_add_bregmanDiv_sum_mul_log_eq hz
    (w := w) (fun _ ↦ rfl) hq
  have : Nonempty ι := by
    by_contra hι
    simp [not_nonempty_iff.1 hι] at hy
  -- The normalized weights lie in the simplex and attain the lower bound `-log ∑ a, w a`.
  have hp : normalizeWeights w ∈ simplex ι :=
    normalizeWeights_mem_simplex (fun a ↦ (hw a).le) (sum_pos (fun a _ ↦ hw a) univ_nonempty).ne'
  have hval := (sum_mul_log_div_eq_neg_log_sum_iff hw hp).2 rfl
  rw [← sum_mul_log_div_eq_neg_log_sum_iff hw hy]
  constructor
  · intro h
    refine le_antisymm ?_ (neg_log_sum_le_sum_mul_log_div hw hy)
    have := isMinOn_iff.1 h _ hp
    rw [hobj hy, hobj hp, hval] at this
    linarith
  · intro h
    refine isMinOn_iff.2 fun q hq ↦ ?_
    rw [hobj hy, hobj hq, h]
    linarith [neg_log_sum_le_sum_mul_log_div hw hq]

variable {η : ℝ} {g : ℕ → StrongDual ℝ (ι → ℝ)} {x : ℕ → ι → ℝ}

/-- **Mirror descent with the negative entropy is exponentiated gradient.** On the simplex, from
a start `x 0` with positive coordinates, a sequence `x` consists of iterates of mirror descent with
the negative entropy as mirror map exactly when each step is the multiplicative update
`x (t + 1) = normalizeWeights fun a ↦ x t a * exp (-(η * g t (Pi.single a 1)))`. -/
theorem isMirrorDescent_sum_mul_log_iff (hx₀ : x 0 ∈ simplex ι) (hpos : ∀ a, 0 < x 0 a) :
    IsMirrorDescent (simplex ι) (fun q ↦ ∑ a, q a * log (q a)) η g x ↔
      ∀ t, x (t + 1) = normalizeWeights fun a ↦ x t a * exp (-(η * g t (Pi.single a 1))) := by
  have : Nonempty ι := by
    by_contra hι
    simp [not_nonempty_iff.1 hι] at hx₀
  constructor
  · intro hx
    -- By induction the iterates have positive coordinates, so each step is the update.
    have hstep t (ht : ∀ a, 0 < x t a) :=
      (isMinOn_mul_add_bregmanDiv_sum_mul_log_iff ht η (g t) (hx.mem (t + 1))).1 (hx.isMinOn t)
    have hpos' : ∀ t a, 0 < x t a := by
      intro t
      induction t with
      | zero => exact hpos
      | succ t ih =>
        rw [hstep t ih]
        exact normalizeWeights_pos fun a ↦ mul_pos (ih a) (exp_pos _)
    exact fun t ↦ hstep t (hpos' t)
  · intro h
    -- By induction the updates stay in the simplex with positive coordinates.
    have hmem : ∀ t, x t ∈ simplex ι ∧ ∀ a, 0 < x t a := by
      intro t
      induction t with
      | zero => exact ⟨hx₀, hpos⟩
      | succ t ih =>
        have hw a : 0 < x t a * exp (-(η * g t (Pi.single a 1))) := mul_pos (ih.2 a) (exp_pos _)
        rw [h t]
        exact ⟨normalizeWeights_mem_simplex (fun a ↦ (hw a).le)
          (sum_pos (fun a _ ↦ hw a) univ_nonempty).ne', normalizeWeights_pos hw⟩
    exact isMirrorDescent_iff.2 fun t ↦ ⟨(hmem t).1,
      (isMinOn_mul_add_bregmanDiv_sum_mul_log_iff (hmem t).2 η (g t) (hmem (t + 1)).1).2 (h t)⟩

/-- The multiplicative update applied to the start reweighted by the exponential of the losses
before round `t` gives the start reweighted by the exponential of the losses before round
`t + 1`. -/
private theorem normalizeWeights_mul_exp_sum_range {z : ι → ℝ} (hz : ∀ a, 0 < z a) (t : ℕ) :
    (normalizeWeights fun a ↦
        normalizeWeights (fun b ↦ z b * exp (-(η * ∑ s ∈ range t, g s (Pi.single b 1)))) a *
          exp (-(η * g t (Pi.single a 1)))) =
      normalizeWeights fun a ↦ z a * exp (-(η * ∑ s ∈ range (t + 1), g s (Pi.single a 1))) := by
  cases isEmpty_or_nonempty ι
  · exact funext fun a ↦ isEmptyElim a
  have hS : 0 < ∑ b, z b * exp (-(η * ∑ s ∈ range t, g s (Pi.single b 1))) :=
    sum_pos (fun b _ ↦ mul_pos (hz b) (exp_pos _)) univ_nonempty
  -- The update multiplies the reweighted start by the next factor and divides by a constant.
  have h : (fun a ↦
        normalizeWeights (fun b ↦ z b * exp (-(η * ∑ s ∈ range t, g s (Pi.single b 1)))) a *
          exp (-(η * g t (Pi.single a 1)))) =
      fun a ↦ (∑ b, z b * exp (-(η * ∑ s ∈ range t, g s (Pi.single b 1))))⁻¹ *
        (z a * exp (-(η * ∑ s ∈ range (t + 1), g s (Pi.single a 1)))) := by
    funext a
    rw [normalizeWeights_apply, sum_range_succ, mul_add, neg_add, exp_add]
    field_simp
  rw [h, normalizeWeights_const_mul (inv_ne_zero hS.ne')]

/-- **The iterates of exponentiated gradient in closed form.** On the simplex, from a start `x 0`
with positive coordinates, a sequence `x` consists of iterates of mirror descent with the negative
entropy as mirror map exactly when each `x t` is the start reweighted by the exponential of the
cumulative losses before round `t`,
`x t = normalizeWeights fun a ↦ x 0 a * exp (-(η * ∑_{s < t} g s (Pi.single a 1)))`. -/
theorem isMirrorDescent_sum_mul_log_iff_eq_normalizeWeights (hx₀ : x 0 ∈ simplex ι)
    (hpos : ∀ a, 0 < x 0 a) :
    IsMirrorDescent (simplex ι) (fun q ↦ ∑ a, q a * log (q a)) η g x ↔
      ∀ t, x t = normalizeWeights fun a ↦
        x 0 a * exp (-(η * ∑ s ∈ range t, g s (Pi.single a 1))) := by
  rw [isMirrorDescent_sum_mul_log_iff hx₀ hpos]
  constructor
  · intro h t
    induction t with
    | zero =>
      funext a
      simp [normalizeWeights_apply, (mem_simplex_iff.1 hx₀).2]
    | succ t ih => rw [h t, ih, normalizeWeights_mul_exp_sum_range hpos]
  · intro h t
    rw [h (t + 1), h t, normalizeWeights_mul_exp_sum_range hpos]

/-- **Exponentiated gradient from the uniform start is Hedge.** On the simplex of a nonempty
finite type, a sequence `x` starting at the uniform distribution consists of iterates of mirror
descent with the negative entropy as mirror map, step `η` and linear losses `g` exactly when
`x t` is, for every `t`, the strategy that Hedge with rate `η` plays at round `t` against the
payoffs `fun a ↦ -g s (Pi.single a 1)`. -/
theorem isMirrorDescent_sum_mul_log_iff_eq_hedge_play [Nonempty ι]
    (hx₀ : x 0 = fun _ ↦ (Fintype.card ι : ℝ)⁻¹) :
    IsMirrorDescent (simplex ι) (fun q ↦ ∑ a, q a * log (q a)) η g x ↔
      x = (hedge η).play fun s a ↦ -g s (Pi.single a 1) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hplay t : (hedge η).play (fun s a ↦ -g s (Pi.single a 1)) t =
      normalizeWeights fun a ↦
        x 0 a * exp (-(η * ∑ s ∈ range t, g s (Pi.single a 1))) := by
    rw [hx₀, normalizeWeights_const_mul hcard.ne', hedge_play]
    funext a
    simp [normalizeWeights_apply, sum_neg_distrib]
  rw [isMirrorDescent_sum_mul_log_iff_eq_normalizeWeights (hx₀ ▸ const_inv_card_mem_simplex)
    (by simp [hx₀, hcard]), funext_iff]
  simp only [hplay]

end TauCeti.OnlineConvexOptimization
