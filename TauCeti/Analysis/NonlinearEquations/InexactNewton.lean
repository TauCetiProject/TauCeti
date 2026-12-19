/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Inexact Newton methods

Let `E` and `F` be normed spaces (`E` a Banach space for the linear and superlinear results),
and let `f : E → F` have derivative `f' x` at every point `x` of a ball about a zero `x⋆`, with
`f'(x⋆)` invertible.
An *inexact Newton sequence* with forcing terms `η` solves the Newton equation only up to a
relative residual: `‖f(x_k) + f'(x_k)(x_{k+1} - x_k)‖ ≤ η_k ‖f(x_k)‖`
(`TauCeti.IsInexactNewtonSeq`).

Writing `e = x - x⋆` and `x₊ = x + s`, at a point where `f'(x)` is invertible
`e₊ = f'(x)⁻¹ ((f x + f'(x) s) - (f x - f'(x) e))`. The first term is the residual of the step,
of norm at most `η ‖f x‖ ≤ η L ‖e‖`, and the second is the error of the linearization at `x`,
which is `o(e)` when `f'` is continuous at `x⋆` and `O(‖e‖²)` when `f'` is Lipschitz. Hence:

* with a Lipschitz derivative, `‖x₊ - x⋆‖ ≤ K (‖e‖ + η) ‖e‖` near `x⋆`, and forcing terms
  `η_k ≤ c ‖f(x_k)‖` give quadratic convergence;
* with `f'` continuous at `x⋆`, forcing terms bounded by a small `ηBar` give q-linear convergence,
  and forcing terms tending to `0` give superlinear convergence;
* with `f'` continuous at `x⋆`, forcing terms bounded by any `ηBar < 1` give q-linear
  convergence with any rate `t ∈ (ηBar, 1)` in the weighted norm `‖f'(x⋆) ·‖`: writing
  `A = f'(x⋆)`,
  `A e₊ = (f x + f'(x) s) - (f x - A e) + (A - f'(x)) s`, where the residual is at most
  `ηBar ‖f x‖`, `‖f x‖ = ‖A e‖ + o(e)`, and the other two terms are `o(e)`.

The forcing terms may be negative; a step with `η < 0` forces `f x = 0` and `f'(x) s = 0`.

## Main definitions

* `TauCeti.IsInexactNewtonSeq f f' η x`: `x` is an inexact Newton sequence with forcing terms `η`.

## Main results

* `TauCeti.inexactNewton_step_le`: with `f'` continuous at `x⋆`, there is `C` such that for every
  `ε > 0`, near `x⋆` every inexact Newton step with forcing term `η` has
  `‖x + s - x⋆‖ ≤ (C max η 0 + ε) ‖x - x⋆‖`.
* `TauCeti.inexactNewton_one_step`: the one-step estimate under a Lipschitz derivative.
* `TauCeti.inexactNewton_linear`: local q-linear convergence for small forcing terms.
* `TauCeti.inexactNewton_superlinear`: local superlinear convergence for forcing terms tending to
  `0`.
* `TauCeti.inexactNewton_weighted_error_le`: the error identity of one step in the weighted norm
  `‖f'(x⋆) ·‖`, valid at every point.
* `TauCeti.inexactNewton_weighted_step_le`: near `x⋆`, a step with forcing term `η ≤ ηBar < t`
  contracts the weighted error `‖f'(x⋆)(x - x⋆)‖` by `t`.
* `TauCeti.inexactNewton_weighted`: local convergence for any forcing bound `ηBar < 1`, with
  the weighted error contracting by every `t > ηBar` at every step.
* `TauCeti.inexactNewton_quadratic_step_le`: under a Lipschitz bound of `f'` at `x⋆`, a step with
  forcing term `η ≤ c ‖f x‖` has `‖x + s - x⋆‖ ≤ K ‖x - x⋆‖²`.
* `TauCeti.inexactNewton_quadratic`: local quadratic convergence under a Lipschitz bound of `f'`
  at `x⋆` for forcing terms `η_k ≤ c ‖f(x_k)‖`.

The weighted-norm and quadratic results need neither completeness of `E` nor invertibility of
`f'(x)` for `x ≠ x⋆`: they bound the step through `f'(x⋆)⁻¹` only.

## References

* C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*, SIAM, 1995: (6.1),
  p. 95, Theorem 6.1.1, p. 95, Theorem 6.1.2, p. 96, and Theorem 6.1.4, p. 99.
* J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006: (11.17) and
  Framework 11.2, p. 277, and Theorem 11.3, p. 278.

The linear-convergence statement corresponds to `exists_inexactNewton_linear_bound` of
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/NonlinearEquations/Newton.lean`, here for maps between two spaces with a derivative given on
a ball. The neighbourhood bounds behind these results (an invertible derivative with bounded
inverse and an `o(x - x⋆)` linearization error) adapt the proof of `TauCeti.newtonMap_sub_isLittleO`
in `TauCeti.Analysis.NonlinearEquations.Superlinear`.
-/

public section

open Asymptotics Filter Metric
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An **inexact Newton sequence** with forcing terms `η` (Nocedal–Wright, (11.17); Kelley, (6.1)):
the step `s_k = x_{k+1} - x_k` satisfies `‖f(x_k) + f'(x_k) s_k‖ ≤ η_k ‖f(x_k)‖`. -/
def IsInexactNewtonSeq (f : E → F) (f' : E → E →L[ℝ] F) (η : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k, ‖f (x k) + f' (x k) (x (k + 1) - x k)‖ ≤ η k * ‖f (x k)‖

/-- Unfolding `TauCeti.IsInexactNewtonSeq`. -/
theorem isInexactNewtonSeq_iff {f : E → F} {f' : E → E →L[ℝ] F} {η : ℕ → ℝ} {x : ℕ → E} :
    IsInexactNewtonSeq f f' η x ↔
      ∀ k, ‖f (x k) + f' (x k) (x (k + 1) - x k)‖ ≤ η k * ‖f (x k)‖ :=
  Iff.rfl

/-- **The error identity of an inexact Newton step in the weighted norm.** Let `f'(x⋆)` be
invertible, write `A = f'(x⋆)`, `m = ‖A⁻¹‖` and `θ = ‖A - f'(x)‖ m`. For every `x` and step `s`,
`(1 - θ) ‖A (x + s - x⋆)‖ ≤ ‖f x + f'(x) s‖ + ‖f x - A (x - x⋆)‖ + θ ‖A (x - x⋆)‖`. -/
theorem inexactNewton_weighted_error_le {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    (hinv : (f' xStar).IsInvertible) (x s : E) :
    (1 - ‖f' xStar - f' x‖ * ‖(f' xStar).inverse‖) * ‖f' xStar (x + s - xStar)‖ ≤
      ‖f x + f' x s‖ + ‖f x - f' xStar (x - xStar)‖ +
        ‖f' xStar - f' x‖ * ‖(f' xStar).inverse‖ * ‖f' xStar (x - xStar)‖ := by
  -- `‖s‖ ≤ ‖A⁻¹‖ ‖A s‖` and `A s = A (x + s - x⋆) - A (x - x⋆)`
  have hs : ‖s‖ ≤ ‖(f' xStar).inverse‖ *
      (‖f' xStar (x + s - xStar)‖ + ‖f' xStar (x - xStar)‖) := by
    have hAs : ‖f' xStar s‖ ≤ ‖f' xStar (x + s - xStar)‖ + ‖f' xStar (x - xStar)‖ := calc
      ‖f' xStar s‖ = ‖f' xStar (x + s - xStar) - f' xStar (x - xStar)‖ := by
        rw [← map_sub]
        congr 2
        abel
      _ ≤ _ := norm_sub_le _ _
    exact (hinv.norm_le_norm_inverse_mul_norm s).trans (by gcongr)
  have h : ‖f' xStar (x + s - xStar)‖ ≤
      ‖f x + f' x s‖ + ‖f x - f' xStar (x - xStar)‖ + ‖f' xStar - f' x‖ * ‖s‖ := calc
    ‖f' xStar (x + s - xStar)‖
        = ‖(f x + f' x s) - (f x - f' xStar (x - xStar)) + (f' xStar - f' x) s‖ := by
      rw [add_sub_right_comm, map_add, sub_apply]
      abel_nf
    _ ≤ _ := norm_add_le_of_le (norm_sub_le _ _) ((f' xStar - f' x).le_opNorm s)
  nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg (f' xStar - f' x))]

/-- **The inexact Newton step in the weighted norm.** Let `f` be differentiable at a zero `x⋆`
with derivative `f'(x⋆)`, invertible, and let `f'` be continuous at `x⋆`; let `ηBar < t`.
There is `δ > 0` with `‖f'(x⋆)(x + s - x⋆)‖ ≤ t ‖f'(x⋆)(x - x⋆)‖` whenever `x ∈ B(x⋆, δ)`,
`η ≤ ηBar` and `‖f x + f'(x) s‖ ≤ η ‖f x‖`. -/
theorem inexactNewton_weighted_step_le {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    (hd : HasFDerivAt f (f' xStar) xStar) (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0)
    (hinv : (f' xStar).IsInvertible) {ηBar t : ℝ} (ht : ηBar < t) :
    ∃ δ > 0, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ), η ≤ ηBar → ‖f x + f' x s‖ ≤ η * ‖f x‖ →
      ‖f' xStar (x + s - xStar)‖ ≤ t * ‖f' xStar (x - xStar)‖ := by
  set m := ‖(f' xStar).inverse‖
  set D := |ηBar| + |t| + 3
  -- `ε` is chosen with `θ = ε m` satisfying `θ D ≤ t - ηBar`, hence `θ < 1`
  have hε : 0 < (t - ηBar) / (D * (m + 1)) := div_pos (sub_pos.2 ht) (by positivity)
  set ε := (t - ηBar) / (D * (m + 1))
  have hθ : ε * m * D ≤ t - ηBar := by
    have : ε * (D * (m + 1)) = t - ηBar := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hε.le (by positivity : (0 : ℝ) ≤ D)]
  have hθ1 : ε * m < 1 := by
    have : t - ηBar < D := by linarith [le_abs_self t, neg_abs_le ηBar]
    nlinarith [mul_nonneg hε.le (norm_nonneg (f' xStar).inverse)]
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hd.isLittleO.def hε).and (Metric.tendsto_nhds.1 hf' ε hε))
  refine ⟨δ, hδ, fun x hx s η hη hs ↦ ?_⟩
  obtain ⟨hlin, hder⟩ := hb x hx
  rw [hzero, sub_zero] at hlin
  rw [dist_eq_norm, norm_sub_rev] at hder
  set a := ‖f' xStar (x - xStar)‖
  have ha : ‖x - xStar‖ ≤ m * a := hinv.norm_le_norm_inverse_mul_norm _
  -- the residual is at most `ηBar ‖f x‖ ≤ ηBar a + |ηBar| ε ‖x - x⋆‖`
  have hr : ‖f x + f' x s‖ ≤ ηBar * a + |ηBar| * (ε * ‖x - xStar‖) := by
    have h := (le_abs_self _).trans ((abs_mul ηBar (‖f x‖ - a)).le.trans
      (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hlin) (abs_nonneg ηBar)))
    nlinarith [hs.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg (f x)))]
  have hθx : ‖f' xStar - f' x‖ * m ≤ ε * m := by gcongr
  have he : ε * ‖x - xStar‖ ≤ ε * m * a := by rw [mul_assoc]; gcongr
  have ha0 : 0 ≤ a := norm_nonneg _
  have hθ0 : 0 ≤ ε * m := by positivity
  -- with `θ₀ = ε m`: `(1 - θ₀) ‖A e₊‖ ≤ ηBar a + θ₀ (|ηBar| + 2) a` by the error identity
  have h1 : (1 - ε * m) * ‖f' xStar (x + s - xStar)‖ ≤ ηBar * a + ε * m * (|ηBar| + 2) * a :=
    calc (1 - ε * m) * ‖f' xStar (x + s - xStar)‖
        ≤ (1 - ‖f' xStar - f' x‖ * m) * ‖f' xStar (x + s - xStar)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ‖f x + f' x s‖ + ‖f x - f' xStar (x - xStar)‖ + ‖f' xStar - f' x‖ * m * a :=
          inexactNewton_weighted_error_le hinv x s
      _ ≤ (ηBar * a + |ηBar| * (ε * m * a)) + ε * m * a + ε * m * a :=
          add_le_add (add_le_add (hr.trans (by gcongr)) (hlin.trans he))
            (mul_le_mul_of_nonneg_right hθx ha0)
      _ = ηBar * a + ε * m * (|ηBar| + 2) * a := by ring
  -- and `ηBar + θ₀ (|ηBar| + 2) ≤ (1 - θ₀) t`, since `θ₀ (|ηBar| + 2 + t) ≤ θ₀ D ≤ t - ηBar`
  have hD : ε * m * (|ηBar| + 2 + t) ≤ t - ηBar :=
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) hθ0).trans hθ
  have h2 : ηBar * a + ε * m * (|ηBar| + 2) * a ≤ (1 - ε * m) * (t * a) := by
    rw [← sub_nonneg]
    calc (0 : ℝ) ≤ (t - ηBar - ε * m * (|ηBar| + 2 + t)) * a := mul_nonneg (by linarith) ha0
      _ = _ := by ring
  exact le_of_mul_le_mul_left (h1.trans h2) (sub_pos.2 hθ1)

/-- **Convergence of inexact Newton for any forcing bound below `1` in the weighted norm**
(after Kelley, Theorem 6.1.4, with a derivative continuous at `x⋆`). Let `f` be differentiable
at a zero `x⋆` with derivative `f'(x⋆)`, invertible, let `f'` be continuous at `x⋆`, and let
`ηBar < 1` and `ηBar < t`. There is `δ > 0` such that every inexact Newton sequence with forcing
terms `η_k ≤ ηBar` starting in `B(x⋆, δ)` contracts its weighted error by `t` at every step,
`‖f'(x⋆)(x_{k+1} - x⋆)‖ ≤ t ‖f'(x⋆)(x_k - x⋆)‖`, and converges to `x⋆`. -/
theorem inexactNewton_weighted {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    (hd : HasFDerivAt f (f' xStar) xStar) (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0)
    (hinv : (f' xStar).IsInvertible) {ηBar t : ℝ} (ht : ηBar < t) (hη1 : ηBar < 1) :
    ∃ δ > 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → IsInexactNewtonSeq f f' η x →
      (∀ k, ‖f' xStar (x (k + 1) - xStar)‖ ≤ t * ‖f' xStar (x k - xStar)‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  -- contract by `t' = min t ((ηBar + 1) / 2) < 1`
  obtain ⟨δ', hδ', hstep⟩ := inexactNewton_weighted_step_le hd hf' hzero hinv
    (lt_min ht (by linarith) : ηBar < min t ((ηBar + 1) / 2))
  -- the weighted ball of radius `ρ` lies in `B(x⋆, δ')`, and contains `B(x⋆, δ)`
  obtain ⟨ρ, hρ, hmρ⟩ := exists_pos_mul_lt hδ' ‖(f' xStar).inverse‖
  obtain ⟨δ, hδ, hAδ⟩ := exists_pos_mul_lt hρ ‖f' xStar‖
  refine ⟨δ, hδ, fun η x hx₀ hη hx ↦ ?_⟩
  have hw (k : ℕ) (hk : ‖f' xStar (x k - xStar)‖ < ρ) : ‖f' xStar (x (k + 1) - xStar)‖ ≤
      min t ((ηBar + 1) / 2) * ‖f' xStar (x k - xStar)‖ := by
    have hxk : x k ∈ ball xStar δ' := mem_ball_iff_norm.2 <|
      (hinv.norm_le_norm_inverse_mul_norm _).trans_lt ((mul_le_mul_of_nonneg_left hk.le
        (norm_nonneg _)).trans_lt hmρ)
    have h := hstep (x k) hxk _ (η k) (hη k) (hx k)
    rwa [add_sub_cancel] at h
  have h0 : ‖f' xStar (x 0 - xStar)‖ < ρ := ((f' xStar).le_opNorm _).trans_lt <|
    (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hx₀).le (norm_nonneg _)).trans_lt hAδ
  obtain ⟨hlt, htend⟩ := forall_lt_and_tendsto_zero_of_le_mul
    (u := fun k ↦ ‖f' xStar (x k - xStar)‖) ((min_le_right _ _).trans_lt (by linarith))
    (fun _ ↦ norm_nonneg _) h0 hw
  refine ⟨fun k ↦ (hw k (hlt k)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (norm_nonneg _)), tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ hinv.norm_le_norm_inverse_mul_norm _) ?_)⟩
  simpa using htend.const_mul ‖(f' xStar).inverse‖

/-- **The inexact Newton step under a Lipschitz derivative with forcing terms `O(‖f x‖)`.** Let
`f` have derivative `f' x` on a ball about `x⋆`, with `‖f'(x) - f'(x⋆)‖ ≤ γ ‖x - x⋆‖` there
(a Lipschitz bound at `x⋆` only), `f(x⋆) = 0` and
`f'(x⋆)` invertible, and let `c` be real. There are `δ > 0` and `K ≥ 0` with
`‖x + s - x⋆‖ ≤ K ‖x - x⋆‖²` whenever `x ∈ B(x⋆, δ)`, `η ≤ c ‖f x‖` and
`‖f x + f'(x) s‖ ≤ η ‖f x‖`. -/
theorem inexactNewton_quadratic_step_le {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    {κ γ c : ℝ} (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖)
    (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ), η ≤ c * ‖f x‖ →
      ‖f x + f' x s‖ ≤ η * ‖f x‖ → ‖x + s - xStar‖ ≤ K * ‖x - xStar‖ ^ 2 := by
  set m := ‖(f' xStar).inverse‖
  set A := ‖f' xStar‖
  refine ⟨min κ (1 / (2 * (|γ| * (m + 1)) + 1)), by positivity,
    2 * m * (max c 0 * (A + 1) ^ 2 + |γ| + |γ| * m * A), by positivity,
    fun x hx s η hη hs ↦ ?_⟩
  set e := ‖x - xStar‖
  have hxκ : x ∈ ball xStar κ := ball_subset_ball (min_le_left _ _) hx
  have he : e * (2 * (|γ| * (m + 1)) + 1) < 1 :=
    (lt_div_iff₀ (by positivity)).1 ((mem_ball_iff_norm.1 hx).trans_le (min_le_right _ _))
  have he0 : 0 ≤ e := norm_nonneg _
  -- the quadratic mean value inequality and the Lipschitz bound at `x⋆`
  have hlin : ‖f x - f' xStar (x - xStar)‖ ≤ |γ| * e ^ 2 := by
    have h := (convex_ball xStar κ).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
      (L := |γ|) (fun y hy ↦ (hf y hy).hasFDerivWithinAt) (fun y hy ↦ (hLip y hy).trans
        (by gcongr; exact le_abs_self γ)) (mem_ball_self hκ) hxκ
    rw [hzero, sub_zero, sub_self, norm_zero, zero_add] at h
    nlinarith [abs_nonneg γ]
  have hder : ‖f' xStar - f' x‖ ≤ |γ| * e := by
    rw [norm_sub_rev]
    exact (hLip x hxκ).trans (by gcongr; exact le_abs_self γ)
  have hAe : ‖f' xStar (x - xStar)‖ ≤ A * e := (f' xStar).le_opNorm _
  -- `‖f x‖ ≤ (A + 1) e` and the residual is at most `max c 0 ‖f x‖² ≤ max c 0 (A + 1)² e²`
  have hfx : ‖f x‖ ≤ (A + 1) * e := by
    have := norm_le_norm_add_norm_sub' (f x) (f' xStar (x - xStar))
    nlinarith [abs_nonneg γ, mul_nonneg (norm_nonneg (f' xStar).inverse) (abs_nonneg γ)]
  have hr : ‖f x + f' x s‖ ≤ max c 0 * (A + 1) ^ 2 * e ^ 2 := by
    have hη' : η ≤ max c 0 * ‖f x‖ :=
      hη.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have := mul_le_mul hfx hfx (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hη' (norm_nonneg (f x)), le_max_right c 0]
  have hθ : ‖f' xStar - f' x‖ * m ≤ 2⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_right hder (norm_nonneg (f' xStar).inverse), abs_nonneg γ]
  have hθa : ‖f' xStar - f' x‖ * m * ‖f' xStar (x - xStar)‖ ≤ |γ| * e * m * (A * e) := by gcongr
  -- with `θ ≤ 1/2`, the error identity gives `‖A e₊‖ / 2 ≤ (1 - θ) ‖A e₊‖ = O(e²)`
  have hw : 2⁻¹ * ‖f' xStar (x + s - xStar)‖ ≤
      (max c 0 * (A + 1) ^ 2 + |γ| + |γ| * m * A) * e ^ 2 :=
    calc 2⁻¹ * ‖f' xStar (x + s - xStar)‖
        ≤ (1 - ‖f' xStar - f' x‖ * m) * ‖f' xStar (x + s - xStar)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ‖f x + f' x s‖ + ‖f x - f' xStar (x - xStar)‖ +
            ‖f' xStar - f' x‖ * m * ‖f' xStar (x - xStar)‖ :=
          inexactNewton_weighted_error_le hinv x s
      _ ≤ max c 0 * (A + 1) ^ 2 * e ^ 2 + |γ| * e ^ 2 + |γ| * e * m * (A * e) :=
          add_le_add (add_le_add hr hlin) hθa
      _ = (max c 0 * (A + 1) ^ 2 + |γ| + |γ| * m * A) * e ^ 2 := by ring
  calc ‖x + s - xStar‖ ≤ m * ‖f' xStar (x + s - xStar)‖ := hinv.norm_le_norm_inverse_mul_norm _
    _ ≤ m * (2 * (max c 0 * (A + 1) ^ 2 + |γ| + |γ| * m * A) * e ^ 2) := by gcongr; linarith
    _ = _ := by ring

/-- **Local quadratic convergence of inexact Newton** (Nocedal–Wright, Theorem 11.3(iii); Kelley,
Theorem 6.1.2). Let `f` have derivative `f' x` on a ball about `x⋆`, with
`‖f'(x) - f'(x⋆)‖ ≤ γ ‖x - x⋆‖` there, `f(x⋆) = 0` and `f'(x⋆)` invertible, and let `c` be real.
There are `δ > 0` and `K ≥ 0` such that
every inexact Newton sequence starting in `B(x⋆, δ)` whose forcing terms satisfy
`η_k ≤ c ‖f(x_k)‖` has `‖x_{k+1} - x⋆‖ ≤ K ‖x_k - x⋆‖²` for every `k` and converges to `x⋆`. -/
theorem inexactNewton_quadratic {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ γ c : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖)
    (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ c * ‖f (x k)‖) → IsInexactNewtonSeq f f' η x →
      (∀ k, ‖x (k + 1) - xStar‖ ≤ K * ‖x k - xStar‖ ^ 2) ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨δ₁, hδ₁, K, hK, hstep⟩ := inexactNewton_quadratic_step_le (c := c) hκ hf hLip hzero hinv
  refine ⟨min δ₁ (1 / (2 * K + 1)), by positivity, K, hK, fun η x hx₀ hη hx ↦ ?_⟩
  -- from a point of the ball, a step squares the error and at least halves it
  have hk (k : ℕ) (hk : ‖x k - xStar‖ < min δ₁ (1 / (2 * K + 1))) :
      ‖x (k + 1) - xStar‖ ≤ K * ‖x k - xStar‖ ^ 2 ∧ ‖x (k + 1) - xStar‖ ≤ 2⁻¹ * ‖x k - xStar‖ := by
    have h := hstep (x k) (mem_ball_iff_norm.2 (hk.trans_le (min_le_left _ _))) _ (η k) (hη k)
      (hx k)
    rw [add_sub_cancel] at h
    refine ⟨h, h.trans ?_⟩
    have := (lt_div_iff₀ (by positivity)).1 (hk.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg (x k - xStar)]
  obtain ⟨hlt, htend⟩ := forall_lt_and_tendsto_zero_of_le_mul (u := fun k ↦ ‖x k - xStar‖)
    (by norm_num) (fun _ ↦ norm_nonneg _) (mem_ball_iff_norm.1 hx₀) fun k h ↦ (hk k h).2
  exact ⟨fun k ↦ (hk k (hlt k)).1, tendsto_iff_norm_sub_tendsto_zero.2 htend⟩

variable [CompleteSpace E]

/-- Near a zero `x⋆` with `f'(x⋆)` invertible and `f'` continuous at `x⋆`, the derivative is
invertible with inverse bounded by `M`, `‖f x‖ ≤ L ‖x - x⋆‖`, and the linearization error
`f x - f'(x)(x - x⋆)` is at most `ε ‖x - x⋆‖`, for any `ε > 0`. -/
private theorem eventually_inexactNewton_bounds {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    {κ : ℝ} (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ M > 0, ∃ L ≥ 0, ∀ ε > 0, ∀ᶠ x in 𝓝 xStar, (f' x).IsInvertible ∧ ‖(f' x).inverse‖ ≤ M ∧
      ‖f x‖ ≤ L * ‖x - xStar‖ ∧ ‖f x - f' x (x - xStar)‖ ≤ ε * ‖x - xStar‖ := by
  have hd : HasFDerivAt f (f' xStar) xStar := hf xStar (mem_ball_self hκ)
  have hcont : ContinuousAt (fun x ↦ (f' x).inverse) xStar :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hf'
  refine ⟨‖(f' xStar).inverse‖ + 1, by positivity, ‖f' xStar‖ + 1, by positivity,
    fun ε hε ↦ ?_⟩
  -- the linearization error `f x - f'(x)(x - x⋆)` is `o(x - x⋆)`
  have hlin : (fun x ↦ (f' x - f' xStar) (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hf' c hc] with x hx
    rw [dist_eq_norm] at hx
    exact ((f' x - f' xStar).le_opNorm _).trans (by gcongr)
  have hr : (fun x ↦ f x - f' x (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) :=
    (hd.isLittleO.sub hlin).congr_left fun x ↦ by
      simp only [hzero, sub_apply, sub_zero]
      abel
  filter_upwards [hf'.eventually hinv.eventually_nhds,
    hcont.norm.eventually_le_const (lt_add_one _), hd.isLittleO.def one_pos, hr.def hε]
    with x hx hxM hxf hxr
  refine ⟨hx, hxM, ?_, hxr⟩
  calc ‖f x‖ = ‖(f x - f xStar - f' xStar (x - xStar)) + f' xStar (x - xStar)‖ := by
        rw [hzero, sub_zero, sub_add_cancel]
    _ ≤ 1 * ‖x - xStar‖ + ‖f' xStar‖ * ‖x - xStar‖ :=
        norm_add_le_of_le hxf ((f' xStar).le_opNorm _)
    _ = (‖f' xStar‖ + 1) * ‖x - xStar‖ := by ring

/-- **The inexact Newton step near a nondegenerate zero.** Let `f` have derivative `f' x` on a
ball about `x⋆`, with `f'` continuous at `x⋆`, `f(x⋆) = 0` and `f'(x⋆)` invertible. There is
`C ≥ 0` such that for every `ε > 0` there is `δ > 0` with
`‖x + s - x⋆‖ ≤ (C max η 0 + ε) ‖x - x⋆‖` whenever `x ∈ B(x⋆, δ)` and
`‖f x + f'(x) s‖ ≤ η ‖f x‖`. -/
theorem inexactNewton_step_le {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ C ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ),
      ‖f x + f' x s‖ ≤ η * ‖f x‖ → ‖x + s - xStar‖ ≤ (C * max η 0 + ε) * ‖x - xStar‖ := by
  obtain ⟨M, hM, L, hL, hev⟩ := eventually_inexactNewton_bounds hκ hf hf' hzero hinv
  refine ⟨M * L, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev (ε / M) (by positivity))
  refine ⟨δ, hδ, fun x hx s η hs ↦ ?_⟩
  obtain ⟨hinvx, hxM, hxf, hxr⟩ := hball x hx
  have hη := hs.trans (mul_le_mul_of_nonneg_right (le_max_left η 0) (norm_nonneg (f x)))
  calc ‖x + s - xStar‖ ≤ ‖(f' x).inverse‖ * (‖f x + f' x s‖ + ‖f x - f' x (x - xStar)‖) :=
        (hinvx.norm_le_norm_inverse_mul_norm _).trans
          (mul_le_mul_of_nonneg_left (AddMonoidHomClass.norm_apply_add_sub_le _ _ _ _ _)
            (norm_nonneg _))
    _ ≤ M * (max η 0 * (L * ‖x - xStar‖) + ε / M * ‖x - xStar‖) := by
        gcongr
        exact hη.trans (mul_le_mul_of_nonneg_left hxf (le_max_right _ _))
    _ = (M * L * max η 0 + ε) * ‖x - xStar‖ := by
        field_simp

/-- **The one-step estimate of inexact Newton** (Kelley, Theorem 6.1.1). Let `f` have derivative
`f' x` on a ball about `x⋆`, with `f'` Lipschitz there, `f(x⋆) = 0` and `f'(x⋆)` invertible.
There are `δ > 0` and `K` with `‖x + s - x⋆‖ ≤ K (‖x - x⋆‖ + η) ‖x - x⋆‖` whenever
`x ∈ B(x⋆, δ)` and `‖f x + f'(x) s‖ ≤ η ‖f x‖`. -/
theorem inexactNewton_one_step {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ γ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ∀ y ∈ ball xStar κ, ‖f' x - f' y‖ ≤ γ * ‖x - y‖)
    (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ δ > 0, ∃ K, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ), ‖f x + f' x s‖ ≤ η * ‖f x‖ →
      ‖x + s - xStar‖ ≤ K * (‖x - xStar‖ + η) * ‖x - xStar‖ := by
  -- a Lipschitz derivative is continuous at `x⋆`
  have hf' : ContinuousAt f' xStar := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using (tendsto_norm_sub_self xStar).const_mul γ))
    filter_upwards [ball_mem_nhds xStar hκ] with x hx
    exact hLip x hx xStar (mem_ball_self hκ)
  obtain ⟨M, hM, L, hL, hev⟩ := eventually_inexactNewton_bounds hκ hf hf' hzero hinv
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev 1 one_pos)
  refine ⟨min (min δ₁ κ) (1 / (M * |γ| + 1)), by positivity, M * (L + |γ|), fun x hx s η hs ↦ ?_⟩
  have hx₁ : x ∈ ball xStar δ₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hxκ : x ∈ ball xStar κ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hxs : ‖x - xStar‖ < 1 / (M * |γ| + 1) :=
    (mem_ball_iff_norm.1 hx).trans_le (min_le_right _ _)
  obtain ⟨hinvx, hxM, hxf, -⟩ := hball x hx₁
  -- the quadratic mean value inequality bounds the linearization error by `|γ| ‖e‖²`
  have hr : ‖f x - f' x (x - xStar)‖ ≤ |γ| * ‖x - xStar‖ ^ 2 := by
    have h := (convex_ball xStar κ).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le (z := x)
      (fun y hy ↦ (hf y hy).hasFDerivWithinAt) (fun y hy ↦ (hLip y hy x hxκ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self γ) (norm_nonneg _))) (mem_ball_self hκ) hxκ
    rw [hzero, sub_zero, sub_self, norm_zero, add_zero, norm_sub_rev xStar x] at h
    nlinarith [abs_nonneg γ, norm_nonneg (x - xStar)]
  -- `‖x₊ - x⋆‖ ≤ M (‖f x + f'(x) s‖ + |γ| ‖e‖²)`, and the same with `s = 0`
  have key (t : E) : ‖x + t - xStar‖ ≤ M * (‖f x + f' x t‖ + |γ| * ‖x - xStar‖ ^ 2) :=
    (hinvx.norm_le_norm_inverse_mul_norm _).trans
      (by gcongr; exact (AddMonoidHomClass.norm_apply_add_sub_le _ (f x) _ _ _).trans (by gcongr))
  rcases le_or_gt 0 η with hη | hη
  · calc ‖x + s - xStar‖ ≤ M * (η * (L * ‖x - xStar‖) + |γ| * ‖x - xStar‖ ^ 2) :=
          (key s).trans (by gcongr; exact hs.trans (mul_le_mul_of_nonneg_left hxf hη))
      _ ≤ M * (L + |γ|) * (‖x - xStar‖ + η) * ‖x - xStar‖ := by
          have := norm_nonneg (x - xStar)
          have := abs_nonneg γ
          nlinarith [mul_nonneg (mul_nonneg hM.le hη) this, mul_nonneg hM.le hL]
  -- a negative forcing term forces `f x = 0`, hence `x = x⋆`, and a zero step
  have hfx : f x = 0 := by
    by_contra h
    exact (norm_nonneg _).not_gt
      (hs.trans_lt (mul_neg_of_neg_of_pos hη (norm_pos_iff.2 h)))
  have he : ‖x - xStar‖ ≤ M * |γ| * ‖x - xStar‖ ^ 2 := by
    simpa [hfx, mul_assoc] using key 0
  have he0 : x - xStar = 0 := by
    by_contra h
    have hpos := norm_pos_iff.2 h
    have : M * |γ| * ‖x - xStar‖ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hxs
      nlinarith [abs_nonneg γ]
    nlinarith
  have hres : ‖f x + f' x s‖ ≤ 0 := by simpa [hfx] using hs
  have h0 := key s
  rw [he0, norm_zero] at h0 ⊢
  nlinarith [norm_nonneg (f x + f' x s)]

/-- **Local linear convergence of inexact Newton** (Nocedal–Wright, Theorem 11.3(i); Kelley,
Theorem 6.1.2). Let `f` have derivative `f' x` on a ball about `x⋆`, with `f'` continuous at `x⋆`,
`f(x⋆) = 0` and `f'(x⋆)` invertible. There are `ηBar > 0`, `δ > 0` and `q < 1` such that every
inexact Newton sequence with forcing terms `η_k ≤ ηBar` starting in `B(x⋆, δ)` stays there,
contracts its error by `q` at every step, and converges to `x⋆`. -/
theorem inexactNewton_linear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ ηBar > 0, ∃ δ > 0, ∃ q < 1, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → IsInexactNewtonSeq f f' η x →
      (∀ k, x k ∈ ball xStar δ ∧ ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, hC, hstep⟩ := inexactNewton_step_le hκ hf hf' hzero hinv
  obtain ⟨δ, hδ, hball⟩ := hstep 4⁻¹ (by norm_num)
  refine ⟨(4 * (C + 1))⁻¹, by positivity, δ, hδ, 2⁻¹, by norm_num, fun η x hx₀ hη hx ↦ ?_⟩
  -- from a point of the ball, a step halves the error
  have hhalf (k : ℕ) (hk : ‖x k - xStar‖ < δ) : ‖x (k + 1) - xStar‖ ≤ 2⁻¹ * ‖x k - xStar‖ := by
    have hηk : C * max (η k) 0 ≤ C * (4 * (C + 1))⁻¹ :=
      mul_le_mul_of_nonneg_left (max_le (hη k) (by positivity)) hC
    have hC4 : C * (4 * (C + 1))⁻¹ ≤ 4⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h := hball (x k) (mem_ball_iff_norm.2 hk) _ (η k) (hx k)
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨hlt, htend⟩ := forall_lt_and_tendsto_zero_of_le_mul (u := fun k ↦ ‖x k - xStar‖)
    (by norm_num) (fun _ ↦ norm_nonneg _) (mem_ball_iff_norm.1 hx₀) hhalf
  exact ⟨fun k ↦ ⟨mem_ball_iff_norm.2 (hlt k), hhalf k (hlt k)⟩,
    tendsto_iff_norm_sub_tendsto_zero.2 htend⟩

/-- **Local superlinear convergence of inexact Newton** (Nocedal–Wright, Theorem 11.3(ii);
Kelley, Theorem 6.1.2). Under the hypotheses of `TauCeti.inexactNewton_linear` there are
`ηBar > 0` and `δ > 0` such that every inexact Newton sequence starting in `B(x⋆, δ)` whose forcing
terms are bounded by `ηBar` and tend to `0` converges to `x⋆` superlinearly:
`x_{k+1} - x⋆ = o(x_k - x⋆)`. -/
theorem inexactNewton_superlinear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ ηBar > 0, ∃ δ > 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → Tendsto η atTop (𝓝 0) → IsInexactNewtonSeq f f' η x →
      Tendsto x atTop (𝓝 xStar) ∧
      (fun k ↦ x (k + 1) - xStar) =o[atTop] (fun k ↦ x k - xStar) := by
  obtain ⟨ηBar, hηBar, δ, hδ, _q, -, hlin⟩ := inexactNewton_linear hκ hf hf' hzero hinv
  obtain ⟨C, -, hstep⟩ := inexactNewton_step_le hκ hf hf' hzero hinv
  refine ⟨ηBar, hηBar, δ, hδ, fun η x hx₀ hη hηt hx ↦ ?_⟩
  have htend := (hlin η x hx₀ hη hx).2
  refine ⟨htend, isLittleO_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ', hδ', hball⟩ := hstep (ε / 2) (by positivity)
  -- eventually the iterates lie in `B(x⋆, δ')` and `C max η_k 0 ≤ ε / 2`
  have hηt' : Tendsto (fun k ↦ C * max (η k) 0) atTop (𝓝 0) := by
    simpa using (hηt.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul C
  filter_upwards [htend (ball_mem_nhds xStar hδ'), hηt' (Iic_mem_nhds (half_pos hε))]
    with k hk hηk
  have h := hball (x k) hk _ (η k) (hx k)
  rw [add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Set.mem_Iic.1 hηk]) (norm_nonneg _))

end TauCeti
