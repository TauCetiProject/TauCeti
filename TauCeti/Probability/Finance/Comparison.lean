/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import TauCeti.Probability.Finance.LogSpot

/-!
# Comparison and uniqueness for the pricing equation

For a stock with local volatility `σ(s, t)` and a bond with short rate `r(t)`, the price `C(s, t)`
of a claim on the stock, as a function of the spot `s > 0` and calendar time `t ∈ [t₀, T]`, solves
the pricing equation

`C_t + σ² s² / 2 C_ss + r (s C_s - C) = 0`,

with the payoff as terminal value at `t = T`. This file proves the comparison principle for the
more general backward operator

`L C = C_t + σ² s² / 2 C_ss + β s C_s + c C`

with coefficients `σ(s, t)`, `β(s, t)` and `c(s, t)`, in the class of functions of **two-ended
polynomial growth** in the spot, `|C(s, t)| ≤ A (s ^ p + s ^ (-p))`: if `C₁` and `C₂` are classical
solutions, `C₁ - C₂ ≤ A (s ^ p + s ^ (-p))`, `L C₂ ≤ L C₁` and `C₁(·, T) ≤ C₂(·, T)`, then
`C₁ ≤ C₂` (`TauCeti.Finance.le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg`). The growth
class allows a power blow-up at zero spot as well as at infinity, so no boundary condition at
`s = 0` is imposed; it contains the prices of linear growth together with derivatives of them such
as the gamma `C_ss`, which may grow like `1 / s` at zero spot. The minimum principle
(`TauCeti.Finance.nonneg_of_pde_nonpos_of_terminal_nonneg`) and uniqueness for the terminal value
problem (`TauCeti.Finance.eq_of_pde_eq_of_terminal_eq_of_abs_sub_le_rpow_add_rpow_neg`) follow.

For the pricing operator, `β = r` and `c = -r`. In the class of prices of **linear growth**,
`C₁ - C₂ ≤ A (1 + s)`, this gives the comparison principle for the pricing equation
(`TauCeti.Finance.le_of_pde_le_of_terminal_le`), and a classical solution of the pricing equation
with `|C(s, t)| ≤ A (1 + s)` is determined by its terminal value
(`TauCeti.Finance.eq_of_pde_eq_of_terminal_eq`). Calls, puts and the stock itself have linear
growth, so this is the uniqueness class in which prices of such claims are characterised by their
payoffs.

The coefficients need only satisfy `σ² ≤ Λ`, `|β| ≤ B` and the one-sided bound `c ≤ γ` on
`(t₀, T)`: no regularity, no positive lower bound on `σ` (the equation may degenerate) and no sign
of `β` is assumed. The solutions are required to be continuous on `s > 0`, `t₀ ≤ t ≤ T`, twice
continuously differentiable in `s` and differentiable in `t` for `t₀ < t < T`; nothing is required
at `s = 0`.

## The argument

The equation degenerates at `s = 0` and its coefficients grow with `s`. In the log-spot variable
`y = log s` it becomes `U_t + a U_yy + (β - a) U_y + c U = 0` with `a = σ² / 2`, and the growth
class becomes the class of `U` with `U / cosh (p y)` bounded above, since
`s ^ p + s ^ (-p) = 2 cosh (p y)`.
The logarithmic derivative `p tanh (p y)` of the weight is bounded, so dividing by it gives, for
`w = U / cosh (p y)`, the equation

`w_t + a w_yy + (β - a + 2 a p tanh (p y)) w_y + (c + (β - a) p tanh (p y) + a p²) w = 0`
(`TauCeti.Finance.pde_comp_exp_div_cosh`),

an equation on the whole line with bounded coefficients. Reversing time via `τ = T - t` turns this
terminal-value problem on `[t₀, T]` into an initial-value problem on `[0, T - t₀]`, to which the
comparison principle for solutions on the whole line with difference bounded above applies
(`TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial`).

## Main declarations

* `TauCeti.Finance.le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg`: the comparison
  principle for `L` in the two-ended polynomial growth class on `[t₀, T]`.
* `TauCeti.Finance.nonneg_of_pde_nonpos_of_terminal_nonneg`: the minimum principle in that class.
* `TauCeti.Finance.eq_of_pde_eq_of_terminal_eq_of_abs_sub_le_rpow_add_rpow_neg`: uniqueness in that
  class.
* `TauCeti.Finance.le_of_pde_le_of_terminal_le`: the comparison principle for the pricing equation
  in the linear-growth class on `[t₀, T]`.
* `TauCeti.Finance.eq_of_pde_eq_of_terminal_eq`: uniqueness of classical solutions of linear growth
  with given terminal value on `[t₀, T]`.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 2,
  Section 4.
* P. Wilmott, S. Howison, J. Dewynne, *The Mathematics of Financial Derivatives*, Cambridge
  University Press, 1995, §5.4.
-/

public section

open Real Filter Topology Set

namespace TauCeti.Finance

variable {σ β c : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {C₁ C₂ u : ℝ → ℝ → ℝ} {t₀ T Λ B R γ A p : ℝ}

/-- In weighted log-spot coordinates and reversed time, `C(e^y, T - τ) / cosh (p y)` is
continuous on `0 ≤ τ ≤ T - t₀`. -/
private theorem continuousOn_reversed_div_cosh {C : ℝ → ℝ → ℝ}
    (hC : ContinuousOn (Function.uncurry C) (Ioi 0 ×ˢ Icc t₀ T)) :
    ContinuousOn (Function.uncurry fun τ y ↦ C (exp y) (T - τ) / cosh (p * y))
      (Icc 0 (T - t₀) ×ˢ univ) := by
  refine ContinuousOn.div ?_ (by fun_prop) fun q _ ↦ (cosh_pos _).ne'
  refine hC.comp (f := fun q : ℝ × ℝ ↦ (exp q.2, T - q.1)) (by fun_prop) fun q hq ↦ ?_
  exact ⟨exp_pos q.2, by linarith [hq.1.2], by linarith [hq.1.1]⟩

/-- In weighted log-spot coordinates and reversed time, `C(e^y, T - τ) / cosh (p y)` is `C²` in
`y`. -/
private theorem contDiffAt_reversed_div_cosh {C : ℝ → ℝ → ℝ}
    (hcd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C x t) s)
    {τ : ℝ} (hτ : T - τ ∈ Ioo t₀ T) (y : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ C (exp y) (T - τ) / cosh (p * y)) y :=
  ((hcd (exp_pos y) hτ).comp y contDiff_exp.contDiffAt).div
    (contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt (cosh_pos _).ne'

/-- In weighted log-spot coordinates and reversed time, `C(e^y, T - τ) / cosh (p y)` is
differentiable in `τ`. -/
private theorem differentiableAt_reversed_div_cosh {C : ℝ → ℝ → ℝ}
    (hdiff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C s u) t)
    {τ : ℝ} (hτ : T - τ ∈ Ioo t₀ T) (y : ℝ) :
    DifferentiableAt ℝ (fun τ' ↦ C (exp y) (T - τ') / cosh (p * y)) τ :=
  ((hdiff (exp_pos y) hτ).comp τ
    ((differentiableAt_const T).sub differentiableAt_id)).div_const _

/-- The growth class `|C(s, t)| ≤ A (s ^ p + s ^ (-p))` in log-spot coordinates: the weight
`s ^ p + s ^ (-p)` at `s = e^y` is `2 cosh (p y)`. -/
private theorem exp_rpow_add_exp_rpow_neg (p y : ℝ) :
    exp y ^ p + exp y ^ (-p) = 2 * cosh (p * y) := by
  rw [← exp_mul, ← exp_mul, cosh_eq]
  ring_nf

/-- The first-order coefficient `β - a + 2 a p tanh (p y)`, `a = σ² / 2`, in weighted log-spot
coordinates is bounded. -/
private theorem abs_sub_add_mul_tanh_le {σ₂ b Λ B : ℝ} (h₀ : 0 ≤ σ₂) (hσ : σ₂ ≤ Λ) (hb : |b| ≤ B)
    (p y : ℝ) : |b - σ₂ / 2 + σ₂ * p * tanh (p * y)| ≤ B + Λ / 2 + Λ * |p| := by
  have h : |σ₂ * p * tanh (p * y)| ≤ Λ * |p| := by
    rw [mul_assoc, abs_mul, abs_of_nonneg h₀, abs_mul]
    exact mul_le_mul hσ (mul_le_of_le_one_right (abs_nonneg p) (abs_tanh_lt_one _).le)
      (by positivity) (h₀.trans hσ)
  calc _ ≤ |b| + σ₂ / 2 + |σ₂ * p * tanh (p * y)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
        rw [abs_of_nonneg (by positivity : 0 ≤ σ₂ / 2)]
    _ ≤ B + Λ / 2 + Λ * |p| := by linarith

/-- The zeroth-order coefficient `c + (β - a) p tanh (p y) + a p²`, `a = σ² / 2`, in weighted
log-spot coordinates is bounded above. -/
private theorem add_mul_tanh_add_mul_sq_le {σ₂ b c Λ B γ : ℝ} (h₀ : 0 ≤ σ₂) (hσ : σ₂ ≤ Λ)
    (hb : |b| ≤ B) (hc : c ≤ γ) (p y : ℝ) :
    c + (b - σ₂ / 2) * p * tanh (p * y) + σ₂ / 2 * p ^ 2 ≤
      γ + (B + Λ / 2) * |p| + Λ / 2 * p ^ 2 := by
  have h : (b - σ₂ / 2) * p * tanh (p * y) ≤ (B + Λ / 2) * |p| := by
    rw [mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add hb ?_))
      (mul_le_of_le_one_right (abs_nonneg p) (abs_tanh_lt_one _).le) (by positivity)
      ((abs_nonneg b).trans hb |>.trans (by linarith))
    rw [abs_of_nonneg (by positivity)]
    linarith
  nlinarith [sq_nonneg p]

private theorem pde_reversed_div_cosh_le
    (hcd₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₁ x t) s)
    (hcd₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₂ x t) s)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      deriv (fun u ↦ C₂ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₂ x t) s +
          β s t * s * deriv (fun x ↦ C₂ x t) s + c s t * C₂ s t ≤
        deriv (fun u ↦ C₁ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₁ x t) s +
          β s t * s * deriv (fun x ↦ C₁ x t) s + c s t * C₁ s t)
    {τ : ℝ} (hτ : T - τ ∈ Ioo t₀ T) (y : ℝ) :
    deriv (fun t ↦ C₁ (exp y) (T - t) / cosh (p * y)) τ -
        (σ (exp y) (T - τ) ^ 2 / 2 *
          deriv (deriv fun z ↦ C₁ (exp z) (T - τ) / cosh (p * z)) y +
          (β (exp y) (T - τ) - σ (exp y) (T - τ) ^ 2 / 2 +
              σ (exp y) (T - τ) ^ 2 * p * tanh (p * y)) *
            deriv (fun z ↦ C₁ (exp z) (T - τ) / cosh (p * z)) y +
          (c (exp y) (T - τ) + (β (exp y) (T - τ) - σ (exp y) (T - τ) ^ 2 / 2) * p *
              tanh (p * y) + σ (exp y) (T - τ) ^ 2 / 2 * p ^ 2) *
            (C₁ (exp y) (T - τ) / cosh (p * y))) ≤
      deriv (fun t ↦ C₂ (exp y) (T - t) / cosh (p * y)) τ -
        (σ (exp y) (T - τ) ^ 2 / 2 *
          deriv (deriv fun z ↦ C₂ (exp z) (T - τ) / cosh (p * z)) y +
          (β (exp y) (T - τ) - σ (exp y) (T - τ) ^ 2 / 2 +
              σ (exp y) (T - τ) ^ 2 * p * tanh (p * y)) *
            deriv (fun z ↦ C₂ (exp z) (T - τ) / cosh (p * z)) y +
          (c (exp y) (T - τ) + (β (exp y) (T - τ) - σ (exp y) (T - τ) ^ 2 / 2) * p *
              tanh (p * y) + σ (exp y) (T - τ) ^ 2 / 2 * p ^ 2) *
            (C₂ (exp y) (T - τ) / cosh (p * y))) := by
  rw [deriv_comp_const_sub (f := fun t ↦ C₁ (exp y) t / cosh (p * y)),
    deriv_comp_const_sub (f := fun t ↦ C₂ (exp y) t / cosh (p * y))]
  have hc₁ := hcd₁ (exp_pos y) hτ
  have h₁ := pde_comp_exp_div_cosh (σ (exp y) (T - τ)) (β (exp y) (T - τ)) (c (exp y) (T - τ))
    p (hc₁.eventually_differentiableAt (by norm_num)) hc₁.differentiableAt_deriv_two
  have hc₂ := hcd₂ (exp_pos y) hτ
  have h₂ := pde_comp_exp_div_cosh (σ (exp y) (T - τ)) (β (exp y) (T - τ)) (c (exp y) (T - τ))
    p (hc₂.eventually_differentiableAt (by norm_num)) hc₂.differentiableAt_deriv_two
  have h := div_le_div_of_nonneg_right (hpde (exp_pos y) hτ) (cosh_pos (p * y)).le
  rw [deriv_div_const] at h₁ h₂ ⊢
  rw [deriv_div_const]
  linear_combination h + h₂ - h₁

/-- **The comparison principle for backward equations of pricing type, with two-ended polynomial
growth.** Consider the operator `L C = C_t + σ² s² / 2 C_ss + β s C_s + c C` for spot `s > 0`, with
coefficients `σ(s, t)`, `β(s, t)` and `c(s, t)` satisfying `σ² ≤ Λ`, `|β| ≤ B` and `c ≤ γ` for
`t₀ < t < T`. Let `C₁` and `C₂` be continuous on `s > 0`, `t₀ ≤ t ≤ T`, twice continuously
differentiable in the spot and differentiable in time for `s > 0`, `t₀ < t < T`, with
`C₁ - C₂ ≤ A (s ^ p + s ^ (-p))`. If `L C₂ ≤ L C₁` for `t₀ < t < T` and `C₁(s, T) ≤ C₂(s, T)` for
every spot `s > 0`, then `C₁ ≤ C₂` for `s > 0` and `t₀ ≤ t ≤ T`.

The growth class allows polynomial growth both as `s → ∞` and as `s → 0⁺`, and no boundary
condition at zero spot is imposed. -/
theorem le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg
    (hσ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ s t ^ 2 ≤ Λ)
    (hβ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → |β s t| ≤ B)
    (hc : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → c s t ≤ γ)
    (hC₁ : ContinuousOn (Function.uncurry C₁) (Ioi 0 ×ˢ Icc t₀ T))
    (hC₂ : ContinuousOn (Function.uncurry C₂) (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      C₁ s t - C₂ s t ≤ A * (s ^ p + s ^ (-p)))
    (hcd₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₁ x t) s)
    (hcd₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₂ x t) s)
    (hdiff₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₁ s u) t)
    (hdiff₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₂ s u) t)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      deriv (fun u ↦ C₂ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₂ x t) s +
          β s t * s * deriv (fun x ↦ C₂ x t) s + c s t * C₂ s t ≤
        deriv (fun u ↦ C₁ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₁ x t) s +
          β s t * s * deriv (fun x ↦ C₁ x t) s + c s t * C₁ s t)
    (hterminal : ∀ ⦃s⦄, 0 < s → C₁ s T ≤ C₂ s T) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → C₁ s t ≤ C₂ s t := by
  have hmem {τ : ℝ} (hτ : τ ∈ Ioo 0 (T - t₀)) : T - τ ∈ Ioo t₀ T :=
    sub_mem_Ioo_iff_right.mpr (by rwa [sub_self])
  have hσ' {τ : ℝ} (hτ : τ ∈ Ioo 0 (T - t₀)) (y : ℝ) : σ (exp y) (T - τ) ^ 2 ≤ |Λ| :=
    (hσ (exp_pos y) (hmem hτ)).trans (le_abs_self Λ)
  have hβ' {τ : ℝ} (hτ : τ ∈ Ioo 0 (T - t₀)) (y : ℝ) : |β (exp y) (T - τ)| ≤ |B| :=
    (hβ (exp_pos y) (hmem hτ)).trans (le_abs_self B)
  have h := PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (T := T - t₀)
    (a := fun τ y ↦ σ (exp y) (T - τ) ^ 2 / 2)
    (b := fun τ y ↦ β (exp y) (T - τ) - σ (exp y) (T - τ) ^ 2 / 2 +
      σ (exp y) (T - τ) ^ 2 * p * tanh (p * y))
    (c := fun τ y ↦ c (exp y) (T - τ) + (β (exp y) (T - τ) - σ (exp y) (T - τ) ^ 2 / 2) * p *
      tanh (p * y) + σ (exp y) (T - τ) ^ 2 / 2 * p ^ 2)
    (u := fun τ y ↦ C₁ (exp y) (T - τ) / cosh (p * y))
    (v := fun τ y ↦ C₂ (exp y) (T - τ) / cosh (p * y))
    (Lam := |Λ| / 2) (β := |B| + |Λ| / 2 + |Λ| * |p|)
    (γ := |γ| + (|B| + |Λ| / 2) * |p| + |Λ| / 2 * p ^ 2)
    (fun τ _ y ↦ by positivity)
    (fun τ hτ y ↦ by nlinarith [hσ' hτ y, abs_nonneg Λ, sq_nonneg y])
    (fun τ hτ y ↦ by
      have h := abs_sub_add_mul_tanh_le (sq_nonneg (σ (exp y) (T - τ))) (hσ' hτ y) (hβ' hτ y) p y
      have : 0 ≤ (|B| + |Λ| / 2 + |Λ| * |p|) * |y| := by positivity
      linarith)
    (fun τ hτ y ↦ add_mul_tanh_add_mul_sq_le (sq_nonneg (σ (exp y) (T - τ))) (hσ' hτ y) (hβ' hτ y)
      ((hc (exp_pos y) (hmem hτ)).trans (le_abs_self γ)) p y)
    (continuousOn_reversed_div_cosh hC₁) (continuousOn_reversed_div_cosh hC₂)
    ⟨2 * A, by
      rintro _ ⟨⟨τ, y⟩, ⟨hτ, -⟩, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply, ← sub_div]
      rw [div_le_iff₀ (cosh_pos _)]
      have := hgrowth (exp_pos y) (t := T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [exp_rpow_add_exp_rpow_neg] at this
      linarith⟩
    (fun τ hτ y ↦ contDiffAt_reversed_div_cosh hcd₁ (hmem hτ) y)
    (fun τ hτ y ↦ contDiffAt_reversed_div_cosh hcd₂ (hmem hτ) y)
    (fun τ hτ y ↦ differentiableAt_reversed_div_cosh hdiff₁ (hmem hτ) y)
    (fun τ hτ y ↦ differentiableAt_reversed_div_cosh hdiff₂ (hmem hτ) y)
    (fun τ hτ y ↦ pde_reversed_div_cosh_le hcd₁ hcd₂ hpde (hmem hτ) y)
    (fun y ↦ by
      simp only [sub_zero]
      exact div_le_div_of_nonneg_right (hterminal (exp_pos y)) (cosh_pos _).le)
  intro s hs t ht
  have hle := h (t := T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (log s)
  simp only [exp_log hs, sub_sub_cancel] at hle
  exact (div_le_div_iff_of_pos_right (cosh_pos _)).mp hle

/-- **Uniqueness for backward equations of pricing type, with two-ended polynomial growth.**
With `L C = C_t + σ² s² / 2 C_ss + β s C_s + c C`, where `σ² ≤ Λ`, `|β| ≤ B` and `c ≤ γ` for
`t₀ < t < T`, two functions `C₁` and `C₂` that are continuous on `s > 0`, `t₀ ≤ t ≤ T`, twice
continuously differentiable in the spot and differentiable in time for `s > 0`, `t₀ < t < T`, with
`|C₁ - C₂| ≤ A (s ^ p + s ^ (-p))`, `L C₁ = L C₂` for `t₀ < t < T` and the same terminal value at
`t = T`, agree for `s > 0` and `t₀ ≤ t ≤ T`. -/
theorem eq_of_pde_eq_of_terminal_eq_of_abs_sub_le_rpow_add_rpow_neg
    (hσ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ s t ^ 2 ≤ Λ)
    (hβ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → |β s t| ≤ B)
    (hc : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → c s t ≤ γ)
    (hC₁ : ContinuousOn (Function.uncurry C₁) (Ioi 0 ×ˢ Icc t₀ T))
    (hC₂ : ContinuousOn (Function.uncurry C₂) (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      |C₁ s t - C₂ s t| ≤ A * (s ^ p + s ^ (-p)))
    (hcd₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₁ x t) s)
    (hcd₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₂ x t) s)
    (hdiff₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₁ s u) t)
    (hdiff₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₂ s u) t)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      deriv (fun u ↦ C₁ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₁ x t) s +
          β s t * s * deriv (fun x ↦ C₁ x t) s + c s t * C₁ s t =
        deriv (fun u ↦ C₂ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₂ x t) s +
          β s t * s * deriv (fun x ↦ C₂ x t) s + c s t * C₂ s t)
    (hterminal : ∀ ⦃s⦄, 0 < s → C₁ s T = C₂ s T) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → C₁ s t = C₂ s t := by
  intro s hs t ht
  exact le_antisymm
    (le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg hσ hβ hc hC₁ hC₂
      (fun s hs t ht ↦ (le_abs_self _).trans (hgrowth hs ht)) hcd₁ hcd₂ hdiff₁ hdiff₂
      (fun s hs t ht ↦ (hpde hs ht).ge) (fun s hs ↦ (hterminal hs).le) hs ht)
    (le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg hσ hβ hc hC₂ hC₁
      (fun s hs t ht ↦ (le_abs_self _).trans (abs_sub_comm (C₁ s t) _ ▸ hgrowth hs ht))
      hcd₂ hcd₁ hdiff₂ hdiff₁
      (fun s hs t ht ↦ (hpde hs ht).le) (fun s hs ↦ (hterminal hs).ge) hs ht)

/-- **The minimum principle for backward equations of pricing type, with two-ended polynomial
growth.** With `L u = u_t + σ² s² / 2 u_ss + β s u_s + c u`, where `σ² ≤ Λ`, `|β| ≤ B` and
`c ≤ γ` for `t₀ < t < T`, let `u` be continuous on `s > 0`, `t₀ ≤ t ≤ T`, twice continuously
differentiable in the spot and differentiable in time for `s > 0`, `t₀ < t < T`, with
`-u ≤ A (s ^ p + s ^ (-p))`. If `L u ≤ 0` for `t₀ < t < T` and `u(s, T) ≥ 0` for every spot
`s > 0`, then `u ≥ 0` for `s > 0` and `t₀ ≤ t ≤ T`. -/
theorem nonneg_of_pde_nonpos_of_terminal_nonneg
    (hσ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ s t ^ 2 ≤ Λ)
    (hβ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → |β s t| ≤ B)
    (hc : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → c s t ≤ γ)
    (hu : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → -u s t ≤ A * (s ^ p + s ^ (-p)))
    (hcd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ u x t) s)
    (hdiff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun t' ↦ u s t') t)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      deriv (fun t' ↦ u s t') t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u x t) s +
          β s t * s * deriv (fun x ↦ u x t) s + c s t * u s t ≤ 0)
    (hterminal : ∀ ⦃s⦄, 0 < s → 0 ≤ u s T) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ u s t :=
  le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg (C₁ := fun _ _ ↦ 0) hσ hβ hc
    continuousOn_const hu (fun s hs t ht ↦ by simpa using hgrowth hs ht)
    (fun _ _ _ _ ↦ contDiffAt_const) hcd (fun _ _ _ _ ↦ differentiableAt_const _) hdiff
    (fun s hs t ht ↦ by simpa using hpde hs ht) hterminal

/-- **The comparison principle for the pricing equation.** Let the volatility `σ(s, t)` and the
rate `r(t)` be bounded for `t₀ < t < T`, by `σ² ≤ Λ` and `|r| ≤ R`. Let `C₁` and `C₂` be continuous
on `s > 0`, `t₀ ≤ t ≤ T`, twice continuously differentiable in the spot and differentiable in time
for `s > 0`, `t₀ < t < T`, with `C₁ - C₂ ≤ A (1 + s)`. If the pricing operator
`C_t + σ² s² / 2 C_ss + r (s C_s - C)` of `C₂` is at most that of `C₁` for `t₀ < t < T`, and
`C₁(s, T) ≤ C₂(s, T)` for every spot `s > 0`, then `C₁ ≤ C₂` for `s > 0` and `t₀ ≤ t ≤ T`. -/
theorem le_of_pde_le_of_terminal_le
    (hσ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ s t ^ 2 ≤ Λ)
    (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC₁ : ContinuousOn (Function.uncurry C₁) (Ioi 0 ×ˢ Icc t₀ T))
    (hC₂ : ContinuousOn (Function.uncurry C₂) (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → C₁ s t - C₂ s t ≤ A * (1 + s))
    (hcd₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₁ x t) s)
    (hcd₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₂ x t) s)
    (hdiff₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₁ s u) t)
    (hdiff₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₂ s u) t)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      deriv (fun u ↦ C₂ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₂ x t) s +
          r t * (s * deriv (fun x ↦ C₂ x t) s - C₂ s t) ≤
        deriv (fun u ↦ C₁ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₁ x t) s +
          r t * (s * deriv (fun x ↦ C₁ x t) s - C₁ s t))
    (hterminal : ∀ ⦃s⦄, 0 < s → C₁ s T ≤ C₂ s T) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → C₁ s t ≤ C₂ s t := by
  refine le_of_pde_le_of_terminal_le_of_sub_le_rpow_add_rpow_neg (β := fun _ t ↦ r t)
    (c := fun _ t ↦ -r t) (B := R) (γ := R) (A := 2 * |A|) (p := 1) hσ (fun _ _ _ ht ↦ hr ht)
    (fun _ _ _ ht ↦ (neg_le_abs _).trans (hr ht)) hC₁ hC₂ (fun s hs t ht ↦ ?_) hcd₁ hcd₂ hdiff₁
    hdiff₂ (fun s hs t ht ↦ by linarith [hpde hs ht]) hterminal
  -- The linear-growth class lies in the two-ended class with `p = 1`: `1 + s ≤ 2 (s + s⁻¹)`.
  rw [rpow_one, rpow_neg_one]
  have h₁ : 1 + s ≤ 2 * (s + s⁻¹) := by
    rcases le_total s 1 with h | h
    · linarith [one_le_inv₀ hs |>.mpr h]
    · linarith [inv_pos.mpr hs]
  have h₂ : A * (1 + s) ≤ |A| * (1 + s) := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  nlinarith [hgrowth hs ht, abs_nonneg A]

/-- **Uniqueness for the pricing equation in the linear-growth class.** Let the volatility
`σ(s, t)` and the rate `r(t)` be bounded for `t₀ < t < T`, by `σ² ≤ Λ` and `|r| ≤ R`. Two functions
`C₁` and `C₂` that are continuous on `s > 0`, `t₀ ≤ t ≤ T`, twice continuously differentiable in the
spot and differentiable in time for `s > 0`, `t₀ < t < T`, with `|C₁ - C₂| ≤ A (1 + s)`, the same
pricing operator `C_t + σ² s² / 2 C_ss + r (s C_s - C)` for `t₀ < t < T` and the same terminal
value at `t = T`, agree for `s > 0` and `t₀ ≤ t ≤ T`. In particular a classical solution of the
pricing equation `C_t + σ² s² / 2 C_ss + r (s C_s - C) = 0` with `|C(s, t)| ≤ A (1 + s)` is
determined by its terminal value. -/
theorem eq_of_pde_eq_of_terminal_eq
    (hσ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ s t ^ 2 ≤ Λ)
    (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC₁ : ContinuousOn (Function.uncurry C₁) (Ioi 0 ×ˢ Icc t₀ T))
    (hC₂ : ContinuousOn (Function.uncurry C₂) (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → |C₁ s t - C₂ s t| ≤ A * (1 + s))
    (hcd₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₁ x t) s)
    (hcd₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 2 (fun x ↦ C₂ x t) s)
    (hdiff₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₁ s u) t)
    (hdiff₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → DifferentiableAt ℝ (fun u ↦ C₂ s u) t)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      deriv (fun u ↦ C₁ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₁ x t) s +
          r t * (s * deriv (fun x ↦ C₁ x t) s - C₁ s t) =
        deriv (fun u ↦ C₂ s u) t + σ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ C₂ x t) s +
          r t * (s * deriv (fun x ↦ C₂ x t) s - C₂ s t))
    (hterminal : ∀ ⦃s⦄, 0 < s → C₁ s T = C₂ s T) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → C₁ s t = C₂ s t := by
  intro s hs t ht
  exact le_antisymm
    (le_of_pde_le_of_terminal_le hσ hr hC₁ hC₂
      (fun s hs t ht ↦ (le_abs_self _).trans (hgrowth hs ht)) hcd₁ hcd₂ hdiff₁ hdiff₂
      (fun s hs t ht ↦ (hpde hs ht).ge) (fun s hs ↦ (hterminal hs).le) hs ht)
    (le_of_pde_le_of_terminal_le hσ hr hC₂ hC₁
      (fun s hs t ht ↦ (le_abs_self _).trans (abs_sub_comm (C₁ s t) _ ▸ hgrowth hs ht))
      hcd₂ hcd₁ hdiff₂ hdiff₁
      (fun s hs t ht ↦ (hpde hs ht).le) (fun s hs ↦ (hterminal hs).ge) hs ht)

end TauCeti.Finance
