/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization

/-!
# Exponential decay of `β` and of the covariant derivatives away from the zeros

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β`, and `Z` denotes the zero set of
`α`. Taubes's coarse bounds control `β` and the covariant derivatives of `α` and `β` by the vacuum
defect `w₊ = max (1 - |α|²) 0`:

`|β|² ≤ (C / r) w₊ + C / r²`,  `|∇_a α|² + r |∇β|² ≤ C r w₊ + C`.

Away from `Z` the vacuum defect is exponentially small on the length scale `r^(-1/2)`: if the ball
of radius `R` about `x` misses `Z`, and `|α|² ≥ θ` at distance at least `ρ ≤ R / 2` from `Z`, then
`1 - |α(x)|² ≤ 1216 C² / (θ³ r) + D exp (-√(θ r) R / 8)` with `D = 2 log θ⁻¹ e^{2n/3}`
(`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp_of_forall_le_dist`). Substituting this
off-zero bound into the coarse bounds at `x` gives the decay of `β` and of the covariant
derivatives away from `Z`, the remaining spinor estimates of Taubes's Proposition 4.4:

* `|β(x)|² ≤ (1216 C³ / θ³ + C) / r² + (C D / r) exp (-√(θ r) R / 8)`
  (`TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist`);
* `|∇_a α(x)|² + r |∇β(x)|² ≤ 1216 C³ / θ³ + C + C D r exp (-√(θ r) R / 8)`
  (`TauCeti.SeibergWitten.sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist`).

So `|β|²` is `O(r⁻²)` and `|∇_a α|² + r |∇β|²` is `O(1)` up to terms that decay like
`exp (-c √r R)`. These floors are those of the coarse bounds, which also hold where `α` has no
zeros at all; the exponential terms carry the concentration of `β` and of the covariant
derivatives near `Z`. As for the vacuum defect, the statements are for functions `a`, `b`, `da`,
`db`, `q` standing for `|α|`, `|β|`, `|∇_a α|`, `|∇β|`, `|∂bar_a α|`, and the projected Weitzenböck
equation, the gradient inequality, the coarse bounds and the lower bound on `|α|²` away from `Z`
are hypotheses.

**In a chart of a curved metric.** With the Laplace–Beltrami operator written in a chart as
`L = ∑ᵢⱼ Aⁱʲ ∂ᵢ∂ⱼ + ∂_v`, under `0 ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` and `‖v‖ ≤ B`, the off-zero bound in a chart
(`TauCeti.SeibergWitten.one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist`) gives the same
two estimates with `D = e^{n/8} log θ⁻¹` and the rate `θ r R / (16 (√(θ r) √Λ + B))`, which depends
on the metric only through `Λ` and `B` (in the namespace `TauCeti.SeibergWitten`,
`sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv` and
`sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv`).

## Main results

* `TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist`: decay of `|β|²` away
  from the zeros of `α`, in a flat chart.
* `TauCeti.SeibergWitten.sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist`: decay of
  `|∇_a α|² + r |∇β|²` away from the zeros of `α`, in a flat chart.
* in the namespace `TauCeti.SeibergWitten`,
  `sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv` and
  `sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv`: the
  same two estimates in a chart of a curved metric.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 4.4.
-/

public section

open InnerProductSpace Laplacian Metric
open scoped Gradient

namespace TauCeti.SeibergWitten

/-- The coarse bound on `β` under an off-zero bound: if `1 - s ≤ A / r + D` with `0 ≤ A` and
`0 ≤ D`, then `b ≤ (C / r) max (1 - s) 0 + C / r²` gives `b ≤ (C A + C) / r² + C D / r`. -/
private theorem le_div_sq_add_div_of_one_sub_le {s b r C A D : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hs : 1 - s ≤ A / r + D)
    (hb : b ≤ C / r * max (1 - s) 0 + C / r ^ 2) :
    b ≤ (C * A + C) / r ^ 2 + C * D / r := by
  have hm : max (1 - s) 0 ≤ A / r + D := max_le hs (by positivity)
  calc b ≤ C / r * (A / r + D) + C / r ^ 2 := hb.trans (by gcongr)
    _ = (C * A + C) / r ^ 2 + C * D / r := by field_simp; ring

/-- The coarse gradient bound under an off-zero bound: if `1 - s ≤ A / r + D` with `0 ≤ A` and
`0 ≤ D`, then `g ≤ C r max (1 - s) 0 + C` gives `g ≤ C A + C + C D r`. -/
private theorem le_add_mul_of_one_sub_le {s g r C A D : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hs : 1 - s ≤ A / r + D)
    (hg : g ≤ C * r * max (1 - s) 0 + C) :
    g ≤ C * A + C + C * D * r := by
  have hm : max (1 - s) 0 ≤ A / r + D := max_le hs (by positivity)
  calc g ≤ C * r * (A / r + D) + C := hg.trans (by gcongr)
    _ = C * A + C + C * D * r := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- **Decay of `β` away from the zeros.** Consider functions `a`, `b`, `da`, `db`, `q` on a
finite-dimensional real inner product space, standing for `|α|`, `|β|`, `|∇_a α|`, `|∇β|`,
`|∂bar_a α|` of a solution of Taubes's large-parameter Seiberg–Witten equations at parameter
`r ≥ 1`, and a set `Z` (the zero set of `α`). Let `0 < θ ≤ 1` and `C ≥ 1`, and suppose that on the
open ball of radius `R > 0` about `x` the hypotheses of the off-zero bound
`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp_of_forall_le_dist` hold: the projected
Weitzenböck equation, the gradient inequality at `ε = θ / (8 C)`, Taubes's coarse bounds, and
`|α|² ≥ θ` at every point at distance at least `ρ` from `Z`. If `2 ρ ≤ R` and the ball misses
`Z`, then

`|β(x)|² ≤ (1216 C³ / θ³ + C) / r² + (2 C log θ⁻¹ e^{2n/3} / r) exp (-√(θ r) R / 8)`,
`n = dim E`. -/
theorem sq_le_div_sq_add_div_mul_exp_of_forall_le_dist {a b da db q : E → ℝ} {Z : Set E} {x : E}
    {r R ρ C θ : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun y ↦ a y ^ 2) y)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -Δ (fun y ↦ a y ^ 2) y / 2 + da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤ ‖∇ (fun y ↦ a y ^ 2) y‖ ^ 2)
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    b x ^ 2 ≤ (1216 * C ^ 3 / θ ^ 3 + C) / r ^ 2 +
      2 * C * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) / r *
        Real.exp (-(√(θ * r) * R / 8)) := by
  have hoff := one_sub_sq_le_div_add_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hlow hcd hW
    hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ 2 * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) *
      Real.exp (-(√(θ * r) * R / 8)) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_div_sq_add_div_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hβ x (mem_ball_self hR))).trans_eq ?_
  ring

/-- **Decay of the covariant derivatives away from the zeros.** Under the hypotheses of
`TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist` (with `a`, `da`, `db`
standing for `|α|`, `|∇_a α|`, `|∇β|`, on the open ball of radius `R` about `x`, which misses the
zero set `Z` of `α`, and `2 ρ ≤ R`),

`|∇_a α(x)|² + r |∇β(x)|² ≤ 1216 C³ / θ³ + C + 2 C log θ⁻¹ e^{2n/3} r exp (-√(θ r) R / 8)`,
`n = dim E`. -/
theorem sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist {a b da db q : E → ℝ} {Z : Set E}
    {x : E} {r R ρ C θ : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R) (hC : 1 ≤ C)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun y ↦ a y ^ 2) y)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -Δ (fun y ↦ a y ^ 2) y / 2 + da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤ ‖∇ (fun y ↦ a y ^ 2) y‖ ^ 2)
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    da x ^ 2 + r * db x ^ 2 ≤ 1216 * C ^ 3 / θ ^ 3 + C +
      2 * C * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) * r *
        Real.exp (-(√(θ * r) * R / 8)) := by
  have hoff := one_sub_sq_le_div_add_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hlow hcd hW
    hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ 2 * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) *
      Real.exp (-(√(θ * r) * R / 8)) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_add_mul_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hgrad x (mem_ball_self hR))).trans_eq ?_
  ring

/-! ### In a chart of a curved metric -/

section Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Decay of `β` away from the zeros in a chart of a curved metric.** On
`ℝⁿ = EuclideanSpace ℝ ι`, let `L = ∑ᵢⱼ Aⁱʲ ∂ᵢ∂ⱼ + ∂_v` be an operator in non-divergence form,
such as the Laplace–Beltrami operator of a metric `g` written in a chart. Consider functions `a`,
`b`, `da`, `db`, `q`, standing for `|α|`, `|β|`, `|∇_a α|`, `|∇β|`, `|∂bar_a α|` of a solution of
Taubes's large-parameter Seiberg–Witten equations at parameter `r ≥ 1`, and a set `Z` (the zero
set of `α`). Let `0 < θ ≤ 1` and `C ≥ 1`, and suppose that on the open ball of radius `R > 0`
about `x` the hypotheses of the off-zero bound in a chart
`TauCeti.SeibergWitten.one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist` hold:
`0 ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²`, `‖v‖ ≤ B`, the projected Weitzenböck equation written with `L`, the gradient
inequality in the metric `g` at `ε = θ / (8 C)`, Taubes's coarse bounds, and `|α|² ≥ θ` at every
point at distance at least `ρ` from `Z`. If `2 ρ ≤ R` and the ball misses `Z`, then

`|β(x)|² ≤ (1216 C³ / θ³ + C) / r² + (C e^{n/8} log θ⁻¹ / r) exp (-θ r R / (16 (√(θ r) √Λ + B)))`,
`n = card ι`. -/
theorem sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {a b da db q : EuclideanSpace ℝ ι → ℝ} {Z : Set (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} {r R ρ C θ Λ B : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R)
    (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hA : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (A y).toQuadraticForm' ξ)
    (hΛ : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, (A y).toQuadraticForm' ξ ≤ Λ * ‖ξ‖ ^ 2)
    (hv : ∀ y ∈ ball x R, ‖v y‖ ≤ B)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun z ↦ a z ^ 2) y)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -(∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ fun z ↦ a z ^ 2) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (fun z ↦ a z ^ 2) y (v y)) / 2 +
        da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤
        ∑ i, ∑ j, A y i j * (fderiv ℝ (fun z ↦ a z ^ 2) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ a z ^ 2) y (EuclideanSpace.single j 1)))
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    b x ^ 2 ≤ (1216 * C ^ 3 / θ ^ 3 + C) / r ^ 2 +
      C * Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ / r *
        Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
  have hoff := one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hA
    hΛ hv hlow hcd hW hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ *
      Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_div_sq_add_div_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hβ x (mem_ball_self hR))).trans_eq ?_
  ring

/-- **Decay of the covariant derivatives away from the zeros in a chart of a curved metric.**
Under the hypotheses of `TauCeti.SeibergWitten.`
`sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv` (with
`a`, `da`, `db` standing for `|α|`, `|∇_a α|`, `|∇β|`, on the open ball of radius `R` about `x`,
which misses the zero set `Z` of `α`, and `2 ρ ≤ R`),

`|∇_a α(x)|² + r |∇β(x)|² ≤ 1216 C³ / θ³ + C + C e^{n/8} log θ⁻¹ r exp (-λ R)`,
`λ = θ r / (16 (√(θ r) √Λ + B))`, `n = card ι`. -/
theorem sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {a b da db q : EuclideanSpace ℝ ι → ℝ} {Z : Set (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} {r R ρ C θ Λ B : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R)
    (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hA : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (A y).toQuadraticForm' ξ)
    (hΛ : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, (A y).toQuadraticForm' ξ ≤ Λ * ‖ξ‖ ^ 2)
    (hv : ∀ y ∈ ball x R, ‖v y‖ ≤ B)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun z ↦ a z ^ 2) y)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -(∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ fun z ↦ a z ^ 2) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (fun z ↦ a z ^ 2) y (v y)) / 2 +
        da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤
        ∑ i, ∑ j, A y i j * (fderiv ℝ (fun z ↦ a z ^ 2) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ a z ^ 2) y (EuclideanSpace.single j 1)))
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    da x ^ 2 + r * db x ^ 2 ≤ 1216 * C ^ 3 / θ ^ 3 + C +
      C * Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ * r *
        Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
  have hoff := one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hA
    hΛ hv hlow hcd hW hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ *
      Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_add_mul_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hgrad x (mem_ball_self hR))).trans_eq ?_
  ring

end Chart

end TauCeti.SeibergWitten
