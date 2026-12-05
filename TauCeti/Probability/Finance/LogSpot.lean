/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# The pricing equation in log-spot coordinates

For a stock with local volatility `σ` and a bond with short rate `r`, the price `C(s, t)` of a
claim on the stock, as a function of the spot `s > 0` and calendar time `t`, solves the pricing
equation

`C_t + σ² s² / 2 C_ss + r (s C_s - C) = 0`.

Its spatial operator degenerates at `s = 0` and has coefficients growing with `s`. In the
log-spot variable `y = log s`, with `C(s, t) = u(log s, t)`, it becomes

`u_t + σ² / 2 u_yy + (r - σ² / 2) u_y - r u = 0`,

an equation on the whole line with diffusion `σ² / 2`, drift `r - σ² / 2` (the risk-neutral
drift of the log-spot) and potential `-r`. These coefficients are bounded whenever `σ` and `r`
are. The equation is backward parabolic, and whole-space parabolic existence and uniqueness
theory applies to it, only under further hypotheses that this file does not impose: uniform
ellipticity (`σ²` bounded below by a positive constant) and the regularity of the coefficients
(for instance Hölder continuity) required by the existence theorem used. The identities proved
here need neither: they are pointwise, assume only local differentiability of the price, and hold
for arbitrary real `σ` and `r` (including `σ = 0`), which may be the values `σ(s, t)` and `r(t)`
of a local volatility and a time-dependent rate at the point under consideration.

Both directions of the change of variables are stated: `TauCeti.Finance.pde_comp_log` transports a
function of the log-spot to a function of the spot, and `TauCeti.Finance.pde_comp_exp` a function
of the spot to a function of the log-spot. They rest on the chain rules `s ∂ₛ = ∂_y` and
`s² ∂ₛ² = ∂_y² - ∂_y` (`TauCeti.mul_deriv_comp_log`, `TauCeti.sq_mul_deriv_deriv_comp_log`,
`TauCeti.deriv_deriv_comp_exp`).

A price of linear growth in the spot, `|C(s, t)| ≤ A (1 + s)`, becomes in log-spot coordinates a
function `u` with `u / (1 + exp y)` bounded. The logarithm of the weight `1 + exp y` has bounded,
Hölder continuous derivatives of every positive order: they are the derivatives of the sigmoid
(`Real.iteratedDeriv_succ_log_one_add_exp`, `Real.memHolder_iteratedDeriv_sigmoid`).
Dividing by this weight conjugates the log-spot operator to one with bounded coefficients: with
`a = σ² / 2` and the sigmoid `q = e^y / (1 + e^y)`, the function `w = u / (1 + e^y)` satisfies
`w_t + a w_yy + (r + a (2 q - 1)) w_y - r (1 - q) w = 0` exactly when `u` solves the log-spot
equation (`TauCeti.Finance.pde_comp_exp_div_one_add_exp`).

A function of two-ended polynomial growth, `|C(s, t)| ≤ A (s ^ p + s ^ (-p))`, becomes in log-spot
coordinates a function `u` with `u / cosh (p y)` bounded, and the logarithmic derivative
`p tanh (p y)` of this weight is bounded. For the more general backward operator
`C_t + σ² s² / 2 C_ss + β s C_s + c C`, which is the pricing operator for `β = r` and `c = -r`,
dividing by the weight gives, with `a = σ² / 2`, the operator
`w_t + a w_yy + (β - a + 2 a p tanh (p y)) w_y + (c + (β - a) p tanh (p y) + a p²) w` for
`w = u / cosh (p y)` (`TauCeti.Finance.pde_comp_exp_div_cosh`). Its coefficients are bounded
whenever `σ`, `β` and `c` are. Both weighted forms are instances of the transport of this
operator by an arbitrary nonvanishing twice differentiable weight `ω`, whose first- and
zeroth-order coefficients involve `ω' / ω` and `ω'' / ω` (`TauCeti.Finance.pde_comp_exp_div`).

## Main declarations

* `TauCeti.Finance.pde_comp_log`, `TauCeti.Finance.pde_comp_exp`: the pricing operator in
  log-spot coordinates.
* `TauCeti.Finance.pde_comp_exp_div`: a backward operator with general drift and potential in
  log-spot coordinates divided by a general weight.
* `TauCeti.Finance.pde_comp_exp_div_one_add_exp`: the pricing operator in log-spot coordinates
  divided by the weight `1 + e^y`.
* `TauCeti.Finance.pde_comp_exp_div_cosh`: a backward operator with general drift and potential
  in log-spot coordinates divided by the weight `cosh (p y)`.

## References

* S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004,
  §4.5 and §6.4.
* P. Wilmott, S. Howison, J. Dewynne, *The Mathematics of Financial Derivatives*, Cambridge
  University Press, 1995, §5.4.
-/

public section

open Real Filter Topology

namespace TauCeti.Finance

variable {s y : ℝ}

/-- **The pricing equation in log-spot coordinates.** For `C(s, t) = u(log s, t)` at a spot
`s ≠ 0`, the pricing operator `C_t + σ² s² / 2 C_ss + r (s C_s - C)` equals the log-spot operator
`u_t + σ² / 2 u_yy + (r - σ² / 2) u_y - r u` at `y = log s`. The volatility `σ` and the rate `r`
are arbitrary reals, so they may be the values of a local volatility and a time-dependent rate at
`(s, t)`. -/
theorem pde_comp_log {u : ℝ → ℝ → ℝ} {t : ℝ} (σ r : ℝ)
    (hu' : DifferentiableAt ℝ (deriv fun y => u y t) (log s)) (hs : s ≠ 0) :
    deriv (fun t' => u (log s) t') t +
        σ ^ 2 * s ^ 2 / 2 * deriv (deriv fun x => u (log x) t) s +
        r * (s * deriv (fun x => u (log x) t) s - u (log s) t) =
      deriv (fun t' => u (log s) t') t + σ ^ 2 / 2 * deriv (deriv fun y => u y t) (log s) +
        (r - σ ^ 2 / 2) * deriv (fun y => u y t) (log s) - r * u (log s) t := by
  have h₁ := mul_deriv_comp_log (v := fun y => u y t) hs
  have h₂ := sq_mul_deriv_deriv_comp_log (v := fun y => u y t) hu' hs
  linear_combination σ ^ 2 / 2 * h₂ + r * h₁

/-- **The pricing equation in log-spot coordinates.** For a function `C(s, t)` of the spot and
`u(y, t) = C(e^y, t)`, the log-spot operator `u_t + σ² / 2 u_yy + (r - σ² / 2) u_y - r u` at `y`
equals the pricing operator `C_t + σ² s² / 2 C_ss + r (s C_s - C)` at the spot `s = e^y`. The
volatility `σ` and the rate `r` are arbitrary reals, so they may be the values of a local
volatility and a time-dependent rate at `(e^y, t)`. -/
theorem pde_comp_exp {C : ℝ → ℝ → ℝ} {t : ℝ} (σ r : ℝ)
    (hC' : DifferentiableAt ℝ (deriv fun x => C x t) (exp y)) :
    deriv (fun t' => C (exp y) t') t + σ ^ 2 / 2 * deriv (deriv fun y => C (exp y) t) y +
        (r - σ ^ 2 / 2) * deriv (fun y => C (exp y) t) y - r * C (exp y) t =
      deriv (fun t' => C (exp y) t') t +
        σ ^ 2 * exp y ^ 2 / 2 * deriv (deriv fun x => C x t) (exp y) +
        r * (exp y * deriv (fun x => C x t) (exp y) - C (exp y) t) := by
  rw [deriv_deriv_comp_exp (f := fun x => C x t) hC', deriv_comp_exp (f := fun x => C x t),
    smul_eq_mul]
  ring

/-- **A backward operator in weighted log-spot coordinates.** Let `ω` be a weight on the log-spot
line, nonvanishing near `y` with derivative `ω'` there, and `ω'` differentiable at `y` with
derivative `ω''`. For a
function `C(s, t)` of the spot, differentiable in the spot near `e^y` with spot derivative
differentiable at `e^y`, and `w(y, t) = C(e^y, t) / ω(y)`, the operator

`w_t + a w_yy + (β - a + 2 a ω' / ω) w_y + (c + (β - a) ω' / ω + a ω'' / ω) w`

with `a = σ² / 2` at `y` equals the operator `C_t + σ² s² / 2 C_ss + β s C_s + c C` at the spot
`s = e^y`, divided by the weight `ω(y)`. -/
theorem pde_comp_exp_div {C : ℝ → ℝ → ℝ} {t : ℝ} {ω ω' : ℝ → ℝ} {ω'' : ℝ} (σ β c : ℝ)
    (hω : ∀ᶠ z in 𝓝 y, HasDerivAt ω (ω' z) z) (hω' : HasDerivAt ω' ω'' y)
    (hω₀ : ∀ᶠ z in 𝓝 y, ω z ≠ 0) (hC : ∀ᶠ x in 𝓝 (exp y), DifferentiableAt ℝ (fun x => C x t) x)
    (hC' : DifferentiableAt ℝ (deriv fun x => C x t) (exp y)) :
    deriv (fun t' => C (exp y) t' / ω y) t +
        σ ^ 2 / 2 * deriv (deriv fun y => C (exp y) t / ω y) y +
        (β - σ ^ 2 / 2 + σ ^ 2 * (ω' y / ω y)) * deriv (fun y => C (exp y) t / ω y) y +
        (c + (β - σ ^ 2 / 2) * (ω' y / ω y) + σ ^ 2 / 2 * (ω'' / ω y)) * (C (exp y) t / ω y) =
      (deriv (fun t' => C (exp y) t') t +
          σ ^ 2 * exp y ^ 2 / 2 * deriv (deriv fun x => C x t) (exp y) +
          β * exp y * deriv (fun x => C x t) (exp y) + c * C (exp y) t) / ω y := by
  set w : ℝ → ℝ := fun y => C (exp y) t / ω y
  have hCe : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun x => C x t) (exp z) :=
    continuous_exp.continuousAt.eventually hC
  have hgd {z : ℝ} (hz : DifferentiableAt ℝ (fun x => C x t) (exp z)) :
      HasDerivAt (fun z => C (exp z) t) (deriv (fun x => C x t) (exp z) * exp z) z :=
    hz.hasDerivAt.comp z (hasDerivAt_exp z)
  have hwd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w z := by
    filter_upwards [hCe, hω, hω₀] with z hz hωz hω₀z
    exact (hgd hz).differentiableAt.div hωz.differentiableAt hω₀z
  -- Near `y`, the derivative of `w` is given by the quotient rule, differentiable at `y`.
  have hw' : deriv w =ᶠ[𝓝 y] fun z => (deriv (fun x => C x t) (exp z) * exp z * ω z -
      C (exp z) t * ω' z) / ω z ^ 2 := by
    filter_upwards [hCe, hω, hω₀] with z hz hωz hω₀z
    exact ((hgd hz).div hωz hω₀z).deriv
  have hwd' : DifferentiableAt ℝ (deriv w) y := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hw'
    have h₁ : DifferentiableAt ℝ (fun z => deriv (fun x => C x t) (exp z) * exp z) y :=
      (hC'.comp y differentiableAt_exp).mul differentiableAt_exp
    have h₂ : DifferentiableAt ℝ (fun z => C (exp z) t * ω' z) y :=
      (hgd hC.self_of_nhds).differentiableAt.mul hω'.differentiableAt
    exact ((h₁.mul hω.self_of_nhds.differentiableAt).sub h₂).div
      (hω.self_of_nhds.differentiableAt.pow 2) (pow_ne_zero 2 hω₀.self_of_nhds)
  -- The log-spot function `g(y) = C(e^y, t)` is the weight times `w`; differentiate the product.
  have hgw : (fun y => C (exp y) t) =ᶠ[𝓝 y] fun z => ω z * w z := by
    filter_upwards [hω₀] with z hz
    simp only [w]
    field_simp [hz]
  have hg' : deriv (fun y => C (exp y) t) =ᶠ[𝓝 y] fun z => ω' z * w z + ω z * deriv w z := by
    filter_upwards [hwd, hω, hgw.eventuallyEq_nhds] with z hz hωz hgz
    rw [hgz.deriv_eq]
    exact (hωz.mul hz.hasDerivAt).deriv
  have hg'' : deriv (deriv fun y => C (exp y) t) y =
      ω'' * w y + ω' y * deriv w y + (ω' y * deriv w y + ω y * deriv (deriv w) y) := by
    rw [hg'.deriv_eq]
    exact ((hω'.mul hwd.self_of_nhds.hasDerivAt).add
      (hω.self_of_nhds.mul hwd'.hasDerivAt)).deriv
  have hU : deriv (fun y => C (exp y) t) y = exp y * deriv (fun x => C x t) (exp y) := by
    rw [deriv_comp_exp (f := fun x => C x t), smul_eq_mul]
  have e₁ : exp y * deriv (fun x => C x t) (exp y) = ω' y * w y + ω y * deriv w y :=
    hU ▸ hg'.self_of_nhds
  have e₂ := deriv_deriv_comp_exp (f := fun x => C x t) hC' ▸ hg''
  have hwy : C (exp y) t = ω y * w y := hgw.self_of_nhds
  rw [deriv_div_const, hwy]
  clear_value w
  field_simp [hω₀.self_of_nhds]
  linear_combination -σ ^ 2 * e₂ - (2 * β - σ ^ 2) * e₁

/-- **The pricing equation in weighted log-spot coordinates.** For a function `C(s, t)` of the
spot, differentiable in the spot near `e^y` with spot derivative differentiable at `e^y`, and
`w(y, t) = C(e^y, t) / (1 + e^y)`, the operator
`w_t + a w_yy + (r + a (e^y - 1) / (e^y + 1)) w_y - r / (1 + e^y) w` with `a = σ² / 2` at `y`
equals the pricing operator `C_t + σ² s² / 2 C_ss + r (s C_s - C)` at the spot `s = e^y`, divided
by the weight `1 + e^y`. The coefficients of the weighted operator are bounded whenever `σ` and
`r` are. -/
theorem pde_comp_exp_div_one_add_exp {C : ℝ → ℝ → ℝ} {t : ℝ} (σ r : ℝ)
    (hC : ∀ᶠ x in 𝓝 (exp y), DifferentiableAt ℝ (fun x => C x t) x)
    (hC' : DifferentiableAt ℝ (deriv fun x => C x t) (exp y)) :
    deriv (fun t' => C (exp y) t' / (1 + exp y)) t +
        σ ^ 2 / 2 * deriv (deriv fun y => C (exp y) t / (1 + exp y)) y +
        (r + σ ^ 2 / 2 * ((exp y - 1) / (exp y + 1))) *
          deriv (fun y => C (exp y) t / (1 + exp y)) y -
        r / (1 + exp y) * (C (exp y) t / (1 + exp y)) =
      (deriv (fun t' => C (exp y) t') t +
          σ ^ 2 * exp y ^ 2 / 2 * deriv (deriv fun x => C x t) (exp y) +
          r * (exp y * deriv (fun x => C x t) (exp y) - C (exp y) t)) /
        (1 + exp y) := by
  have h := pde_comp_exp_div (ω := fun z => 1 + exp z) σ r (-r)
    (.of_forall fun z => (hasDerivAt_exp z).const_add 1) (hasDerivAt_exp y)
    (.of_forall fun z => (add_pos one_pos (exp_pos z)).ne') hC hC'
  have h₁ : 1 + exp y ≠ 0 := (add_pos one_pos (exp_pos y)).ne'
  have h₂ : exp y + 1 ≠ 0 := (add_pos (exp_pos y) one_pos).ne'
  refine Eq.trans ?_ (h.trans ?_) <;> field_simp <;> ring

/-- **A general backward operator in weighted log-spot coordinates.** For a function `C(s, t)` of
the spot, differentiable in the spot near `e^y` with spot derivative differentiable at `e^y`, and
`w(y, t) = C(e^y, t) / cosh (p y)`, the operator

`w_t + a w_yy + (β - a + 2 a p tanh (p y)) w_y + (c + (β - a) p tanh (p y) + a p²) w`

with `a = σ² / 2` at `y` equals the operator `C_t + σ² s² / 2 C_ss + β s C_s + c C` at the spot
`s = e^y`, divided by the weight `cosh (p y)`. The weight is comparable to `s ^ p + s ^ (-p)`,
and the coefficients of the weighted operator are bounded whenever `σ`, `β` and `c` are. -/
theorem pde_comp_exp_div_cosh {C : ℝ → ℝ → ℝ} {t : ℝ} (σ β c p : ℝ)
    (hC : ∀ᶠ x in 𝓝 (exp y), DifferentiableAt ℝ (fun x => C x t) x)
    (hC' : DifferentiableAt ℝ (deriv fun x => C x t) (exp y)) :
    deriv (fun t' => C (exp y) t' / cosh (p * y)) t +
        σ ^ 2 / 2 * deriv (deriv fun y => C (exp y) t / cosh (p * y)) y +
        (β - σ ^ 2 / 2 + σ ^ 2 * p * tanh (p * y)) *
          deriv (fun y => C (exp y) t / cosh (p * y)) y +
        (c + (β - σ ^ 2 / 2) * p * tanh (p * y) + σ ^ 2 / 2 * p ^ 2) *
          (C (exp y) t / cosh (p * y)) =
      (deriv (fun t' => C (exp y) t') t +
          σ ^ 2 * exp y ^ 2 / 2 * deriv (deriv fun x => C x t) (exp y) +
          β * exp y * deriv (fun x => C x t) (exp y) + c * C (exp y) t) /
        cosh (p * y) := by
  have h := pde_comp_exp_div (ω := fun z => cosh (p * z)) (ω' := fun z => sinh (p * z) * p) σ β c
    (.of_forall fun z => by simpa using ((hasDerivAt_id z).const_mul p).cosh)
    (by simpa [mul_assoc] using ((hasDerivAt_id y).const_mul p).sinh.mul_const p)
    (.of_forall fun z => (cosh_pos _).ne') hC hC'
  rw [← h, tanh_eq_sinh_div_cosh]
  have := (cosh_pos (p * y)).ne'
  field_simp

end TauCeti.Finance
