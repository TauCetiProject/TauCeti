/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.BlackScholes.Greeks
public import TauCeti.Probability.Finance.Comparison
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Probability.Finance.BlackScholes.Variation

/-!
# Gamma and vega of convex claims

A claim whose payoff `h` is convex in the spot has a price `C(s, t)` which is convex in the spot at
every earlier time, and which increases with the volatility. In terms of the Greeks: the gamma
`Γ = ∂²C/∂s²` and the vega `V = ∂C/∂σ` are nonnegative. These signs enter the first-order theory
of feedback prices from dynamic hedging: the source of the first-order correction of a claim's
price is minus its gamma times a weighted sum of the gammas of the hedged claims, and the
first-order shift of the implied volatility is a ratio of integrals against the vega.

Both follow from the minimum principle for backward equations of pricing type
(`TauCeti.Finance.nonneg_of_pde_nonpos_of_terminal_nonneg`), applied to the equations that the
Greeks satisfy, and neither uses a closed form for the price:

* Differentiating the Black–Scholes equation `C_t + σ² s² / 2 C_ss + r (s C_s - C) = 0` twice in
  the spot, for a volatility `σ(t)` and a rate `r(t)` depending only on time, gives the equation
  `Γ_t + σ² s² / 2 Γ_ss + (2 σ² + r) s Γ_s + (σ² + r) Γ = 0` for the gamma
  (`TauCeti.BlackScholes.pde_deriv_deriv_of_residual_eq_zero`). It has bounded coefficients, so
  a gamma of two-ended polynomial growth which is nonnegative at maturity stays nonnegative
  (`TauCeti.BlackScholes.deriv_deriv_nonneg_of_residual_eq_zero`); for a convex differentiable
  payoff the gamma is nonnegative at maturity
  (`TauCeti.BlackScholes.deriv_deriv_nonneg_of_convexOn`).
* Differentiating in the volatility gives the Black–Scholes equation for the vega with the source
  `-σ s² Γ` (`TauCeti.BlackScholes.residual_deriv_eq_neg_mul_deriv_deriv`). For `σ ≥ 0` and
  `Γ ≥ 0` the source is nonpositive, so a vega of two-ended polynomial growth which is
  nonnegative at maturity, for instance zero when the payoff does not depend on the volatility,
  stays nonnegative (`TauCeti.BlackScholes.deriv_volatility_nonneg_of_residual_eq_zero`).

The growth class `|u| ≤ A (s ^ p + s ^ (-p))` of the minimum principle contains gammas which blow
up like `1 / s` at zero spot, so no condition at `s = 0` is imposed.

## Main declarations

* `TauCeti.BlackScholes.pde_deriv_deriv_of_residual_eq_zero`: the equation for the gamma.
* `TauCeti.BlackScholes.deriv_deriv_nonneg_of_convexOn`: the gamma of a convex claim is
  nonnegative.
* `TauCeti.BlackScholes.deriv_volatility_nonneg_of_residual_eq_zero`: the vega of a claim with
  nonnegative gamma is nonnegative.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §4.
* P. Wilmott, S. Howison, J. Dewynne, *The Mathematics of Financial Derivatives*, Cambridge
  University Press, 1995.
-/

public section

open Set Filter Topology

namespace TauCeti.BlackScholes

/-! ### The equation for gamma -/

section Gamma

variable {C : ℝ → ℝ → ℝ} {σ r : ℝ → ℝ} {t₀ T : ℝ}

/-- Differentiating twice in the spot `x` an identity `e₀ + a x² d₂ + b (x d₁ - d₀) = 0` which
holds near `s`, where `dₖ₊₁` is the derivative of `dₖ` and `eₖ₊₁` that of `eₖ`. -/
private theorem add_mul_add_mul_eq_zero_of_eventually {d₀ d₁ d₂ d₃ d₄ e₀ e₁ : ℝ → ℝ}
    {e₂ a b s : ℝ} (hd₀ : ∀ᶠ x in 𝓝 s, HasDerivAt d₀ (d₁ x) x)
    (hd₁ : ∀ᶠ x in 𝓝 s, HasDerivAt d₁ (d₂ x) x) (hd₂ : ∀ᶠ x in 𝓝 s, HasDerivAt d₂ (d₃ x) x)
    (hd₃ : HasDerivAt d₃ (d₄ s) s) (he₀ : ∀ᶠ x in 𝓝 s, HasDerivAt e₀ (e₁ x) x)
    (he₁ : HasDerivAt e₁ e₂ s)
    (h : ∀ᶠ x in 𝓝 s, e₀ x + a * x ^ 2 * d₂ x + b * (x * d₁ x - d₀ x) = 0) :
    e₂ + a * s ^ 2 * d₄ s + (4 * a + b) * s * d₃ s + (2 * a + b) * d₂ s = 0 := by
  -- The first derivative of the identity vanishes near `s`.
  have h₁ : ∀ᶠ x in 𝓝 s, e₁ x + a * (2 * x * d₂ x + x ^ 2 * d₃ x) + b * (x * d₂ x) = 0 := by
    filter_upwards [hd₀, hd₁, hd₂, he₀, h.eventually_nhds] with x hd₀ hd₁ hd₂ he₀ hx
    have hQ := (he₀.add (((hasDerivAt_pow 2 x).const_mul a).mul hd₂)).add
      ((((hasDerivAt_id x).mul hd₁).sub hd₀).const_mul b)
    have := hQ.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (hx.mono fun y hy ↦ by simpa using hy))
    simp only [id] at this
    linear_combination this
  have hQ₁ := (he₁.add ((((((hasDerivAt_id s).const_mul 2).mul hd₂.self_of_nhds).add
    ((hasDerivAt_pow 2 s).mul hd₃))).const_mul a)).add
    (((hasDerivAt_id s).mul hd₂.self_of_nhds).const_mul b)
  have := hQ₁.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    (h₁.mono fun y hy ↦ by simpa using hy))
  simp only [id] at this
  linear_combination this

/-- On an open set where `C` is jointly `C²`, the Black–Scholes residual of `C`, with constant
coefficients `r` and `σ`, is written with iterated directional derivatives of `C`. -/
private theorem residual_eq_iteratedFDerivAlong {U : Set (ℝ × ℝ)}
    (hC : ContDiffOn ℝ 2 (Function.uncurry C) U) (hU : IsOpen U) {x t : ℝ} (hx : (x, t) ∈ U)
    (r σ : ℝ) :
    residual r σ C x t = iteratedFDerivAlong ℝ [(0, 1)] (Function.uncurry C) (x, t) +
      σ ^ 2 / 2 * x ^ 2 * iteratedFDerivAlong ℝ [(1, 0), (1, 0)] (Function.uncurry C) (x, t) +
      r * (x * iteratedFDerivAlong ℝ [(1, 0)] (Function.uncurry C) (x, t) - C x t) := by
  have h0 := ((hasDerivAt_slice_right ((hC.differentiableOn_iteratedFDerivAlong hU []
    (by norm_num)).differentiableAt (hU.mem_nhds hx))).congr_deriv
      (iteratedFDerivAlong_cons_apply _ _ _ _).symm).deriv
  have h1 := hC.iterate_deriv_slice_left_eq_iteratedFDerivAlong hU (k := 1) (by norm_num) hx
  have h2 := hC.iterate_deriv_slice_left_eq_iteratedFDerivAlong hU (k := 2) le_rfl hx
  simp only [iteratedFDerivAlong_nil, Function.uncurry_apply_pair] at h0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, List.replicate,
    Function.uncurry_apply_pair] at h1 h2
  rw [residual_def, h0, h1, h2]
  ring

/-- **The equation for gamma.** If `C` is jointly `C⁴` and solves the Black–Scholes equation
`C_t + σ(t)² s² / 2 C_ss + r(t) (s C_s - C) = 0` for `s > 0`, `t₀ < t < T`, with volatility `σ(t)`
and rate `r(t)` depending only on time, then its gamma `Γ = C_ss` solves
`Γ_t + σ(t)² s² / 2 Γ_ss + (2 σ(t)² + r(t)) s Γ_s + (σ(t)² + r(t)) Γ = 0` there. This is not the
Black–Scholes equation: differentiating twice in the spot changes the first- and zeroth-order
coefficients. -/
theorem pde_deriv_deriv_of_residual_eq_zero
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 4 (Function.uncurry C) (s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → residual (r t) (σ t) C s t = 0)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo t₀ T) :
    deriv (fun u ↦ deriv (deriv fun x ↦ C x u) s) t +
        σ t ^ 2 * s ^ 2 / 2 * deriv (deriv (deriv (deriv fun x ↦ C x t))) s +
        (2 * σ t ^ 2 + r t) * s * deriv (deriv (deriv fun x ↦ C x t)) s +
        (σ t ^ 2 + r t) * deriv (deriv fun x ↦ C x t) s = 0 := by
  set U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo t₀ T
  set g : ℝ × ℝ → ℝ := Function.uncurry C with hg
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hCU : ContDiffOn ℝ 4 g U := fun p hp ↦ (hC hp.1 hp.2).contDiffWithinAt
  have hst : (s, t) ∈ U := ⟨hs, ht⟩
  have hdiff (l : List (ℝ × ℝ)) (hl : l.length ≤ 3) {p : ℝ × ℝ} (hp : p ∈ U) :
      DifferentiableAt ℝ (iteratedFDerivAlong ℝ l g) p :=
    (hCU.differentiableOn_iteratedFDerivAlong hU l (by norm_cast; omega)).differentiableAt
      (hU.mem_nhds hp)
  have hiter {k : ℕ} (hk : k ≤ 4) {x u : ℝ} (hxu : (x, u) ∈ U) :
      deriv^[k] (fun y ↦ C y u) x = iteratedFDerivAlong ℝ (List.replicate k (1, 0)) g (x, u) :=
    hCU.iterate_deriv_slice_left_eq_iteratedFDerivAlong hU (by exact_mod_cast hk) hxu
  have hnear : ∀ᶠ x in 𝓝 s, (x, t) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hst)
  -- Along the spot line through `(s, t)`, each `iteratedFDerivAlong ℝ l g (·, t)` has derivative
  -- `iteratedFDerivAlong ℝ ((1, 0) :: l) g`.
  have hspot (l : List (ℝ × ℝ)) (hl : l.length ≤ 3) : ∀ᶠ x in 𝓝 s,
      HasDerivAt (fun y ↦ iteratedFDerivAlong ℝ l g (y, t))
        (iteratedFDerivAlong ℝ ((1, 0) :: l) g (x, t)) x :=
    hnear.mono fun _ hx ↦ (hC hx.1 hx.2).hasDerivAt_iteratedFDerivAlong_slice_left l
      (by norm_cast; omega)
  have h2 := hiter (k := 2) (by norm_num) hst
  have h3 := hiter (k := 3) (by norm_num) hst
  have h4 := hiter (k := 4) le_rfl hst
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, List.replicate] at h2 h3 h4
  -- The time derivative of gamma is `iteratedFDerivAlong ℝ [(0, 1), (1, 0), (1, 0)] g`, in which
  -- the directions may be reordered.
  have hΓ : (fun u ↦ deriv (deriv fun x ↦ C x u) s) =ᶠ[𝓝 t]
      fun u ↦ iteratedFDerivAlong ℝ [(1, 0), (1, 0)] g (s, u) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hst)] with u hu using hiter (k := 2) (by norm_num) hu
  rw [hΓ.deriv_eq, ((hasDerivAt_slice_right (hdiff [(1, 0), (1, 0)] (by simp) hst)).congr_deriv
      (iteratedFDerivAlong_cons_apply _ _ _ _).symm).deriv,
    ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))).iteratedFDerivAlong_eq_of_contDiffAt
      (hC hs ht) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num), h2, h3, h4]
  -- Differentiate twice in the spot the pricing equation along the spot line through `(s, t)`.
  have h := add_mul_add_mul_eq_zero_of_eventually (a := σ t ^ 2 / 2) (b := r t)
    (d₄ := fun x ↦ iteratedFDerivAlong ℝ [(1, 0), (1, 0), (1, 0), (1, 0)] g (x, t))
    (hspot [] (by simp)) (hspot [(1, 0)] (by simp)) (hspot [(1, 0), (1, 0)] (by simp))
    (hspot [(1, 0), (1, 0), (1, 0)] (by simp)).self_of_nhds (hspot [(0, 1)] (by simp))
    (hspot [(1, 0), (0, 1)] (by simp)).self_of_nhds ?_
  · linear_combination h
  filter_upwards [hnear] with x hx
  have hres := hpde (s := x) hx.1 ht
  rw [residual_eq_iteratedFDerivAlong (hCU.of_le (by norm_num)) hU hx] at hres
  simp only [hg, iteratedFDerivAlong_nil, Function.uncurry_apply_pair]
  linear_combination hres

/-- **Gamma stays nonnegative.** Let the volatility `σ(t)` and the rate `r(t)` satisfy `σ² ≤ Λ`
and `|r| ≤ R` for `t₀ < t < T`, and let `C` be jointly `C⁴` and solve the Black–Scholes equation
`C_t + σ(t)² s² / 2 C_ss + r(t) (s C_s - C) = 0` for `s > 0`, `t₀ < t < T`. If its gamma
`Γ = C_ss` is continuous on `s > 0`, `t₀ ≤ t ≤ T`, satisfies the two-ended growth bound
`-Γ ≤ A (s ^ p + s ^ (-p))` there, and is nonnegative at maturity, then `Γ ≥ 0` for `s > 0` and
`t₀ ≤ t ≤ T`. -/
theorem deriv_deriv_nonneg_of_residual_eq_zero {Λ R A p : ℝ}
    (hσ : ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ t ^ 2 ≤ Λ) (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 4 (Function.uncurry C) (s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → residual (r t) (σ t) C s t = 0)
    (hΓ : ContinuousOn (Function.uncurry fun s t ↦ deriv (deriv fun x ↦ C x t) s)
      (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      -deriv (deriv fun x ↦ C x t) s ≤ A * (s ^ p + s ^ (-p)))
    (hterminal : ∀ ⦃s⦄, 0 < s → 0 ≤ deriv (deriv fun x ↦ C x T) s) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ deriv (deriv fun x ↦ C x t) s := by
  refine Finance.nonneg_of_pde_nonpos_of_terminal_nonneg (σ := fun _ t ↦ σ t)
    (β := fun _ t ↦ 2 * σ t ^ 2 + r t) (c := fun _ t ↦ σ t ^ 2 + r t) (B := 2 * Λ + R)
    (γ := Λ + R) (fun _ _ _ ht ↦ hσ ht) (fun _ _ t ht ↦ ?_) (fun _ _ t ht ↦ ?_) hΓ hgrowth
    (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_)
    (fun s hs t ht ↦ (pde_deriv_deriv_of_residual_eq_zero hC hpde hs ht).le) hterminal
  · have := abs_le.1 (hr ht)
    rw [abs_le]
    constructor <;> nlinarith [hσ ht, sq_nonneg (σ t)]
  · linarith [hσ ht, le_abs_self (r t), hr ht]
  · exact ((hC hs ht).contDiffAt_iterate_deriv_fst (m := 2) (k := 2) (by norm_num)).comp
      (f := fun x : ℝ ↦ (x, t)) s (by fun_prop)
  · exact (((hC hs ht).contDiffAt_iterate_deriv_fst (m := 1) (k := 2) (by norm_num)).comp
      (f := fun u : ℝ ↦ (s, u)) t (by fun_prop)).differentiableAt one_ne_zero

/-- **Gamma of a convex claim is nonnegative.** Let the volatility `σ(t)` and the rate `r(t)`
satisfy `σ² ≤ Λ` and `|r| ≤ R` for `t₀ < t < T`, and let `C` be jointly `C⁴` and solve the
Black–Scholes equation `C_t + σ(t)² s² / 2 C_ss + r(t) (s C_s - C) = 0` for `s > 0`,
`t₀ < t < T`, with a payoff `C(·, T)` which is convex and differentiable on `s > 0`. If its gamma
`Γ = C_ss` is continuous on `s > 0`, `t₀ ≤ t ≤ T` and satisfies the two-ended growth bound
`-Γ ≤ A (s ^ p + s ^ (-p))` there, then `Γ ≥ 0` for `s > 0` and `t₀ ≤ t ≤ T`: the price is convex
in the spot at every time. -/
theorem deriv_deriv_nonneg_of_convexOn {Λ R A p : ℝ}
    (hσ : ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ t ^ 2 ≤ Λ) (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 4 (Function.uncurry C) (s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → residual (r t) (σ t) C s t = 0)
    (hΓ : ContinuousOn (Function.uncurry fun s t ↦ deriv (deriv fun x ↦ C x t) s)
      (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      -deriv (deriv fun x ↦ C x t) s ≤ A * (s ^ p + s ^ (-p)))
    (hconvex : ConvexOn ℝ (Ioi 0) fun s ↦ C s T)
    (hdiff : ∀ ⦃s⦄, 0 < s → DifferentiableAt ℝ (fun x ↦ C x T) s) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ deriv (deriv fun x ↦ C x t) s :=
  deriv_deriv_nonneg_of_residual_eq_zero hσ hr hC hpde hΓ hgrowth fun s hs ↦ by
    rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hs)]
    exact (hconvex.monotoneOn_deriv fun x hx ↦ hdiff hx).derivWithin_nonneg

end Gamma

/-! ### Vega -/

section Vega

variable {C : ℝ → ℝ → ℝ → ℝ} {r : ℝ → ℝ} {σ t₀ T R A p : ℝ}

/-- **Vega is nonnegative where gamma is.** Let `C(v, s, t)` be the price at volatility `v`, with
a rate `r(t)` satisfying `|r| ≤ R` for `t₀ < t < T`, and let `σ ≥ 0`. Suppose that near every
`(σ, s, t)` with `s > 0`, `t₀ < t < T` the family is jointly `C³` and solves the Black–Scholes
equation with volatility `v` for `v` near `σ`, and that its gamma `∂ₛₛC(σ, ·, ·)` is nonnegative
there. If the vega `V = ∂_v C(σ, ·, ·)` is continuous on `s > 0`, `t₀ ≤ t ≤ T`, satisfies the
two-ended growth bound `-V ≤ A (s ^ p + s ^ (-p))` there and is nonnegative at maturity (for
instance zero, when the payoff does not depend on the volatility), then `V ≥ 0` for `s > 0` and
`t₀ ≤ t ≤ T`. -/
theorem deriv_volatility_nonneg_of_residual_eq_zero (hσ : 0 ≤ σ)
    (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (σ, s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ᶠ v in 𝓝 σ, residual (r t) v (C v) s t = 0)
    (hΓ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → 0 ≤ deriv (deriv fun x ↦ C σ x t) s)
    (hV : ContinuousOn (Function.uncurry fun s t ↦ deriv (fun v ↦ C v s t) σ)
      (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      -deriv (fun v ↦ C v s t) σ ≤ A * (s ^ p + s ^ (-p)))
    (hterminal : ∀ ⦃s⦄, 0 < s → 0 ≤ deriv (fun v ↦ C v s T) σ) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ deriv (fun v ↦ C v s t) σ := by
  refine Finance.nonneg_of_pde_nonpos_of_terminal_nonneg (σ := fun _ _ ↦ σ)
    (β := fun _ t ↦ r t) (c := fun _ t ↦ -r t) (Λ := σ ^ 2) (B := R) (γ := R)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ ht ↦ hr ht) (fun _ _ _ ht ↦ (neg_le_abs _).trans (hr ht))
    hV hgrowth (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_) hterminal
  · exact ((hC hs ht).contDiffAt_deriv_fst (m := 2) (by norm_num)).comp
      (f := fun x : ℝ ↦ (σ, x, t)) s (by fun_prop)
  · exact (((hC hs ht).contDiffAt_deriv_fst (m := 1) (by norm_num)).comp
      (f := fun u : ℝ ↦ (σ, s, u)) t (by fun_prop)).differentiableAt one_ne_zero
  · have h := residual_deriv_eq_neg_mul_deriv_deriv (hC hs ht) (hpde hs ht)
    rw [residual_def] at h
    have : 0 ≤ σ * s ^ 2 * deriv (deriv fun x ↦ C σ x t) s := by
      have := hΓ hs ht
      positivity
    linarith

end Vega

end TauCeti.BlackScholes
