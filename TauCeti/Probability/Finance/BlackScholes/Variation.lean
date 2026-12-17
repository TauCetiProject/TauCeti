/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Probability.Finance.BlackScholes.Greeks
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Derivatives of the Black–Scholes residual in a parameter

For a family of prices `C(ρ, s, t)` depending on a parameter `ρ`, such as the volatility or the
scale of a feedback, the Black–Scholes residual
`C_t + σ² s² / 2 C_ss + r (s C_s - C)` (`TauCeti.BlackScholes.residual`) of `C(ρ, ·, ·)` can be
differentiated in `ρ` under the spot and time derivatives when the family is jointly `C³`
(`TauCeti.BlackScholes.hasDerivAt_residual`): its derivative is the residual of the parameter
derivative `∂_ρ C`. The commutation of the derivatives is expressed through iterated directional
derivatives (`TauCeti.BlackScholes.residual_deriv_eq_iteratedFDerivAlong`), as is the residual of
a single price (`TauCeti.BlackScholes.residual_eq_iteratedFDerivAlong`).

When the volatility itself is the parameter and every member of the family solves the
Black–Scholes equation with its own volatility, this gives the equation for the vega
`V = ∂C/∂σ`: it solves the Black–Scholes equation with the source `-σ s² Γ`, where `Γ` is the gamma
(`TauCeti.BlackScholes.residual_deriv_eq_neg_mul_deriv_deriv`).

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §4.
-/

public section

open Filter Topology

namespace TauCeti.BlackScholes

variable {C : ℝ → ℝ → ℝ → ℝ} {r σ ρ x t : ℝ}

/-- The Black–Scholes residual of a price `C(y, u)` which is jointly `C²` at `(x, t)`, written with
iterated directional derivatives of `C` at `(x, t)`: along `(0, 1)` for the time derivative and
along `(1, 0)` for the spot derivatives. -/
theorem residual_eq_iteratedFDerivAlong {C : ℝ → ℝ → ℝ}
    (hC : ContDiffAt ℝ 2 (Function.uncurry C) (x, t)) :
    residual r σ C x t = iteratedFDerivAlong ℝ [(0, 1)] (Function.uncurry C) (x, t) +
      σ ^ 2 * x ^ 2 / 2 * iteratedFDerivAlong ℝ [(1, 0), (1, 0)] (Function.uncurry C) (x, t) +
      r * (x * iteratedFDerivAlong ℝ [(1, 0)] (Function.uncurry C) (x, t) - C x t) := by
  -- Near `x` the spot derivative of `C(·, t)` is the directional derivative along `(1, 0)`.
  have hx : deriv (fun y ↦ C y t) =ᶠ[𝓝 x]
      fun y ↦ iteratedFDerivAlong ℝ [(1, 0)] (Function.uncurry C) (y, t) := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto' x (x, t) rfl).eventually
      (hC.eventually (by simp))] with y hy
    simpa using (hy.hasDerivAt_iteratedFDerivAlong_slice_left [] (by norm_num)).deriv
  have ht := (hC.hasDerivAt_iteratedFDerivAlong_slice_right [] (by norm_num)).deriv
  simp only [iteratedFDerivAlong_nil, Function.uncurry_apply_pair] at ht
  rw [residual_def, ht, hx.deriv_eq, hx.self_of_nhds,
    (hC.hasDerivAt_iteratedFDerivAlong_slice_left [(1, 0)] (by norm_num)).deriv]

/-- For parameters `ρ'` near `ρ`, the spot and time derivatives of a family `C(ρ', y, u)` which is
`C²` at `(ρ, x, t)` are iterated directional derivatives at `(ρ', x, t)`, so the Black–Scholes
residual of `C(ρ', ·, ·)` at `(x, t)` is written with them. -/
private theorem eventually_residual_eq
    (hC : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (ρ, x, t)) :
    ∀ᶠ ρ' in 𝓝 ρ, deriv (deriv fun y ↦ C ρ' y t) x =
        iteratedFDerivAlong ℝ [(0, 1, 0), (0, 1, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) (ρ', x, t) ∧
      residual r σ (C ρ') x t =
        iteratedFDerivAlong ℝ [(0, 0, 1)] (fun q ↦ C q.1 q.2.1 q.2.2) (ρ', x, t) +
          σ ^ 2 * x ^ 2 / 2 *
            iteratedFDerivAlong ℝ [(0, 1, 0), (0, 1, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) (ρ', x, t) +
          r * (x * iteratedFDerivAlong ℝ [(0, 1, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) (ρ', x, t) -
            C ρ' x t) := by
  have hslice (l : List (ℝ × ℝ)) (hl : l.length ≤ 2) :=
    hC.eventually_iteratedFDerivAlong_slice_right_eq l (by exact_mod_cast hl)
  filter_upwards [((by fun_prop : Continuous fun ρ' : ℝ ↦ (ρ', x, t)).tendsto ρ).eventually
    ((hC.eventually (by simp)).and <| hC.eventually_hasDerivAt_deriv_slice_right_left.and <|
      (hslice [(0, 1)] (by simp)).and <| (hslice [(1, 0), (1, 0)] (by simp)).and
        (hslice [(1, 0)] (by simp)))]
    with ρ' ⟨hq, hΓ, h₀, h₂, h₁⟩
  simp only [List.map_cons, List.map_nil] at h₀ h₁ h₂
  refine ⟨hΓ.deriv, ?_⟩
  have hq' : ContDiffAt ℝ 2 (Function.uncurry (C ρ')) (x, t) := hq.comp (x, t) (by fun_prop)
  rw [residual_eq_iteratedFDerivAlong hq', Function.uncurry_def, h₀, h₁, h₂]

/-- The Black–Scholes residual of the parameter derivative `(y, u) ↦ ∂_ρ C(ρ, y, u)` of a family
`C(ρ, y, u)` which is `C³` at `(ρ, x, t)`, written with iterated directional derivatives along
lists headed by the parameter direction `(1, 0, 0)`: the parameter derivative is the outermost
one, taken after the spot and time derivatives. -/
theorem residual_deriv_eq_iteratedFDerivAlong
    (hC : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (ρ, x, t)) :
    residual r σ (fun y u ↦ deriv (fun ρ' ↦ C ρ' y u) ρ) x t =
      iteratedFDerivAlong ℝ [(1, 0, 0), (0, 0, 1)] (fun q ↦ C q.1 q.2.1 q.2.2) (ρ, x, t) +
        σ ^ 2 * x ^ 2 / 2 * iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0), (0, 1, 0)]
          (fun q ↦ C q.1 q.2.1 q.2.2) (ρ, x, t) +
        r * (x * iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0)]
            (fun q ↦ C q.1 q.2.1 q.2.2) (ρ, x, t) -
          iteratedFDerivAlong ℝ [(1, 0, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) (ρ, x, t)) := by
  set g : ℝ × ℝ × ℝ → ℝ := fun q ↦ C q.1 q.2.1 q.2.2
  -- The parameter derivative `C' s y u = ∂_ρ C(s, y, u)` agrees near `(ρ, x, t)` with the
  -- directional derivative of `g` along the first axis, which is `C²` there.
  set C' : ℝ → ℝ → ℝ → ℝ := fun s y u ↦ deriv (fun ρ' ↦ C ρ' y u) s
  have hC' : (fun q : ℝ × ℝ × ℝ ↦ C' q.1 q.2.1 q.2.2) =ᶠ[𝓝 (ρ, x, t)]
      iteratedFDerivAlong ℝ [(1, 0, 0)] g := by
    filter_upwards [hC.eventually (by simp)] with ⟨s, y, u⟩ hq
    rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_nil]
    exact (hasDerivAt_slice_left (hq.differentiableAt (by simp))).deriv
  have hC'2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ C' q.1 q.2.1 q.2.2) (ρ, x, t) :=
    (hC.iteratedFDerivAlong [(1, 0, 0)] (by norm_num)).congr_of_eventuallyEq hC'
  have hA (l : List (ℝ × ℝ × ℝ)) (hl : l.length ≤ 2) :
      iteratedFDerivAlong ℝ l (fun q : ℝ × ℝ × ℝ ↦ C' q.1 q.2.1 q.2.2) (ρ, x, t) =
        iteratedFDerivAlong ℝ ((1, 0, 0) :: l) g (ρ, x, t) := by
    rw [(hC'.iteratedFDerivAlong l).eq_of_nhds, ← iteratedFDerivAlong_append]
    refine (List.perm_middle.trans (by simp)).iteratedFDerivAlong_eq_of_contDiffAt hC ?_
    rw [minSmoothness_of_isRCLikeNormedField, List.length_append, List.length_singleton]
    exact_mod_cast (by omega : l.length + 1 ≤ 3)
  have h₁ : HasDerivAt (fun y ↦ C' ρ y t)
      (iteratedFDerivAlong ℝ [(0, 1, 0)] (fun q ↦ C' q.1 q.2.1 q.2.2) (ρ, x, t)) x := by
    rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_nil]
    exact hasDerivAt_slice_right_left (hC'2.differentiableAt (by simp))
  have h₂ : HasDerivAt (fun u ↦ C' ρ x u)
      (iteratedFDerivAlong ℝ [(0, 0, 1)] (fun q ↦ C' q.1 q.2.1 q.2.2) (ρ, x, t)) t := by
    rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_nil]
    exact hasDerivAt_slice_right_right (hC'2.differentiableAt (by simp))
  have h₁₁ := hC'2.eventually_hasDerivAt_deriv_slice_right_left.self_of_nhds
  have h₀ : deriv (fun ρ' ↦ C ρ' x t) ρ = iteratedFDerivAlong ℝ [(1, 0, 0)] g (ρ, x, t) :=
    hC'.self_of_nhds
  simp only [C'] at h₁ h₁₁ h₂
  rw [residual_def, h₂.deriv, h₁₁.deriv, h₁.deriv, h₀, hA _ (by simp),
    hA _ (by simp), hA _ (by simp)]

/-- **The derivative of the Black–Scholes residual in a parameter.** For a family of prices
`C(ρ, y, u)` which is jointly `C³` in `(ρ, y, u)` at `(ρ, x, t)`, the residual of `C(ρ', ·, ·)` at
`(x, t)` is differentiable in `ρ'` at `ρ`, with derivative the residual of the parameter derivative
`∂_ρ C(ρ, ·, ·)`: the derivative in the parameter commutes with the spot and time derivatives. -/
theorem hasDerivAt_residual
    (hC : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (ρ, x, t)) :
    HasDerivAt (fun ρ' ↦ residual r σ (C ρ') x t)
      (residual r σ (fun y u ↦ deriv (fun ρ' ↦ C ρ' y u) ρ) x t) ρ := by
  rw [residual_deriv_eq_iteratedFDerivAlong hC]
  have hA (l : List (ℝ × ℝ × ℝ)) (hl : l.length ≤ 2) :=
    hC.hasDerivAt_iteratedFDerivAlong_slice_left l (by norm_cast; omega)
  refine (((hA _ (by simp)).add ((hA _ (by simp)).const_mul (σ ^ 2 * x ^ 2 / 2))).add
    ((((hA _ (by simp)).const_mul x).sub (hA [] (by simp))).const_mul r)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_residual_eq (r := r) (σ := σ) (hC.of_le (by norm_num))] with ρ' h
  rw [h.2]
  simp

/-- **The equation for vega.** Let `C(v, y, u)` be a family of prices, jointly `C³` in `(v, y, u)`
at `(σ, x, t)`, such that for volatilities `v` near `σ` the price `C(v, ·, ·)` solves the
Black–Scholes equation with volatility `v` at `(x, t)`. Then the vega `∂_v C(σ, ·, ·)` satisfies the
Black–Scholes equation with volatility `σ` at `(x, t)` with the source `-σ x² Γ`, where
`Γ = ∂ₓₓC(σ, x, t)` is the gamma. -/
theorem residual_deriv_eq_neg_mul_deriv_deriv
    (hC : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (σ, x, t))
    (hres : ∀ᶠ v in 𝓝 σ, residual r v (C v) x t = 0) :
    residual r σ (fun y u ↦ deriv (fun v ↦ C v y u) σ) x t =
      -(σ * x ^ 2 * deriv (deriv fun y ↦ C σ y t) x) := by
  have hev := eventually_residual_eq (r := r) (σ := σ) (hC.of_le (by norm_num))
  -- The gamma `∂ₓₓC(v, x, t)` is differentiable in the volatility at `σ`.
  have hΓ : HasDerivAt (fun v ↦ deriv (deriv fun y ↦ C v y t) x)
      (iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0), (0, 1, 0)] (fun q ↦ C q.1 q.2.1 q.2.2)
        (σ, x, t)) σ :=
    (hC.hasDerivAt_iteratedFDerivAlong_slice_left _ (by norm_num)).congr_of_eventuallyEq
      (hev.mono fun _ h ↦ h.1)
  -- The residual with volatility `v` is the residual with volatility `σ` plus a gamma term.
  have hsplit : (fun v ↦ residual r σ (C v) x t +
      (v ^ 2 - σ ^ 2) * (x ^ 2 / 2) * deriv (deriv fun y ↦ C v y t) x) =ᶠ[𝓝 σ] 0 := by
    filter_upwards [hres] with v hv
    simp only [Pi.zero_apply]
    rw [← hv, residual_def, residual_def]
    ring
  have h := ((hasDerivAt_residual (r := r) (σ := σ) hC).add
    ((((hasDerivAt_pow 2 σ).sub_const (σ ^ 2)).mul_const (x ^ 2 / 2)).mul hΓ)).unique
    ((hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq hsplit)
  norm_num at h
  linear_combination h

end TauCeti.BlackScholes
