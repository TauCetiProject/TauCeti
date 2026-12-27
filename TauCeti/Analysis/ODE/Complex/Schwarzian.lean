/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
public import TauCeti.Analysis.ODE.Complex.Wronskian
public import TauCeti.Analysis.ODE.Complex.LinearSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Schwarzian differential equation

For a holomorphic function `w` without critical points on an open set `U`, the
**Schwarzian equation** of `w` is the second-order linear equation
`y'' + (1 / 2) * S(w) * y = 0` on `U`, where `S(w)` is the Schwarzian derivative
`TauCeti.schwarzian w`. The two directions of the classical correspondence between this equation
and `w` are:

* if `s` is a holomorphic square root of `w'` on `U`, then `v₁ = w / s` and `v₂ = 1 / s` solve the
  Schwarzian equation of `w` and `w = v₁ / v₂`; on a simply connected `U` such an `s` exists, and
  `exists_isSolution_ofSchwarzian` gives solutions with quotient `w` and Wronskian
  `v₁ v₂' - v₁' v₂ = -1`;
* conversely, if `y₁, y₂` solve an equation `y'' + Q y = 0` and their Wronskian does not vanish,
  then `S(y₁ / y₂) = 2 Q` wherever `y₂ ≠ 0`.

Since a branch change of the inverse of a holomorphic covering is a Möbius map, and the Schwarzian
is Möbius invariant, these turn an explicit formula for the Schwarzian of such an inverse into a
linear differential equation whose solution quotients recover the inverse.

## Main definitions

* `TauCeti.LinearEquation.ofSchwarzian`: the equation `y'' + (1 / 2) * S(w) * y = 0`.

## Main results

* `TauCeti.LinearEquation.IsSolution.schwarzian_div`: the Schwarzian of `y₁ / y₂` is `2 Q` at each
  point where the Wronskian of the solutions `y₁, y₂` of `y'' + Q y = 0` is nonzero and `y₂ ≠ 0`.
* `TauCeti.LinearEquation.isSolution_ofSchwarzian_inv` and
  `TauCeti.LinearEquation.isSolution_ofSchwarzian_div`: `1 / s` and `w / s` solve the Schwarzian
  equation of `w` when `s ^ 2 = w'`.
* `TauCeti.LinearEquation.exists_isSolution_ofSchwarzian`: on a simply connected domain, `w` is the
  quotient of two solutions of its Schwarzian equation with Wronskian `-1`.

## References

* O. Lehto, *Univalent Functions and Teichmüller Spaces*, Chapter II, Section 1.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), equation (5.1.11).
-/

public noncomputable section

open Set TopologicalSpace Filter Topology

namespace TauCeti

namespace LinearEquation

variable {U : Opens ℂ}

/-! ### Quotients of solutions of `y'' + Q y = 0` -/

section Quotient

variable {E : LinearEquation U 2} {y₁ y₂ : ℂ → ℂ} {z : ℂ}

/-- **The Schwarzian of a quotient of solutions.** Let `y₁, y₂` solve a second-order equation
`y'' + Q y = 0` without first-derivative term. If their Wronskian `y₁ y₂' - y₁' y₂` is nonzero at
`z` and `y₂ z ≠ 0`, then the Schwarzian derivative of `y₁ / y₂` at `z` is `2 Q(z)`. -/
theorem IsSolution.schwarzian_div (hy₁ : E.IsSolution y₁) (hy₂ : E.IsSolution y₂)
    (hE : E.coeff 1 = 0) (hz : z ∈ U) (hW : y₁ z * deriv y₂ z - deriv y₁ z * y₂ z ≠ 0)
    (h₂ : y₂ z ≠ 0) :
    schwarzian (fun x ↦ y₁ x / y₂ x) z = 2 * HolomorphicFunctions.extend (E.coeff 0) z := by
  set W := fun x ↦ y₁ x * deriv y₂ x - deriv y₁ x * y₂ x with hWdef
  have hy₂z := hy₂.analyticOnNhd z hz
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x ∈ Metric.ball z r, x ∈ U ∧ y₂ x ≠ 0 :=
    Metric.eventually_nhds_iff_ball.mp
      ((U.isOpen.eventually_mem hz).and (hy₂z.continuousAt.eventually_ne h₂))
  -- The Wronskian is constant near `z`.
  have hWc (x : ℂ) (hx : x ∈ Metric.ball z r) : W x = W z :=
    hy₁.wronskian_eq_of_coeff_one_eq_zero hy₂ hE Metric.isOpen_ball
      (convex_ball z r).isPreconnected (fun x hx ↦ (hball x hx).1) hx (Metric.mem_ball_self hr)
  -- Hence `(y₁ / y₂)' = -W(z) / y₂ ^ 2` near `z`.
  have hd₁ : ∀ᶠ x in 𝓝 z, HasDerivAt (fun x ↦ y₁ x / y₂ x) (-W z / y₂ x ^ 2) x := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    have hxU := (hball x hx).1
    have h₁x := hy₁.analyticOnNhd x hxU
    have h₂x := hy₂.analyticOnNhd x hxU
    convert h₁x.differentiableAt.hasDerivAt.div h₂x.differentiableAt.hasDerivAt (hball x hx).2
      using 1
    rw [← hWc x hx, hWdef]
    ring
  have hd₂ : ∀ᶠ x in 𝓝 z, HasDerivAt (fun x ↦ -W z / y₂ x ^ 2)
      (2 * W z * deriv y₂ x / y₂ x ^ 3) x := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    have h₂x := (hy₂.analyticOnNhd x (hball x hx).1).differentiableAt.hasDerivAt
    convert (hasDerivAt_const x (-W z)).div (h₂x.pow 2) (pow_ne_zero 2 (hball x hx).2) using 1
    simp only [Pi.pow_apply]
    field_simp [(hball x hx).2]
    ring
  have hd₃ : HasDerivAt (fun x ↦ 2 * W z * deriv y₂ x / y₂ x ^ 3)
      (2 * W z * (deriv (deriv y₂) z * y₂ z ^ 3 - deriv y₂ z * (3 * y₂ z ^ 2 * deriv y₂ z)) /
        (y₂ z ^ 3) ^ 2) z := by
    convert (hy₂z.deriv.differentiableAt.hasDerivAt.const_mul (2 * W z)).div
      (hy₂z.differentiableAt.hasDerivAt.pow 3) (pow_ne_zero 3 h₂) using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  rw [schwarzian_eq_of_deriv_eventuallyEq (hd₁.mono fun x hx ↦ hx.deriv),
    Filter.EventuallyEq.deriv_eq (hd₂.mono fun x hx ↦ hx.deriv), hd₃.deriv, hd₂.self_of_nhds.deriv,
    hy₂.deriv_deriv_eq hz, hE]
  simp only [HolomorphicFunctions.extend_zero, Pi.zero_apply]
  have hWz : W z ≠ 0 := hW
  field_simp
  ring

end Quotient

/-! ### The Schwarzian equation -/

section Schwarzian

variable {w s y y₁ y₂ : ℂ → ℂ} {z : ℂ}

/-- The **Schwarzian equation** `y'' + (1 / 2) * S(w) * y = 0` of a function `w` holomorphic and
without critical points on `U`, where `S(w)` is the Schwarzian derivative `TauCeti.schwarzian w`. -/
def ofSchwarzian (w : ℂ → ℂ) (hw : AnalyticOnNhd ℂ w U) (hw' : ∀ z ∈ U, deriv w z ≠ 0) :
    LinearEquation U 2 where
  order_pos := two_pos
  coeff := ![HolomorphicFunctions.of U (fun z ↦ schwarzian w z / 2)
    ((hw.schwarzian hw').differentiableOn.div_const 2), 0]

/-- A square root of `w'` does not vanish where `w'` does not. -/
private theorem ne_zero_of_sq_eq_deriv (hw' : ∀ z ∈ U, deriv w z ≠ 0)
    (hsw : EqOn (fun z ↦ s z ^ 2) (deriv w) U) (hz : z ∈ U) : s z ≠ 0 :=
  fun h ↦ hw' z hz (by simp [← hsw hz, h])

private theorem eventually_hasDerivAt_inv (hw' : ∀ z ∈ U, deriv w z ≠ 0)
    (hs : AnalyticOnNhd ℂ s U) (hsw : EqOn (fun z ↦ s z ^ 2) (deriv w) U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝 z, HasDerivAt (fun x ↦ (s x)⁻¹) (-deriv s x / s x ^ 2) x :=
  (U.isOpen.eventually_mem hz).mono fun x hx ↦
    (hs x hx).differentiableAt.hasDerivAt.inv (ne_zero_of_sq_eq_deriv hw' hsw hx)

private theorem eventually_hasDerivAt_div (hw : AnalyticOnNhd ℂ w U)
    (hw' : ∀ z ∈ U, deriv w z ≠ 0) (hs : AnalyticOnNhd ℂ s U)
    (hsw : EqOn (fun z ↦ s z ^ 2) (deriv w) U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝 z, HasDerivAt (fun x ↦ w x / s x) ((s x ^ 3 - w x * deriv s x) / s x ^ 2) x :=
  (U.isOpen.eventually_mem hz).mono fun x hx ↦ by
    convert (hw x hx).differentiableAt.hasDerivAt.div (hs x hx).differentiableAt.hasDerivAt
      (ne_zero_of_sq_eq_deriv hw' hsw hx) using 1
    rw [← hsw hx]
    ring

variable {hw : AnalyticOnNhd ℂ w U} {hw' : ∀ z ∈ U, deriv w z ≠ 0}

/-- The Schwarzian equation has no first-derivative term. -/
@[simp]
theorem ofSchwarzian_coeff_one : (ofSchwarzian w hw hw').coeff 1 = 0 := (rfl)

/-- The zeroth-order coefficient of the Schwarzian equation of `w` is `S(w) / 2` on the
domain. -/
@[simp]
theorem extend_ofSchwarzian_coeff_zero (hz : z ∈ U) :
    HolomorphicFunctions.extend ((ofSchwarzian w hw hw').coeff 0) z = schwarzian w z / 2 :=
  HolomorphicFunctions.extend_of _ hz

/-- Solutions of the Schwarzian equation of `w` are the functions analytic on the domain that
satisfy `y'' + (1 / 2) * S(w) * y = 0` there. -/
theorem isSolution_ofSchwarzian_iff :
    (ofSchwarzian w hw hw').IsSolution y ↔
      AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U, deriv (deriv y) z + schwarzian w z / 2 * y z = 0 := by
  rw [isSolution_iff_deriv_deriv]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  simp only [extend_ofSchwarzian_coeff_zero hz, ofSchwarzian_coeff_one,
    HolomorphicFunctions.extend_zero, Pi.zero_apply, zero_mul, add_zero]

/-- The quotient of two solutions of the Schwarzian equation of `w` with nonvanishing Wronskian
has the same Schwarzian derivative as `w`, wherever its denominator does not vanish. -/
theorem IsSolution.schwarzian_div_ofSchwarzian (hy₁ : (ofSchwarzian w hw hw').IsSolution y₁)
    (hy₂ : (ofSchwarzian w hw hw').IsSolution y₂) (hz : z ∈ U)
    (hW : y₁ z * deriv y₂ z - deriv y₁ z * y₂ z ≠ 0) (h₂ : y₂ z ≠ 0) :
    schwarzian (fun x ↦ y₁ x / y₂ x) z = schwarzian w z := by
  rw [hy₁.schwarzian_div hy₂ ofSchwarzian_coeff_one hz hW h₂, extend_ofSchwarzian_coeff_zero hz]
  ring

/-- **The reciprocal square root of `w'` solves the Schwarzian equation.** If `s` is holomorphic
on `U` with `s ^ 2 = w'` there, then `1 / s` solves `y'' + (1 / 2) * S(w) * y = 0` on `U`. -/
theorem isSolution_ofSchwarzian_inv (hs : AnalyticOnNhd ℂ s U)
    (hsw : EqOn (fun z ↦ s z ^ 2) (deriv w) U) :
    (ofSchwarzian w hw hw').IsSolution fun z ↦ (s z)⁻¹ := by
  rw [isSolution_ofSchwarzian_iff]
  refine ⟨fun z hz ↦ (hs z hz).inv (ne_zero_of_sq_eq_deriv hw' hsw hz),
    fun z hz ↦ ?_⟩
  have hs0 := ne_zero_of_sq_eq_deriv hw' hsw hz
  have hsz := hs z hz
  have hd₂ : HasDerivAt (fun x ↦ -deriv s x / s x ^ 2)
      ((-deriv (deriv s) z * s z ^ 2 - -deriv s z * (2 * s z * deriv s z)) / (s z ^ 2) ^ 2) z := by
    convert hsz.deriv.differentiableAt.hasDerivAt.neg.div
      (hsz.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero 2 hs0) using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    push_cast
    ring
  rw [Filter.EventuallyEq.deriv_eq
      ((eventually_hasDerivAt_inv hw' hs hsw hz).mono fun x hx ↦ hx.deriv),
    hd₂.deriv, schwarzian_eq_of_sq_eq_deriv
      ((U.isOpen.eventually_mem hz).mono fun x hx ↦ ⟨hs x hx, hsw hx⟩)]
  field_simp
  ring

/-- **The quotient of `w` by a square root of `w'` solves the Schwarzian equation.** If `s` is
holomorphic on `U` with `s ^ 2 = w'` there, then `w / s` solves
`y'' + (1 / 2) * S(w) * y = 0` on `U`. -/
theorem isSolution_ofSchwarzian_div (hs : AnalyticOnNhd ℂ s U)
    (hsw : EqOn (fun z ↦ s z ^ 2) (deriv w) U) :
    (ofSchwarzian w hw hw').IsSolution fun z ↦ w z / s z := by
  rw [isSolution_ofSchwarzian_iff]
  refine ⟨fun z hz ↦ (hw z hz).div (hs z hz) (ne_zero_of_sq_eq_deriv hw' hsw hz),
    fun z hz ↦ ?_⟩
  have hs0 := ne_zero_of_sq_eq_deriv hw' hsw hz
  have hsz := hs z hz
  have hd₂ : HasDerivAt (fun x ↦ (s x ^ 3 - w x * deriv s x) / s x ^ 2)
      (((3 * s z ^ 2 * deriv s z - (deriv w z * deriv s z + w z * deriv (deriv s) z)) *
        s z ^ 2 - (s z ^ 3 - w z * deriv s z) * (2 * s z * deriv s z)) / (s z ^ 2) ^ 2) z := by
    convert ((hsz.differentiableAt.hasDerivAt.pow 3).sub
      ((hw z hz).differentiableAt.hasDerivAt.mul hsz.deriv.differentiableAt.hasDerivAt)).div
      (hsz.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero 2 hs0) using 1
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    push_cast
    ring
  rw [Filter.EventuallyEq.deriv_eq
      ((eventually_hasDerivAt_div hw hw' hs hsw hz).mono fun x hx ↦ hx.deriv),
    hd₂.deriv, schwarzian_eq_of_sq_eq_deriv
      ((U.isOpen.eventually_mem hz).mono fun x hx ↦ ⟨hs x hx, hsw hx⟩), ← hsw hz]
  field_simp
  ring

/-- **A locally univalent function is a quotient of solutions of its Schwarzian equation.**
On a simply connected domain `U`, if `w` is holomorphic with `w' ≠ 0`, then there are solutions
`v₁, v₂` of `y'' + (1 / 2) * S(w) * y = 0` on `U` with `v₂ ≠ 0`, `w = v₁ / v₂` and Wronskian
`v₁ v₂' - v₁' v₂ = -1` on `U`; namely `v₁ = w / s` and `v₂ = 1 / s` for a holomorphic square root
`s` of `w'`. In particular `v₁` and `v₂` are linearly independent solutions
(`TauCeti.LinearEquation.IsSolution.linearIndependent_of_wronskian_ne_zero`). -/
theorem exists_isSolution_ofSchwarzian (hU : IsSimplyConnected (U : Set ℂ)) :
    ∃ v₁ v₂ : ℂ → ℂ, (ofSchwarzian w hw hw').IsSolution v₁ ∧
      (ofSchwarzian w hw hw').IsSolution v₂ ∧
        ∀ z ∈ U, v₂ z ≠ 0 ∧ v₁ z / v₂ z = w z ∧ v₁ z * deriv v₂ z - deriv v₁ z * v₂ z = -1 := by
  obtain ⟨s, hsd, hsw⟩ := exists_differentiableOn_pow_eq hU U.isOpen hw.deriv.differentiableOn
    (by rintro ⟨z, hz, h⟩; exact hw' z hz h) two_ne_zero
  have hs := hsd.analyticOnNhd U.isOpen
  refine ⟨fun z ↦ w z / s z, fun z ↦ (s z)⁻¹, isSolution_ofSchwarzian_div hs hsw,
    isSolution_ofSchwarzian_inv hs hsw, fun z hz ↦ ?_⟩
  have hs0 := ne_zero_of_sq_eq_deriv hw' hsw hz
  refine ⟨inv_ne_zero hs0, by field_simp, ?_⟩
  rw [(eventually_hasDerivAt_inv hw' hs hsw hz).self_of_nhds.deriv,
    (eventually_hasDerivAt_div hw hw' hs hsw hz).self_of_nhds.deriv]
  field_simp
  ring

end Schwarzian

end LinearEquation

/-! ## Uniqueness from the Schwarzian and a `2`-jet -/

/-- First-order uniqueness with zero initial value: if `u' = A u` on a preconnected open set
and `u z₀ = 0`, then `u = 0`. This is `eqOn_of_hasDerivAt_clm_apply_add` with scalar
coefficient `A`. -/
private theorem eqOn_of_deriv_eq_mul_of_eq_zero {U : Set ℂ} {z₀ : ℂ} {u A : ℂ → ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hu_an : AnalyticOnNhd ℂ u U) (hA_an : AnalyticOnNhd ℂ A U)
    (hODE : ∀ z ∈ U, deriv u z = A z * u z) (hu0 : u z₀ = 0) :
    Set.EqOn u (fun _ : ℂ => (0 : ℂ)) U := by
  let Aclm : ℂ → ℂ →L[ℂ] ℂ := fun z => ContinuousLinearMap.mul ℂ ℂ (A z)
  have hAclm : AnalyticAt ℂ Aclm z₀ :=
    ((ContinuousLinearMap.mul ℂ ℂ).analyticAt (A z₀)).comp (hA_an z₀ hz₀)
  have hu_ode : ∀ᶠ z in 𝓝 z₀, HasDerivAt u (Aclm z (u z) + (0 : ℂ)) z := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    have hd : HasDerivAt u (deriv u z) z := (hu_an z hz).differentiableAt.hasDerivAt
    rw [hODE z hz] at hd
    simpa [Aclm] using hd
  have hzero_ode : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun _ : ℂ => (0 : ℂ))
      (Aclm z ((fun _ : ℂ => (0 : ℂ)) z) + (0 : ℂ)) z := by
    exact Filter.Eventually.of_forall fun z => by
      simpa [Aclm] using hasDerivAt_const (x := z) (c := (0 : ℂ))
  exact eqOn_of_hasDerivAt_clm_apply_add (A := Aclm) (b := (0 : ℂ → ℂ)) hU hUc hz₀ hAclm
    hu_an.differentiableOn (differentiableOn_const (0 : ℂ)) hu_ode hzero_ode hu0

/-- Two holomorphic functions with nonvanishing derivatives on a preconnected open set, equal
Schwarzians and equal logarithmic derivatives of their derivatives at one point have equal
logarithmic derivatives of their derivatives on the whole set. -/
private theorem eqOn_logDeriv_deriv_of_schwarzian_eq {f g : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hfn : ∀ z ∈ U, deriv f z ≠ 0) (hgn : ∀ z ∈ U, deriv g z ≠ 0)
    (hS : Set.EqOn (schwarzian f) (schwarzian g) U)
    (hP0 : logDeriv (deriv f) z₀ = logDeriv (deriv g) z₀) :
    Set.EqOn (logDeriv (deriv f)) (logDeriv (deriv g)) U := by
  have hf_diff : DifferentiableOn ℂ f U := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hfn z hz)).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hgn z hz)).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU
  let Pf : ℂ → ℂ := logDeriv (deriv f)
  let Pg : ℂ → ℂ := logDeriv (deriv g)
  have hPf_an : AnalyticOnNhd ℂ Pf U := fun z hz =>
    AnalyticAt.logDeriv ((hf_an z hz).deriv) (hfn z hz)
  have hPg_an : AnalyticOnNhd ℂ Pg U := fun z hz =>
    AnalyticAt.logDeriv ((hg_an z hz).deriv) (hgn z hz)
  let u : ℂ → ℂ := fun z => Pg z - Pf z
  have hu_an : AnalyticOnNhd ℂ u U := fun z hz => (hPg_an z hz).sub (hPf_an z hz)
  let A : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (Pg z + Pf z)
  have hA_an : AnalyticOnNhd ℂ A U := fun z hz =>
    analyticAt_const.mul ((hPg_an z hz).add (hPf_an z hz))
  -- The difference of the pre-Schwarzians satisfies the first-order linear equation `u' = A u`.
  have hODE : ∀ z ∈ U, deriv u z = A z * u z := by
    intro z hz
    have hPfz := hPf_an z hz
    have hPgz := hPg_an z hz
    have hSf := schwarzian_eq_deriv_logDeriv_deriv_sub (f := f) (x := z) (hf_an z hz) (hfn z hz)
    have hSg := schwarzian_eq_deriv_logDeriv_deriv_sub (f := g) (x := z) (hg_an z hz) (hgn z hz)
    have hdiff : deriv u z = deriv Pg z - deriv Pf z := by
      change deriv (Pg - Pf) z = deriv Pg z - deriv Pf z
      exact deriv_sub hPgz.differentiableAt hPfz.differentiableAt
    have hSdiff : deriv Pg z - deriv Pf z = (Pg z ^ 2 - Pf z ^ 2) / 2 := by
      have h := hS hz
      rw [hSf, hSg] at h
      linear_combination -h
    calc
      deriv u z = deriv Pg z - deriv Pf z := hdiff
      _ = (Pg z ^ 2 - Pf z ^ 2) / 2 := hSdiff
      _ = A z * u z := by
        simp only [A, u]
        ring
  have hu0 : u z₀ = 0 := by
    simp only [u, Pf, Pg, hP0, sub_self]
  -- Uniqueness of the first-order equation with zero initial value gives `u = 0` on `U`.
  have hu_zero : Set.EqOn u (fun _ : ℂ => (0 : ℂ)) U :=
    eqOn_of_deriv_eq_mul_of_eq_zero hU hUc hz₀ hu_an hA_an hODE hu0
  intro z hz
  have hz0 := hu_zero hz
  have hz0' : Pg z - Pf z = 0 := by simpa [u] using hz0
  exact (sub_eq_zero.mp hz0').symm

/-- **Uniqueness for the Schwarzian equation with a matched `2`-jet.** If `f` and `g` are
holomorphic with nonvanishing derivatives on a connected open set `U`, have the same Schwarzian
on `U`, and have the same value, first derivative and second derivative at `z₀ ∈ U`, then
`f = g` on `U`. -/
theorem eqOn_of_schwarzian_eq_of_jet_two {f g : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hfn : ∀ z ∈ U, deriv f z ≠ 0) (hgn : ∀ z ∈ U, deriv g z ≠ 0)
    (hS : Set.EqOn (schwarzian f) (schwarzian g) U)
    (h0 : f z₀ = g z₀) (h1 : deriv f z₀ = deriv g z₀)
    (h2 : deriv (deriv f) z₀ = deriv (deriv g) z₀) :
    Set.EqOn f g U := by
  have hlog : Set.EqOn (logDeriv (deriv f)) (logDeriv (deriv g)) U := by
    refine eqOn_logDeriv_deriv_of_schwarzian_eq hU hUc hz₀ hfn hgn hS ?_
    simp only [logDeriv_apply, h1, h2]
  obtain ⟨a, _, b, hab⟩ :=
    (exists_eqOn_const_mul_add_iff_logDeriv_deriv_eqOn hU hUc hfn hgn).mpr hlog
  have hderiv_a : deriv f z₀ = a * deriv g z₀ := by
    have hd := hab.deriv hU hz₀
    simpa [deriv_const_mul_field] using hd
  have ha1 : a = 1 := by
    have hdg : deriv g z₀ ≠ 0 := hgn z₀ hz₀
    have hEq : a * deriv g z₀ = deriv g z₀ := by
      rw [← hderiv_a, h1]
    field_simp [hdg] at hEq
    exact hEq
  have hb0 : b = 0 := by
    have hval := hab hz₀
    rw [ha1] at hval
    linear_combination -hval + h0
  intro z hz
  have hval := hab hz
  rw [ha1, hb0] at hval
  simpa using hval

end TauCeti
