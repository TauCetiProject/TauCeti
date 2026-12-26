/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
public import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
public import TauCeti.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Uniqueness for the Schwarzian differential equation

Two holomorphic functions with nonvanishing derivatives on a connected open domain, the same
Schwarzian derivative, and the same `2`-jet at one point are equal on the whole domain. The proof
uses the difference of their pre-Schwarzian derivatives, which satisfies a first-order linear ODE
(and hence a second-order linear ODE) with zero initial data, and the rigidity of the
pre-Schwarzian derivative.
-/

public noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

namespace TauCeti

/-- **Uniqueness for the Schwarzian equation with a matched `2`-jet.** If `f` and `g` are
holomorphic with nonvanishing derivatives on a connected open set `U`, have the same Schwarzian
on `U`, and have the same value, first derivative and second derivative at `z₀ ∈ U`, then
`f = g` on `U`. -/
theorem eqOn_of_schwarzian_eq_of_jet_two {f g : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfn : ∀ z ∈ U, deriv f z ≠ 0) (hgn : ∀ z ∈ U, deriv g z ≠ 0)
    (hS : Set.EqOn (schwarzian f) (schwarzian g) U)
    (h0 : f z₀ = g z₀) (h1 : deriv f z₀ = deriv g z₀)
    (h2 : deriv (deriv f) z₀ = deriv (deriv g) z₀) :
    Set.EqOn f g U := by
  let Pf : ℂ → ℂ := logDeriv (deriv f)
  let Pg : ℂ → ℂ := logDeriv (deriv g)
  have hPf_an : AnalyticOnNhd ℂ Pf U := fun z hz => (hf z hz).deriv.logDeriv (hfn z hz)
  have hPg_an : AnalyticOnNhd ℂ Pg U := fun z hz => (hg z hz).deriv.logDeriv (hgn z hz)
  let u : ℂ → ℂ := fun z => Pg z - Pf z
  have hu_an : AnalyticOnNhd ℂ u U := fun z hz => (hPg_an z hz).sub (hPf_an z hz)
  have hu_diff : DifferentiableOn ℂ u U := hu_an.differentiableOn
  let A : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (Pg z + Pf z)
  have hA_an : AnalyticOnNhd ℂ A U := fun z hz =>
    analyticAt_const.mul ((hPg_an z hz).add (hPf_an z hz))
  have hODE : ∀ z ∈ U, deriv u z = A z * u z := by
    intro z hz
    have hPfz := hPf_an z hz
    have hPgz := hPg_an z hz
    have hSf := schwarzian_eq_deriv_logDeriv_deriv_sub (f := f) (x := z) (hf z hz) (hfn z hz)
    have hSg := schwarzian_eq_deriv_logDeriv_deriv_sub (f := g) (x := z) (hg z hz) (hgn z hz)
    have hdiff : deriv u z = deriv Pg z - deriv Pf z := by
      have hfun : u = Pg - Pf := rfl
      rw [hfun, deriv_sub hPgz.differentiableAt hPfz.differentiableAt]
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
    simp only [u, Pf, Pg, logDeriv_apply]
    rw [h1, h2]
    ring
  have hdu0 : deriv u z₀ = deriv (fun _ : ℂ => (0 : ℂ)) z₀ := by
    rw [hODE z₀ hz₀, hu0, mul_zero]
    simp
  have hu2 : ∀ z ∈ U, deriv (deriv u) z = deriv A z * u z + A z * deriv u z := by
    intro z hz
    have hAu : HasDerivAt (fun w => A w * u w)
        (deriv A z * u z + A z * deriv u z) z :=
      (hA_an z hz).differentiableAt.hasDerivAt.mul (hu_an z hz).differentiableAt.hasDerivAt
    have hev : deriv u =ᶠ[𝓝 z] fun w => A w * u w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hODE w hw
    rw [Filter.EventuallyEq.deriv_eq hev, hAu.deriv]
  have hode : ∀ᶠ z in 𝓝 z₀,
      deriv (deriv u) z + (-A z) * deriv u z + (-deriv A z) * u z =
        deriv (deriv (fun _ : ℂ => (0 : ℂ))) z + (-A z) * deriv (fun _ : ℂ => (0 : ℂ)) z +
          (-deriv A z) * (fun _ : ℂ => (0 : ℂ)) z := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    rw [hu2 z hz]
    simp
  have hu_zero : Set.EqOn u 0 U :=
    eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq hU hUc hz₀
      (hA_an z₀ hz₀).neg (hA_an z₀ hz₀).deriv.neg hu_diff
      (differentiableOn_const (0 : ℂ)) hode hu0 hdu0
  have hPf_eq : Set.EqOn Pf Pg U := by
    intro z hz
    have hz0 := hu_zero hz
    change Pg z - Pf z = 0 at hz0
    exact (sub_eq_zero.mp hz0).symm
  have hlog : Set.EqOn (logDeriv (deriv f)) (logDeriv (deriv g)) U := by
    simpa only [Pf, Pg] using hPf_eq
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
