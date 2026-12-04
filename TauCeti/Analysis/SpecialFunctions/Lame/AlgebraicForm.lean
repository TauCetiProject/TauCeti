/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
public import TauCeti.Analysis.SpecialFunctions.Lame.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The algebraic form of Lamé's equation

`lame_algebraic_form_iff` relates the Jacobi equation with coefficient `lamePotential` to
the Heun equation underlying `IsHeunSolutionOn`, via the real Jacobi coordinate
`x = sn²(u, k)` (DLMF 29.2.2 and 31.7.5).
-/

open Filter Function
open scoped Topology

namespace TauCeti

open TauCeti.Real (jacobiSn)

private theorem deriv_deriv_comp_jacobiSn_pow_two {k u : ℝ} (hk : k ^ 2 < 1)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w ↑(jacobiSn k u ^ 2)) :
    deriv (deriv fun v ↦ w ↑(jacobiSn k v ^ 2)) u =
      deriv (fun v ↦ (↑(jacobiSn k v ^ 2) : ℂ)) u ^ 2 *
        deriv (deriv w) ↑(jacobiSn k u ^ 2) +
      (2 * (1 - 2 * (1 + (k : ℂ) ^ 2) * ↑(jacobiSn k u ^ 2) +
        3 * (k : ℂ) ^ 2 * (↑(jacobiSn k u ^ 2) : ℂ) ^ 2)) * deriv w ↑(jacobiSn k u ^ 2) := by
  let φ : ℝ → ℂ := fun v ↦ ↑(jacobiSn k v ^ 2)
  have hs (v : ℝ) := Real.hasDerivAt_jacobiSn hk v
  have hφ (v : ℝ) : HasDerivAt φ
      (↑(2 * jacobiSn k v * (Real.jacobiCn k v * Real.jacobiDn k v)) : ℂ) v := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using ((hs v).fun_pow 2).ofReal_comp
  have hnear : deriv (w ∘ φ) =ᶠ[𝓝 u] fun v ↦ deriv w (φ v) * deriv φ v := by
    filter_upwards [(hφ u).continuousAt.eventually hw.eventually_analyticAt] with v hv
    simpa only [smul_eq_mul, mul_comm, (hφ v).deriv] using
      (hv.differentiableAt.hasDerivAt.scomp v (hφ v)).deriv
  have h₂real : HasDerivAt (deriv φ)
      ((2 * (1 - 2 * (1 + k ^ 2) * jacobiSn k u ^ 2 +
        3 * k ^ 2 * (jacobiSn k u ^ 2) ^ 2) : ℝ) : ℂ) u := by
    have hfun : deriv φ =
        fun v ↦ ((2 * jacobiSn k v * (Real.jacobiCn k v * Real.jacobiDn k v) : ℝ) : ℂ) :=
      funext fun v ↦ (hφ v).deriv
    rw [hfun]
    have h := ((hs u).const_mul 2).mul (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk u)
    convert h.ofReal_comp using 2
    have hsq := Real.deriv_jacobiSn_sq hk u
    rw [(hs u).deriv] at hsq
    linear_combination -2 * hsq
  have h₂ : HasDerivAt (deriv φ)
      (2 * (1 - 2 * (1 + (k : ℂ) ^ 2) * φ u + 3 * (k : ℂ) ^ 2 * (φ u) ^ 2)) u := by
    simpa only [φ, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] using
      h₂real
  have hw' : HasDerivAt (deriv w) (deriv (deriv w) (φ u)) (φ u) :=
    hw.deriv.differentiableAt.hasDerivAt
  have hd := ((hw'.scomp u (hφ u).differentiableAt.hasDerivAt).mul h₂).congr_of_eventuallyEq hnear
  -- Match the composition in the chain rule rather than the pointwise lambda.
  calc
    deriv (deriv (w ∘ φ)) u = _ := hd.deriv
    _ = _ := by simp only [smul_eq_mul, Function.comp_apply]; ring

/-- Under `x = sn²(u, k)`, the Jacobi form of Lamé's equation is equivalent to Heun's
equation with `a = k⁻²`, `q = -ah/4`, `α = -ν/2`, `β = (ν + 1)/2`, and
`γ = δ = ε = 1/2` (DLMF 29.2.2, 31.7.5). The equivalence holds for a holomorphic
function at `x` away from the finite singularities, for a nonzero real modulus
with `k² < 1`. -/
public theorem lame_algebraic_form_iff {k u : ℝ} (hk : k ^ 2 < 1) (hk₀ : k ≠ 0)
    (hu₀ : jacobiSn k u ≠ 0) (hu₁ : jacobiSn k u ^ 2 ≠ 1) (ν : ℝ) (h : ℂ)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w ((jacobiSn k u ^ 2 : ℝ) : ℂ)) :
    deriv (deriv fun v ↦ w ((jacobiSn k v ^ 2 : ℝ) : ℂ)) u +
      (h + ↑(lamePotential ν k u)) * w ((jacobiSn k u ^ 2 : ℝ) : ℂ) = 0 ↔
    deriv (deriv w) ((jacobiSn k u ^ 2 : ℝ) : ℂ) +
      (1 / 2 / ↑(jacobiSn k u ^ 2) + 1 / 2 / (↑(jacobiSn k u ^ 2) - 1) +
        1 / 2 / (↑(jacobiSn k u ^ 2) - ((k : ℂ) ^ 2)⁻¹)) * deriv w ↑(jacobiSn k u ^ 2) +
      ((-(ν : ℂ) / 2) * ((↑ν + 1) / 2) * ↑(jacobiSn k u ^ 2) +
        ((k : ℂ) ^ 2)⁻¹ * h / 4) /
        (↑(jacobiSn k u ^ 2) * (↑(jacobiSn k u ^ 2) - 1) *
          (↑(jacobiSn k u ^ 2) - ((k : ℂ) ^ 2)⁻¹)) * w ((jacobiSn k u ^ 2 : ℝ) : ℂ) = 0 := by
  let φ : ℝ → ℂ := fun v ↦ ↑(jacobiSn k v ^ 2)
  let x := φ u
  let m := (k : ℂ) ^ 2
  have hm : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk₀)
  have hx₀ : x ≠ 0 := fun hz ↦
    pow_ne_zero 2 hu₀ (by dsimp only [x, φ] at hz; exact_mod_cast hz)
  have hx₁ : x - 1 ≠ 0 := sub_ne_zero.mpr fun hz ↦
    hu₁ (by dsimp only [x, φ] at hz; exact_mod_cast hz)
  have hxa : x - m⁻¹ ≠ 0 := by
    intro heq
    have hc : m * x = 1 := by rw [sub_eq_zero.mp heq, mul_inv_cancel₀ hm]
    have hr : k ^ 2 * jacobiSn k u ^ 2 = 1 := by
      have hc' : (k : ℂ) ^ 2 * ↑(jacobiSn k u ^ 2) = 1 := hc
      exact_mod_cast hc'
    exact (ne_of_lt (sub_pos.mp (Real.one_sub_sq_mul_jacobiSn_sq_pos hk u))) hr
  have hchain := deriv_deriv_comp_jacobiSn_pow_two hk hw
  have hsq : deriv φ u ^ 2 = 4 * m * (x * (x - 1) * (x - m⁻¹)) := by
    have hd := (Real.hasDerivAt_jacobiSn hk u).fun_pow 2 |>.ofReal_comp
    have hr : (Real.jacobiCn k u * Real.jacobiDn k u) ^ 2 =
        (1 - jacobiSn k u ^ 2) * (1 - k ^ 2 * jacobiSn k u ^ 2) := by
      rw [← (Real.hasDerivAt_jacobiSn hk u).deriv, Real.deriv_jacobiSn_sq hk]
    rw [hd.deriv, ← Complex.ofReal_pow, mul_pow, hr]
    push_cast [x, φ]
    field [m, hm]
  have hcoef : 2 * (1 - 2 * (1 + m) * x + 3 * m * x ^ 2) =
      4 * m * (x * (x - 1) * (x - m⁻¹)) *
        (1 / 2 / x + 1 / 2 / (x - 1) + 1 / 2 / (x - m⁻¹)) := by
    have hsum : (x * (x - 1) * (x - m⁻¹)) *
        (1 / 2 / x + 1 / 2 / (x - 1) + 1 / 2 / (x - m⁻¹)) =
          ((x - 1) * (x - m⁻¹) + x * (x - m⁻¹) + x * (x - 1)) / 2 := by
      generalize m⁻¹ = a at hxa ⊢
      field_simp [hx₀, hx₁, hxa]
    rw [mul_assoc (4 * m), hsum]
    field [hm]
  have hpot : (h + ↑(lamePotential ν k u) : ℂ) =
      4 * m * (x * (x - 1) * (x - m⁻¹)) *
        ((-(ν : ℂ) / 2 * ((↑ν + 1) / 2) * x + m⁻¹ * h / 4) /
          (x * (x - 1) * (x - m⁻¹))) := by
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero hx₀ hx₁) hxa),
      lamePotential_def]
    push_cast [x, φ, m]
    field [m, hm]
  let c := 4 * m * (x * (x - 1) * (x - m⁻¹))
  rw [hchain, hsq, hcoef, hpot]
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm)
    (mul_ne_zero (mul_ne_zero hx₀ hx₁) hxa)
  conv_rhs => rw [← mul_eq_zero_iff_left hc]
  dsimp only [c, x, φ, m]
  ring_nf

/-- A local Heun solution with the Lamé parameters pulls back along `sn²(u, k)` to
a solution of the Jacobi equation when its domain contains a neighborhood of `sn²(u, k)`
and this point is not a finite singularity (DLMF 29.2.2, 31.7.5). -/
public theorem IsHeunSolutionOn.lame_algebraic_form {k u ν : ℝ} {h : ℂ}
    {w : ℂ → ℂ} {U : Set ℂ}
    (hw : IsHeunSolutionOn ((k : ℂ) ^ 2)⁻¹ (-((k : ℂ) ^ 2)⁻¹ * h / 4)
      (-(ν : ℂ) / 2) ((↑ν + 1) / 2) (1 / 2) (1 / 2) w U)
    (hk : k ^ 2 < 1) (hk₀ : k ≠ 0) (hu₀ : jacobiSn k u ≠ 0)
    (hu₁ : jacobiSn k u ^ 2 ≠ 1) (hU : U ∈ 𝓝 (↑(jacobiSn k u ^ 2) : ℂ)) :
    deriv (deriv fun v ↦ w ↑(jacobiSn k v ^ 2)) u +
      (h + ↑(lamePotential ν k u)) * w ↑(jacobiSn k u ^ 2) = 0 := by
  have hε : heunEps (-(ν : ℂ) / 2) ((↑ν + 1) / 2) (1 / 2) (1 / 2) = 1 / 2 := by
    linear_combination add_add_heunEps (-(ν : ℂ) / 2) ((↑ν + 1) / 2) (1 / 2) (1 / 2)
  apply (lame_algebraic_form_iff hk hk₀ hu₀ hu₁ ν h (hw.differentiableOn.analyticAt hU)).2
  have heq := hw.eq (mem_of_mem_nhds hU)
  rw [hε] at heq
  simpa only [neg_mul, neg_div, sub_neg_eq_add] using heq

end TauCeti
