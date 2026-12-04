/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
public import TauCeti.Analysis.SpecialFunctions.Lame.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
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
`x = sn²(u, k)` (DLMF 29.2.2 and 31.7.5). It uses `hasDerivAt_deriv_comp` and
`Real.hasDerivAt_deriv_jacobiSn_sq`; `IsHeunSolutionOn.lame_algebraic_form` applies the
equivalence to local Heun solutions.
-/

open Filter Function
open scoped Topology

namespace TauCeti

open TauCeti.Real (jacobiSn)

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
  let d := x * (x - 1) * (x - m⁻¹)
  let c := 4 * m * d
  let p := 1 / 2 / x + 1 / 2 / (x - 1) + 1 / 2 / (x - m⁻¹)
  let q := (-(ν : ℂ) / 2 * ((↑ν + 1) / 2) * x + m⁻¹ * h / 4) / d
  have hm : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk₀)
  have hx₀ : x ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hu₀)
  have hx₁ : x - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hu₁)
  have hxa : x - m⁻¹ ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
    have hc : m * x = 1 := by rw [heq, mul_inv_cancel₀ hm]
    dsimp only [m, x, φ] at hc
    exact (ne_of_lt (sub_pos.mp (Real.one_sub_sq_mul_jacobiSn_sq_pos hk u))) (by exact_mod_cast hc)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero hx₀ hx₁) hxa
  have hφ (v : ℝ) := (Real.hasDerivAt_jacobiSn_sq hk v).ofReal_comp
  have hφ' : deriv φ = fun v ↦ (↑(deriv (fun t ↦ jacobiSn k t ^ 2) v) : ℂ) :=
    funext fun v ↦ by rw [(hφ v).deriv, (Real.hasDerivAt_jacobiSn_sq hk v).deriv]
  have h₂ : HasDerivAt (deriv φ) (2 * (1 - 2 * (1 + m) * x + 3 * m * x ^ 2)) u := by
    rw [hφ']
    simpa only [m, x, φ, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Real.hasDerivAt_deriv_jacobiSn_sq hk u).ofReal_comp
  have hchain := hasDerivAt_deriv_comp (φ := φ) (.of_forall fun v ↦ (hφ v).differentiableAt)
    (((hφ u).continuousAt.eventually hw.eventually_analyticAt).mono fun _ hv ↦ hv.differentiableAt)
    h₂.differentiableAt hw.deriv.differentiableAt
  have hsq : deriv φ u ^ 2 = c := by
    rw [(hφ u).deriv, ← Complex.ofReal_pow, mul_pow, Real.jacobiCn_mul_jacobiDn_sq hk.le]
    push_cast [c, d, x, φ]
    field [c, d, m, hm]
  have hcoef : 2 * (1 - 2 * (1 + m) * x + 3 * m * x ^ 2) = c * p := by
    have hsum : d * p = ((x - 1) * (x - m⁻¹) + x * (x - m⁻¹) + x * (x - 1)) / 2 := by
      dsimp only [d, p]
      generalize m⁻¹ = a at hxa ⊢
      field_simp [hx₀, hx₁, hxa]
    simp only [c, mul_assoc (4 * m), hsum]
    field [hm]
  have hpot : (h + ↑(lamePotential ν k u) : ℂ) = c * q := by
    dsimp only [c, q]
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hd, lamePotential_def]
    push_cast [x, φ, m]
    field [m, hm]
  have hderiv : deriv (deriv fun v ↦ w (φ v)) u =
      c * deriv (deriv w) x + (c * p) * deriv w x := by
    simpa only [smul_eq_mul, h₂.deriv, hsq, hcoef] using hchain.deriv
  have hscaled : deriv (deriv fun v ↦ w (φ v)) u + (h + ↑(lamePotential ν k u)) * w x =
      c * (deriv (deriv w) x + p * deriv w x + q * w x) := by
    rw [hderiv, hpot]
    ring
  rw [hscaled, mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero (by norm_num) hm) hd)]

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
