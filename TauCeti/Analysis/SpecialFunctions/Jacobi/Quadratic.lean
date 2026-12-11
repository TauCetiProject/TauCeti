/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.QuadraticTransformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.JacobiFunction

/-!
# The quadratic transformation of Jacobi functions and the zonal `SU(1,1)` case

The Jacobi function `φ_λ^{(α,β)}(t) = F((ρ + iλ)/2, (ρ − iλ)/2; α + 1; −sinh² t)`,
`ρ = α + β + 1` (`Complex.jacobiFunction`), satisfies the quadratic transformation

`φ_λ^{(α,−1/2)}(t) = φ_{2λ}^{(α,α)}(t/2)`

for all complex `α`, `λ` and real `t` (`Complex.jacobiFunction_quadratic`). It is the quadratic
transformation `F(a, b; a + b + 1/2; 4z(1 − z)) = F(2a, 2b; a + b + 1/2; z)` (DLMF 15.8.18) read at
`z = −sinh²(t/2)`, where `4z(1 − z) = −sinh² t`: main proves it near `z = 0`, which gives the
identity for small `t`, and both sides are real analytic in `t`, so it holds on the whole line.
When `α + 1` is a pole of `Γ` both sides are the junk value `0`.

At `α = 0` the Jacobi function is a zonal matrix element of `SU(1,1)`:
`φ_λ^{(0,0)}(t) = 𝔓^{−1/2+iλ/2}_{00}(cosh 2t)`
(`Complex.jacobiFunction_zero_zero_eq_boostMatrixElement`), the case `m = n = 0` of
`TauCeti.SU11.boostMatrixElement_eq_jacobiFunction`, and with the quadratic transformation
`φ_λ^{(0,−1/2)}(t) = 𝔓^{−1/2+iλ}_{00}(cosh t)`, the conical function `P_{−1/2+iλ}(cosh t)`
(`Complex.jacobiFunction_zero_neg_one_half_eq_boostMatrixElement`).

## Main results

* `Complex.jacobiFunction_quadratic`: `φ_λ^{(α,−1/2)}(t) = φ_{2λ}^{(α,α)}(t/2)`.
* `Complex.jacobiFunction_zero_zero_eq_boostMatrixElement`:
  `φ_λ^{(0,0)}(t) = 𝔓^{−1/2+iλ/2}_{00}(cosh 2t)`.
* `Complex.jacobiFunction_zero_neg_one_half_eq_boostMatrixElement`:
  `φ_λ^{(0,−1/2)}(t) = 𝔓^{−1/2+iλ}_{00}(cosh t)`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 15.8.18 and 15.9.11.
* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*, in
  *Special Functions: Group Theoretical Aspects and Applications*, Reidel, 1984, §2.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.4.1.

The proofs adapt `SFVK.RankOne.jacobiFunction_quadratic` and
`SFVK.RankOne.jacobiFunction_zero_zero_eq_boostMatrixElement` of B. Braams, `lean-SFVK`
(`SFVK/RankOne/JacobiIdentities.lean`), <https://github.com/bjbraams/lean-SFVK>.
-/

public section

open Filter Topology

namespace Complex

/-- **Quadratic transformation of Jacobi functions**: `φ_λ^{(α,−1/2)}(t) = φ_{2λ}^{(α,α)}(t/2)`
for all complex `α`, `λ` and real `t`. When `α + 1` is a pole of `Γ` both sides are the junk
value `0`. -/
theorem jacobiFunction_quadratic (α lam : ℂ) (t : ℝ) :
    jacobiFunction α (-1 / 2) lam t = jacobiFunction α α (2 * lam) (t / 2) := by
  by_cases hα : ∀ k : ℕ, α + 1 ≠ -k
  swap
  · push Not at hα
    obtain ⟨k, hk⟩ := hα
    simp only [jacobiFunction_def, hk, Gamma_neg_nat_eq_zero, zero_mul, mul_zero]
  -- Both sides are real analytic in `t`; it suffices that they agree near `0`.
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := jacobiFunction α (-1 / 2) lam) (g := fun s : ℝ ↦ jacobiFunction α α (2 * lam) (s / 2))
    (fun s _ ↦ analyticAt_jacobiFunction _ _ _ s)
    (fun s _ ↦ (analyticAt_jacobiFunction α α (2 * lam) (s / 2)).comp
      (f := fun s : ℝ ↦ s / 2) (by fun_prop (disch := norm_num)))
    isPreconnected_univ (Set.mem_univ 0) ?_ (Set.mem_univ t)
  set a := (α + -1 / 2 + 1 + I * lam) / 2
  set b := (α + -1 / 2 + 1 - I * lam) / 2
  have hab : a + b + 1 / 2 = α + 1 := by simp only [a, b]; ring
  have hc : ∀ k : ℕ, (k : ℂ) ≠ -(a + b + 1 / 2) := fun k h ↦ hα k (by rw [← hab, h, neg_neg])
  -- DLMF 15.8.18 near `z = 0`, composed with `z = −sinh²(s/2) → 0`.
  have hz : Tendsto (fun s : ℝ ↦ -((Real.sinh (s / 2) : ℂ)) ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ ↦ -((Real.sinh (s / 2) : ℂ)) ^ 2 := by fun_prop
    simpa using this.tendsto 0
  have hq := (TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq hc).comp_tendsto hz
  have hsmall (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0) :
      ∀ᶠ s in 𝓝 (0 : ℝ), ‖(Real.sinh (u s) : ℂ) ^ 2‖ < 1 := by
    have : Continuous fun s ↦ ‖(Real.sinh (u s) : ℂ) ^ 2‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simp [hu0])
  filter_upwards [hq, hsmall id continuous_id rfl,
    hsmall (· / 2) (continuous_id.div_const 2) (zero_div 2)] with s hs h1 h2
  simp only [Function.comp_apply] at hs
  have harg : 4 * -((Real.sinh (s / 2) : ℂ)) ^ 2 * (1 - -((Real.sinh (s / 2) : ℂ)) ^ 2) =
      -(Real.sinh s : ℂ) ^ 2 := by
    have h : 4 * -Real.sinh (s / 2) ^ 2 * (1 - -Real.sinh (s / 2) ^ 2) = -Real.sinh s ^ 2 := by
      have hsd : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by
        rw [← Real.sinh_two_mul, mul_div_cancel₀ s two_ne_zero]
      rw [hsd, mul_pow, mul_pow, Real.cosh_sq']
      ring
    exact_mod_cast h
  rw [jacobiFunction_eq_Gamma_mul_regularizedGaussHGFun _ _ _ (by simpa using h1),
    jacobiFunction_eq_Gamma_mul_regularizedGaussHGFun _ _ _ h2,
    Gamma_mul_regularizedGaussHGFun hα, Gamma_mul_regularizedGaussHGFun hα, ← harg, ← hab]
  convert hs using 2 <;> simp only [a, b] <;> ring

/-- **The zonal `SU(1,1)` case**: `φ_λ^{(0,0)}(t) = 𝔓^{−1/2+iλ/2}_{00}(cosh 2t)`. -/
theorem jacobiFunction_zero_zero_eq_boostMatrixElement (lam : ℂ) (t : ℝ) :
    jacobiFunction 0 0 lam t =
      TauCeti.SU11.boostMatrixElement (-1 / 2 + I * lam / 2) 0 0 (2 * t) := by
  have h := TauCeti.SU11.boostMatrixElement_eq_jacobiFunction (-1 / 2 + I * lam / 2) 0 0 (2 * t)
  have hlam : I * (2 * (-1 / 2 + I * lam / 2) + 1) = -lam := by
    linear_combination lam * I_mul_I
  simp only [CharP.cast_eq_zero, add_zero, mul_zero, ofReal_zero, neg_zero, cpow_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero, Polynomial.eval_one,
    mul_one, one_mul, hlam, jacobiFunction_neg_spectral] at h
  rw [h, mul_div_cancel_left₀ t two_ne_zero]

/-- **The conical function as a Jacobi function**: `φ_λ^{(0,−1/2)}(t) = 𝔓^{−1/2+iλ}_{00}(cosh t)`,
the zonal case combined with the quadratic transformation. -/
theorem jacobiFunction_zero_neg_one_half_eq_boostMatrixElement (lam : ℂ) (t : ℝ) :
    jacobiFunction 0 (-1 / 2) lam t =
      TauCeti.SU11.boostMatrixElement (-1 / 2 + I * lam) 0 0 t := by
  rw [jacobiFunction_quadratic, jacobiFunction_zero_zero_eq_boostMatrixElement,
    mul_div_cancel₀ t two_ne_zero, show I * (2 * lam) / 2 = I * lam by ring]

end Complex
