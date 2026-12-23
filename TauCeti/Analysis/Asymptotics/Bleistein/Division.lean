/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# Bleistein's division by `t ^ 2 - ζ`

In Bleistein's method for integrals with two coalescing saddle points `±√ζ`, the amplitude `φ` is
split as `φ t = a + t • b + (t ^ 2 - ζ) • ψ t`: the linear part `a + t • b` interpolates `φ` at the
two square roots of `ζ` (at the double root `0`, when `ζ = 0`, it is the first-order Taylor
polynomial of `φ`), and the quotient `ψ` is again holomorphic. Iterating the division with `ψ′` in
place of `φ` produces the coefficients of the uniform Airy-type expansion.

## Main results

* `TauCeti.exists_bleistein_division`: a function holomorphic on an open set `U ⊆ ℂ`, with values
  in a complex Banach space, is `a + t • b + (t ^ 2 - ζ) • ψ t` with `ψ` holomorphic on `U`; the
  identity holds for every `t`.
* `TauCeti.bleistein_division_unique`: if `U` contains both square roots of `ζ`, then `a`, `b` and
  `ψ` (on `U`) are determined by the function on `U`, among all `ψ` continuous on `U`.
* `TauCeti.exists_unique_bleistein_division`: the scalar statement, existence and uniqueness
  together, in the form `a + b * t + (t ^ 2 - ζ) * ψ t`.

The quotient is the double divided difference `dslope (dslope φ r) (-r)` for a square root `r` of
`ζ`, holomorphic on `U` by `AnalyticOnNhd.dslope`.

## References

* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, Boston, 1989 (SIAM Classics
  reprint 2001), Chapter VII, §4, (4.15) and (4.19)–(4.20), pp. 368–369.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Bleistein's division, existence.** If `φ` is holomorphic on an open set `U`, then
`φ t = a + t • b + (t ^ 2 - ζ) • ψ t` for all `t : ℂ`, with `ψ` holomorphic on `U`. No condition
on the position of the square roots of `ζ` relative to `U` is needed; uniqueness
(`TauCeti.bleistein_division_unique`) needs both of them in `U`. -/
theorem exists_bleistein_division [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) (ζ : ℂ)
    {φ : ℂ → E} (hφ : DifferentiableOn ℂ φ U) :
    ∃ (a b : E) (ψ : ℂ → E), DifferentiableOn ℂ ψ U ∧
      ∀ t, φ t = a + t • b + (t ^ 2 - ζ) • ψ t := by
  obtain ⟨r, rfl⟩ : ∃ r : ℂ, r ^ 2 = ζ := ⟨_, Complex.cpow_nat_inv_pow ζ two_ne_zero⟩
  refine ⟨φ r - r • dslope φ r (-r), dslope φ r (-r), dslope (dslope φ r) (-r),
    (((hφ.analyticOnNhd hU).dslope r).dslope (-r)).differentiableOn, fun t ↦ ?_⟩
  linear_combination (norm := module)
    -(sub_smul_dslope φ r t) - (t - r) • sub_smul_dslope (dslope φ r) (-r) t

/-- **Bleistein's division, uniqueness.** If `a + t • b + (t ^ 2 - ζ) • ψ t` and
`a' + t • b' + (t ^ 2 - ζ) • ψ' t` agree on an open set `U` containing both square roots of `ζ`,
with `ψ` and `ψ'` continuous on `U`, then `a = a'`, `b = b'` and `ψ = ψ'` on `U`. -/
theorem bleistein_division_unique {U : Set ℂ} (hU : IsOpen U) {ζ : ℂ}
    (hroots : ∀ t, t ^ 2 = ζ → t ∈ U) {a b a' b' : E} {ψ ψ' : ℂ → E}
    (hψ : ContinuousOn ψ U) (hψ' : ContinuousOn ψ' U)
    (h : ∀ t ∈ U, a + t • b + (t ^ 2 - ζ) • ψ t = a' + t • b' + (t ^ 2 - ζ) • ψ' t) :
    a = a' ∧ b = b' ∧ EqOn ψ ψ' U := by
  obtain ⟨r, rfl⟩ : ∃ r : ℂ, r ^ 2 = ζ := ⟨_, Complex.cpow_nat_inv_pow ζ two_ne_zero⟩
  have hr : r ∈ U := hroots r rfl
  have hr' : -r ∈ U := hroots (-r) (neg_sq r)
  have h₁ : a + r • b = a' + r • b' := by
    simpa only [sub_self, zero_smul, add_zero] using h r hr
  -- cancel the factor `t - r`, then evaluate at `t = -r`
  have h₂ : EqOn (fun t ↦ b + (t - -r) • ψ t) (fun t ↦ b' + (t - -r) • ψ' t) U :=
    eqOn_of_sub_smul_eq_sub_smul hU (by fun_prop) (by fun_prop) (c := r) fun t ht ↦ by
      linear_combination (norm := module) h t ht - h₁
  have hb : b = b' := by simpa only [sub_self, zero_smul, add_zero] using h₂ hr'
  subst hb
  exact ⟨add_right_cancel h₁, rfl, eqOn_of_sub_smul_eq_sub_smul hU hψ hψ' fun t ht ↦
    add_left_cancel (h₂ ht)⟩

/-- **Bleistein's division** (Wong, Ch. VII, (4.15), (4.19)): a function holomorphic on an open
set `U` containing both square roots of `ζ` is `a + b * t + (t ^ 2 - ζ) * ψ t` on `U` with `ψ`
holomorphic on `U`, and `a`, `b` and the restriction of `ψ` to `U` are unique. -/
theorem exists_unique_bleistein_division {U : Set ℂ} (hU : IsOpen U) {ζ : ℂ}
    (hroots : ∀ t, t ^ 2 = ζ → t ∈ U) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) :
    (∃ (a b : ℂ) (ψ : ℂ → ℂ), DifferentiableOn ℂ ψ U ∧
      ∀ t ∈ U, φ t = a + b * t + (t ^ 2 - ζ) * ψ t) ∧
    ∀ (a b a' b' : ℂ) (ψ ψ' : ℂ → ℂ), DifferentiableOn ℂ ψ U → DifferentiableOn ℂ ψ' U →
      (∀ t ∈ U, φ t = a + b * t + (t ^ 2 - ζ) * ψ t) →
      (∀ t ∈ U, φ t = a' + b' * t + (t ^ 2 - ζ) * ψ' t) →
      a = a' ∧ b = b' ∧ EqOn ψ ψ' U := by
  refine ⟨?_, fun a b a' b' ψ ψ' hψ hψ' h h' ↦ bleistein_division_unique hU hroots
    hψ.continuousOn hψ'.continuousOn fun t ht ↦ ?_⟩
  · obtain ⟨a, b, ψ, hψ, h⟩ := exists_bleistein_division hU ζ hφ
    exact ⟨a, b, ψ, hψ, fun t _ ↦ by rw [h t, smul_eq_mul, smul_eq_mul, mul_comm t b]⟩
  · simp only [smul_eq_mul, mul_comm t b, mul_comm t b', ← h t ht, ← h' t ht]

end TauCeti
