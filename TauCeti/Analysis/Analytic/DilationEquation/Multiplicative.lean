/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.DilationEquation.Extension
import TauCeti.Analysis.Analytic.DilationEquation.Linear
import TauCeti.Topology.Algebra.Module.DilationExtension

/-!
# The multiplicative dilation equation `σ (a • z) = σ z ^ d * c z`

Let `E` be a complex normed space, `c : E → ℂ` analytic at `0` with `c 0 ≠ 0`, `a` a complex
number with `1 < ‖a‖` and `d` a natural number. The equation

`σ (a • z) = σ z ^ d * c z`

for a function `σ` without zeros becomes, for `s = log σ` and `l = log c`, the linear dilation
equation `s (a • z) = d • s z + l z`. If `a ^ k = d`, the degree `k` is resonant, and the equation
is solved after `c` is multiplied by the exponential of a homogeneous polynomial of degree `k`.

For `a = 2` and `d = 4` this is the doubling equation `σ (2 z) = σ z ^ 4 * c z`, with resonant
degree `2`: it is solved after `c` is multiplied by the exponential of a quadratic form. A
solution trivialises, on the universal cover `E` of a complex torus, a line bundle `N` with
`[2]^* N ≅ N ^ 4`, when `c` expresses this isomorphism in a trivialisation of `N` near `0`.

## Main results

* `AnalyticAt.exists_comp_smul_eq_pow_mul`: if `c` is analytic at `0`, `c 0 ≠ 0`, `1 < ‖a‖` and
  `a ^ k = d`, there are `σ` analytic at `0` with `σ 0 ≠ 0` and a continuous multilinear map `q`
  of degree `k` with `σ (a • z) = σ z ^ d * (c z * exp (q (z, …, z)))` for `z` near `0`.
* `exists_forall_analyticAt_comp_smul_eq_pow_mul`: if moreover `c` is analytic at every point and
  has no zeros, `σ` can be taken analytic at every point and without zeros, with the equation for
  all `z`.

## References

* D. Mumford, *Abelian Varieties*, §2, for the Appell–Humbert theorem, the context of the case
  `a = 2`, `d = 4`.
* Further references are in `TauCeti.Analysis.Analytic.DilationEquation.Linear` and
  `TauCeti.Topology.Algebra.Module.DilationExtension`.
-/

public section

open Filter Topology Complex
open scoped Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : E → ℂ} {a : ℂ} {k d : ℕ}

/-- **The multiplicative dilation equation near zero.** Let `c` be analytic at `0` with
`c 0 ≠ 0`, and let `1 < ‖a‖` and `a ^ k = d`. Then there are a function `σ`, analytic at `0` with
`σ 0 ≠ 0`, and a continuous multilinear map `q` of degree `k` such that
`σ (a • z) = σ z ^ d * (c z * exp (q (z, …, z)))` for `z` near `0`. -/
theorem _root_.AnalyticAt.exists_comp_smul_eq_pow_mul (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ≠ 0)
    (ha : 1 < ‖a‖) (hk : a ^ k = d) :
    ∃ (σ : E → ℂ) (q : E [×k]→L[ℂ] ℂ), AnalyticAt ℂ σ 0 ∧ σ 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, σ (a • z) = σ z ^ d * (c z * exp (q fun _ ↦ z)) := by
  -- a logarithm `l` of `c` near `0`
  let l : E → ℂ := fun z ↦ log (c z / c 0) + log (c 0)
  have hl : AnalyticAt ℂ l 0 :=
    ((hc.div_const (c := c 0)).clog (by simp [div_self hc0])).add analyticAt_const
  have hlc : ∀ᶠ z in 𝓝 0, exp (l z) = c z :=
    (hc.continuousAt.eventually_ne hc0).mono fun z hz ↦ by
      rw [exp_add, exp_log (div_ne_zero hz hc0), exp_log hc0, div_mul_cancel₀ _ hc0]
  obtain ⟨s, hs, h⟩ := hl.exists_comp_smul_eq_smul_add_sub ha hk
  refine ⟨fun z ↦ exp (s z), -((k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k l 0), hs.cexp', exp_ne_zero _, ?_⟩
  filter_upwards [h, hlc] with z hz hzc
  rw [hz, ← hzc, ← exp_natCast_mul, ← exp_add, ← exp_add]
  congr 1
  simp only [neg_apply, smul_apply, smul_eq_mul]
  ring

/-- **The multiplicative dilation equation.** Let `c` be analytic at every point of a complex
normed space and without zeros, and let `1 < ‖a‖` and `a ^ k = d`. Then there are a function `σ`,
analytic at every point and without zeros, and a continuous multilinear map `q` of degree `k`
such that `σ (a • z) = σ z ^ d * (c z * exp (q (z, …, z)))` for all `z`. For `a = 2`, `d = 4` and
`k = 2` this solves the doubling equation `σ (2 z) = σ z ^ 4 * c z` after `c` is multiplied by the
exponential of a quadratic form. -/
theorem exists_forall_analyticAt_comp_smul_eq_pow_mul (hc : ∀ z, AnalyticAt ℂ c z)
    (hc0 : ∀ z, c z ≠ 0) (ha : 1 < ‖a‖) (hk : a ^ k = d) :
    ∃ (σ : E → ℂ) (q : E [×k]→L[ℂ] ℂ), (∀ z, AnalyticAt ℂ σ z) ∧ (∀ z, σ z ≠ 0) ∧
      ∀ z, σ (a • z) = σ z ^ d * (c z * exp (q fun _ ↦ z)) := by
  obtain ⟨σ₀, q, hσ₀, hσ₀0, h⟩ := (hc 0).exists_comp_smul_eq_pow_mul (hc0 0) ha hk
  -- extend the solution near `0` to the whole space
  obtain ⟨σ, hσ, h'⟩ := exists_forall_comp_smul_eq_of_eventually ha
    (fun z y ↦ y ^ d * (c z * exp (q fun _ ↦ z))) h
  have hσ0 : AnalyticAt ℂ σ 0 := hσ₀.congr hσ.symm
  refine ⟨σ, q, ?_, ?_, h'⟩
  · refine analyticAt_of_forall_comp_smul_eq ha
      (Φ := fun p : E × ℂ ↦ p.2 ^ d * (c p.1 * exp (q fun _ ↦ p.1))) (fun p ↦ ?_)
      hσ0.eventually_analyticAt h'
    have hq : AnalyticAt ℂ (fun z : E ↦ q fun _ ↦ z) p.1 :=
      q.analyticAt.comp (.pi fun _ ↦ analyticAt_id)
    exact (analyticAt_snd.pow d).mul (((hc p.1).mul hq.cexp').comp analyticAt_fst)
  · refine forall_of_eventually_nhds_zero_of_forall_smul ha
      (hσ0.continuousAt.eventually_ne (by rwa [hσ.self_of_nhds])) fun z hz ↦ ?_
    rw [h']
    exact mul_ne_zero (pow_ne_zero d hz) (mul_ne_zero (hc0 z) (exp_ne_zero _))

end TauCeti

end
