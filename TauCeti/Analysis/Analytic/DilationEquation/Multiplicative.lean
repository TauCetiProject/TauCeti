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

When `N` is only given by local trivialisations, `σ` and `c` are read in charts: for each `z` a
function `Φ z` without zeros near `z`, with analytic changes of chart. The equation is then solved
by a `σ` without zeros that is analytic in the charts.

## Main results

* `AnalyticAt.exists_comp_smul_eq_pow_mul`: if `c` is analytic at `0`, `c 0 ≠ 0`, `1 < ‖a‖` and
  `a ^ k = d`, there are `σ` analytic at `0` with `σ 0 ≠ 0` and a continuous multilinear map `q`
  of degree `k` with `σ (a • z) = σ z ^ d * (c z * exp (q (z, …, z)))` for `z` near `0`.
* `exists_forall_analyticAt_mul_comp_smul_eq_pow_mul`: the equation for all `z`, for `σ` and `c`
  written in local charts `Φ z` (sections of line bundles in local trivialisations): if `c` has no
  zeros and is analytic in the charts, `σ` can be taken without zeros and analytic in the charts.
* `exists_forall_analyticAt_comp_smul_eq_pow_mul`: if moreover `c` is analytic at every point and
  has no zeros, `σ` can be taken analytic at every point and without zeros, with the equation for
  all `z`.

## References

* D. Mumford, *Abelian Varieties*, §2, for the Appell–Humbert theorem, the context of the case
  `a = 2`, `d = 4`.
* `exists_forall_analyticAt_mul_comp_smul_eq_pow_mul` follows the private lemma
  `New.exists_analyticAt_mul_double_eq` (`Lib/Shimura/Uniformisation/AppellHumbert`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), the case `a = 2`, `d = 4`.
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

/-- **The multiplicative dilation equation in local charts.** For each point `z` of a complex
normed space let `Φ z` be a function without zeros near `z`, a chart at `z`, such that the change
of chart `Φ 0 / Φ z` is analytic at `z`. Let `c` have no zeros, and let `c` read in the charts at
`z` and `a • z` be analytic at `z`: `x ↦ c x * Φ (a • z) (a • x) / Φ z x ^ d` is analytic at `z`.
Let `1 < ‖a‖` and `a ^ k = d`. Then there are a function `σ` without zeros, analytic in the charts
(`σ * Φ z` is analytic at `z` for every `z`), and a continuous multilinear map `q` of degree `k`
such that `σ (a • z) = σ z ^ d * (c z * exp (q (z, …, z)))` for all `z`.

Here `σ` and `c` are sections of line bundles written in the trivialisations `Φ z`: for constant
charts `Φ z = 1` this is `exists_forall_analyticAt_comp_smul_eq_pow_mul`. -/
theorem exists_forall_analyticAt_mul_comp_smul_eq_pow_mul {Φ : E → E → ℂ}
    (hΦ0 : ∀ z, ∀ᶠ w in 𝓝 z, Φ z w ≠ 0) (hΦ : ∀ z, AnalyticAt ℂ (fun w ↦ Φ 0 w / Φ z w) z)
    (hc0 : ∀ z, c z ≠ 0) (hc : ∀ z, AnalyticAt ℂ (fun x ↦ c x * Φ (a • z) (a • x) / Φ z x ^ d) z)
    (ha : 1 < ‖a‖) (hk : a ^ k = d) :
    ∃ (σ : E → ℂ) (q : E [×k]→L[ℂ] ℂ), (∀ z, AnalyticAt ℂ (fun w ↦ σ w * Φ z w) z) ∧
      (∀ z, σ z ≠ 0) ∧ ∀ z, σ (a • z) = σ z ^ d * (c z * exp (q fun _ ↦ z)) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  -- in the chart at `0` the equation has the coefficient `c₀`, analytic at `0`
  let c₀ : E → ℂ := fun x ↦ c x * Φ 0 (a • x) / Φ 0 x ^ d
  have hc₀ : AnalyticAt ℂ c₀ 0 := by simpa only [smul_zero] using hc 0
  have hΦ00 : Φ 0 0 ≠ 0 := (hΦ0 0).self_of_nhds
  obtain ⟨σ₀, q, hσ₀, hσ₀0, h⟩ := hc₀.exists_comp_smul_eq_pow_mul (by simp [c₀, hc0, hΦ00]) ha hk
  -- `σ₀ / Φ 0` solves the equation near `0`, so it extends to a solution `σ` on the whole space
  have hsmul : Tendsto (fun z : E ↦ a • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (continuous_const_smul a).tendsto (0 : E)
  have h₀ : ∀ᶠ z in 𝓝 0,
      σ₀ (a • z) / Φ 0 (a • z) = (σ₀ z / Φ 0 z) ^ d * (c z * exp (q fun _ ↦ z)) := by
    filter_upwards [h, hΦ0 0, hsmul.eventually (hΦ0 0)] with z hz hz0 hza
    rw [hz, div_pow]
    simp only [c₀]
    field_simp
  obtain ⟨σ, hσ, h'⟩ := exists_forall_comp_smul_eq_of_eventually ha
    (fun z y ↦ y ^ d * (c z * exp (q fun _ ↦ z))) (σ₀ := fun z ↦ σ₀ z / Φ 0 z) h₀
  suffices H : ∀ z, AnalyticAt ℂ (fun w ↦ σ w * Φ z w) z ∧ σ z ≠ 0 from
    ⟨σ, q, fun z ↦ (H z).1, fun z ↦ (H z).2, h'⟩
  refine forall_of_eventually_nhds_zero_of_forall_smul ha ?_ fun z ⟨hz, hz0⟩ ↦ ?_
  · -- near `0`, `σ * Φ z = σ₀ / (Φ 0 / Φ z)` near `z`, a quotient of functions analytic at `z`
    filter_upwards [hσ₀.eventually_analyticAt, hσ₀.continuousAt.eventually_ne hσ₀0, hΦ0 0,
      hσ.eventually_nhds] with z hσ₀z hσ₀z0 hΦz hσz
    have h_an : AnalyticAt ℂ (fun w ↦ σ₀ w / (Φ 0 w / Φ z w)) z :=
      hσ₀z.div (hΦ z) (div_ne_zero hΦz (hΦ0 z).self_of_nhds)
    refine ⟨h_an.congr (hσz.mono fun w hw ↦ ?_), by simp [hσz.self_of_nhds, hσ₀z0, hΦz]⟩
    simp only [hw, div_div_eq_mul_div, div_mul_eq_mul_div]
  · -- by the equation, `w ↦ σ (a • w) * Φ (a • z) (a • w)` is analytic at `z`; compose with the
    -- dilation by `a⁻¹`
    have hq : AnalyticAt ℂ (fun w : E ↦ q fun _ ↦ w) z :=
      q.analyticAt.comp (.pi fun _ ↦ analyticAt_id)
    have h_an : AnalyticAt ℂ (fun w ↦ σ (a • w) * Φ (a • z) (a • w)) z := by
      refine (((hz.pow d).mul (hc z)).mul hq.cexp').congr ?_
      filter_upwards [hΦ0 z] with w hw
      simp only [h', Pi.mul_apply, Pi.pow_apply]
      field_simp
      ring
    have h_inv : AnalyticAt ℂ (fun w : E ↦ a⁻¹ • w) (a • z) := by fun_prop
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, smul_inv_smul₀ ha0] using
        h_an.comp_of_eq h_inv (inv_smul_smul₀ ha0 z)
    · rw [h']
      exact mul_ne_zero (pow_ne_zero d hz0) (mul_ne_zero (hc0 z) (exp_ne_zero _))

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
  obtain ⟨σ, q, hσ, h⟩ := exists_forall_analyticAt_mul_comp_smul_eq_pow_mul (Φ := fun _ _ ↦ 1)
    (fun _ ↦ .of_forall fun _ ↦ one_ne_zero) (fun _ ↦ by simpa using analyticAt_const) hc0
    (by simpa using hc) ha hk
  exact ⟨σ, q, by simpa using hσ, h⟩

end TauCeti

end
