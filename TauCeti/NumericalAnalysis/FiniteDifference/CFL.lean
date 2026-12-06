/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Courant–Friedrichs–Lewy condition

A one-step scheme `S : (ℤ → ℝ) → ℤ → ℝ` on grid functions is *local with radius `r`*
(`TauCeti.IsLocalScheme S r`) if the updated value at `i` depends only on the old values at the
points `j` with `|j - i| ≤ r`; no linearity is assumed. The composition of schemes of radii `s` and
`r` has radius `s + r`, so `k` steps of a scheme of radius `r` have radius `k r`: this is the
numerical domain of dependence.

For the advection equation `u_t + a u_x = 0`, whose solution at `(0, T)` is `f (-aT)`, take
`T > 0` and `μ > 0` and run `k + 1` steps of size `Δt = T/(k + 1)` on the grid `Δx = Δt/μ`.
The computed value at `x = 0` depends on
the initial function `f` only on `[-rT/μ, rT/μ]`. If it converges to `f (-aT)` for every smooth
`f`, then the exact domain of dependence `{-aT}` lies in this interval: `|a| μ ≤ r`, the
**Courant–Friedrichs–Lewy condition**. Otherwise a smooth bump at `-aT` vanishing on the interval
gives the same computed values as `f = 0`, with the different limit `1`.

The condition is necessary, not sufficient: the centred explicit scheme has radius `1` but is
unstable for every `ν = μa ≠ 0`.

## Main definitions

* `TauCeti.IsLocalScheme S r`: the scheme `S` is local with radius `r`.

## Main results

* `TauCeti.IsLocalScheme.comp`: composing schemes of radii `s` and `r` gives radius `s + r`.
* `TauCeti.IsLocalScheme.iterate`: `k` steps of a scheme of radius `r` have radius `k r`.
* `TauCeti.abs_mul_le_of_tendsto`: convergence for every smooth initial function forces the
  Courant–Friedrichs–Lewy condition `|a| μ ≤ r`.

## References

* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, §4.4, pp. 68–69.
* B. Gustafsson, H.-O. Kreiss and J. Oliger, *Time-Dependent Problems and Difference Methods*,
  2nd ed., Wiley, 2013, §1.3, pp. 23–24.
* Prior radius-one formalization: [lean-NASC](https://github.com/bjbraams/lean-NASC),
  commit `609a366`, `NASC/FiniteDifferences.lean`, `NASC.cfl_of_threePoint_convergence`.
  The present proof uses the same smooth-bump argument for arbitrary radius.
-/

public section

open Filter Topology
open scoped ContDiff

namespace TauCeti

/-- A one-step scheme on grid functions `ℤ → ℝ` is **local with radius `r`** if the updated value
at `i` depends only on the old values at the points `j` with `|j - i| ≤ r`. No linearity is
assumed. -/
def IsLocalScheme (S : (ℤ → ℝ) → ℤ → ℝ) (r : ℕ) : Prop :=
  ∀ (u v : ℤ → ℝ) (i : ℤ), (∀ j, |j - i| ≤ r → u j = v j) → S u i = S v i

/-- The defining property of `IsLocalScheme`. -/
theorem isLocalScheme_iff {S : (ℤ → ℝ) → ℤ → ℝ} {r : ℕ} :
    IsLocalScheme S r ↔
      ∀ (u v : ℤ → ℝ) (i : ℤ), (∀ j, |j - i| ≤ r → u j = v j) → S u i = S v i := Iff.rfl

/-- The identity scheme is local with radius `0`. -/
theorem isLocalScheme_id : IsLocalScheme id 0 :=
  fun _ _ i h ↦ h i (by simp)

namespace IsLocalScheme

variable {S S' : (ℤ → ℝ) → ℤ → ℝ} {r s : ℕ}

/-- A scheme of radius `r` has every larger radius. -/
theorem mono (hS : IsLocalScheme S r) (hrs : r ≤ s) : IsLocalScheme S s :=
  fun u v i h ↦ hS u v i fun j hj ↦ h j (hj.trans (by exact_mod_cast hrs))

/-- Running a scheme of radius `r` and then one of radius `s` gives a scheme of radius `s + r`. -/
theorem comp (hS' : IsLocalScheme S' s) (hS : IsLocalScheme S r) :
    IsLocalScheme (S' ∘ S) (s + r) := by
  refine fun u v i h ↦ hS' _ _ i fun j hj ↦ hS u v j fun l hl ↦ h l ?_
  -- `|l - i| ≤ |l - j| + |j - i| ≤ r + s`
  have := abs_sub_le l j i
  push_cast
  omega

/-- **Numerical domain of dependence**: `k` steps of a scheme of radius `r` have radius `k r`. -/
theorem iterate (hS : IsLocalScheme S r) (k : ℕ) : IsLocalScheme S^[k] (k * r) := by
  induction k with
  | zero => simpa using isLocalScheme_id
  | succ k ih => simpa [Function.iterate_succ, add_mul] using ih.comp hS

end IsLocalScheme

/-- **The Courant–Friedrichs–Lewy condition is necessary for convergence**: if schemes of
radius `r`, run for `k + 1` steps of size `Δt = T/(k + 1)` on the grid `Δx = Δt/μ`, converge at
`x = 0` to the exact value `f (-aT)` of the solution of `u_t + a u_x = 0` for every smooth initial
function `f`, then `|a| μ ≤ r`. The time `T ≠ 0` may be negative; for `μ ≤ 0` the conclusion is
trivial. -/
theorem abs_mul_le_of_tendsto (S : ℕ → (ℤ → ℝ) → ℤ → ℝ) {r : ℕ}
    (hS : ∀ k, IsLocalScheme (S k) r) {a T μ : ℝ} (hT : T ≠ 0)
    (hconv : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      Tendsto (fun k : ℕ ↦ (S k)^[k + 1] (fun j : ℤ ↦ f (j * (T / ((k + 1) * μ)))) 0) atTop
        (𝓝 (f (-a * T)))) :
    |a| * μ ≤ r := by
  by_contra! hlt
  have hμ : 0 < μ := by
    by_contra! hμ
    exact hlt.not_ge ((mul_nonpos_of_nonneg_of_nonpos (abs_nonneg a) hμ).trans r.cast_nonneg)
  have hT' : 0 < |T| := abs_pos.2 hT
  -- the computed value at `0` sees the initial function only on `[-ρ, ρ]`, `ρ = r|T|/μ < |aT|`
  set ρ : ℝ := r * |T| / μ with hρ_def
  have hρ : ρ < |a| * |T| := by
    rw [hρ_def, div_lt_iff₀ hμ]
    nlinarith
  -- a smooth bump at `-aT` vanishing on `[-ρ, ρ]`
  let φ : ContDiffBump (-a * T) :=
    ⟨(|a| * |T| - ρ) / 2, |a| * |T| - ρ, by linarith, by linarith⟩
  have hφ (x : ℝ) (hx : |x| ≤ ρ) : φ x = 0 := by
    -- the outer radius of `φ` is `|a| |T| - ρ` by construction
    have hr : φ.rOut = |a| * |T| - ρ := rfl
    have h := abs_sub_abs_le_abs_sub (-a * T) x
    rw [abs_sub_comm, abs_mul, abs_neg] at h
    refine φ.zero_of_le_dist ?_
    rw [Real.dist_eq, hr]
    linarith
  have heq (k : ℕ) : (S k)^[k + 1] (fun j : ℤ ↦ φ (j * (T / ((k + 1) * μ)))) 0 =
      (S k)^[k + 1] (fun j : ℤ ↦ (0 : ℝ → ℝ) (j * (T / ((k + 1) * μ)))) 0 := by
    refine (hS k).iterate (k + 1) _ _ 0 fun j hj ↦ hφ _ ?_
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hj' : |(j : ℝ)| ≤ (k + 1) * r := by
      rw [sub_zero] at hj
      exact_mod_cast hj
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hk hμ), hρ_def]
    calc |(j : ℝ)| * (|T| / ((k + 1) * μ)) ≤ (k + 1) * r * (|T| / ((k + 1) * μ)) := by gcongr
      _ = r * |T| / μ := by field_simp
  have h1 := hconv φ φ.contDiff
  rw [funext heq, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)] at h1
  exact one_ne_zero (tendsto_nhds_unique h1 (hconv 0 contDiff_const))

end TauCeti
