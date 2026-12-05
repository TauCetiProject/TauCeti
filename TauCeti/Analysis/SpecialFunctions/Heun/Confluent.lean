/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint

/-!
# The confluent Heun equation and its local solution at `0`

The confluent Heun equation (DLMF 31.12.1)

`w'' + (γ/z + δ/(z - 1) + ε) w' + (αz - q)/(z(z - 1)) w = 0`

arises from Heun's equation when the singular point `a` merges with `∞`. It has regular singular
points at `0` and `1`, with exponents `{0, 1 - γ}` and `{0, 1 - δ}`, and for `ε ≠ 0` an irregular
singular point at `∞`. Its parameters `ε, α, q, γ, δ` are its own, not those of Heun's equation.

For `γ ∉ {0, -1, -2, …}` it has a solution `∑ cⱼ zʲ` analytic at `0` with value `1` (the
solution belonging to the exponent `0` at `z = 0`), whose coefficients satisfy the three-term
recurrence `c₀ = 1`, `γ c₁ = -q` and

`(j + 2)(j + 1 + γ) c_{j+2} = ((j + 1)(j + γ + δ - ε) - q) c_{j+1} + (εj + α) cⱼ`.

This file defines the equation, the coefficients and the sum, and proves that the series converges
on the unit disc (for all parameters) and that its sum solves the equation on the punctured unit
disc. It plays for the confluent equation the role that the local solution `Hl` at `0` plays
for Heun's equation.

## Main definitions

* `TauCeti.IsConfluentHeunSolutionOn ε α q γ δ w U`: `w` solves the confluent Heun equation on
  `U`.
* `TauCeti.confluentHeunLocalCoeff ε α q γ δ j`: the coefficients `cⱼ`. When `γ` is a nonpositive
  integer the recurrence divides by zero at one index, and from there the values are junk.
* `TauCeti.confluentHeunLocal ε α q γ δ z`: the sum `∑ cⱼ zʲ`.

## Main results

* `TauCeti.hasSum_confluentHeunLocal`, `TauCeti.analyticOnNhd_confluentHeunLocal`: the series
  converges on the unit disc to `confluentHeunLocal`, which is analytic there, for all parameters.
* `TauCeti.confluentHeunLocal_zero`: the sum has value `1` at `0`.
* `TauCeti.confluentHeunLocal_ode`: for `γ ∉ {0, -1, -2, …}`, the equation multiplied by
  `z(z - 1)` holds on the whole unit disc, including `0`.
* `TauCeti.isConfluentHeunSolutionOn_confluentHeunLocal`: for `γ ∉ {0, -1, -2, …}`, the sum solves
  the confluent Heun equation on the punctured unit disc.

## Implementation notes

The solution is the Frobenius solution at the exponent `0` of the regular singular point `0`
(`TauCeti.regularSingular_solution`), for `z f(z) = γ + δ z/(z - 1) + ε z` and
`z² g(z) = z(αz - q)/(z - 1)`, whose Maclaurin coefficients are `γ, ε - δ, -δ, -δ, …` and
`0, q, q - α, q - α, …` on the unit disc. The Frobenius recursion involves all earlier
coefficients; the difference of two consecutive instances of it is the three-term recurrence.
This also bounds the radius of convergence when `γ` is a nonpositive integer: the recurrence then
fails at one index only, so the Frobenius recursion holds from some index on up to a constant
forcing term, which the convergence theorem `TauCeti.le_radius_ofScalars_of_regularSingular`
allows. `TauCeti.regularSingular_solution` gives the equation on the slit punctured disc; the
identity theorem extends the polynomial form of the equation to the whole disc.

## References

* *NIST Digital Library of Mathematical Functions*, §31.12, equation 31.12.1.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §2.7, pp. 27–28, and Part B, §1.1.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.5, p. 158.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 5, §4.

The solution predicate follows the design of `DLMF.Heun.IsConfluentHeunSolutionOn` in B. Braams'
lean-DLMF (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/Basic/Definitions.lean`, with
the parameters in the order `ε α q γ δ`; no proofs were ported.
-/

public section

open Complex Filter Finset Metric FormalMultilinearSeries
open scoped Topology ENNReal NNReal

namespace TauCeti

/-! ### The equation -/

/-- The confluent Heun equation (DLMF 31.12.1) holds for `w` on the set `U`: `w` is complex
differentiable on `U` and `w'' + (γ/z + δ/(z - 1) + ε) w' + (αz - q)/(z(z - 1)) w = 0` at each
point of `U`. It is meant for open sets `U` avoiding `0` and `1`. -/
def IsConfluentHeunSolutionOn (ε α q γ δ : ℂ) (w : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
    deriv (deriv w) z + (γ / z + δ / (z - 1) + ε) * deriv w z
      + (α * z - q) / (z * (z - 1)) * w z = 0

variable {ε α q γ δ : ℂ} {w : ℂ → ℂ} {U V : Set ℂ}

/-- Unfolding `IsConfluentHeunSolutionOn`. -/
theorem isConfluentHeunSolutionOn_iff :
    IsConfluentHeunSolutionOn ε α q γ δ w U ↔ DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
      deriv (deriv w) z + (γ / z + δ / (z - 1) + ε) * deriv w z
        + (α * z - q) / (z * (z - 1)) * w z = 0 :=
  Iff.rfl

/-- A solution of the confluent Heun equation on `U` is differentiable on `U`. -/
theorem IsConfluentHeunSolutionOn.differentiableOn (h : IsConfluentHeunSolutionOn ε α q γ δ w U) :
    DifferentiableOn ℂ w U :=
  h.1

/-- A solution of the confluent Heun equation on `U` satisfies the equation at each point of
`U`. -/
theorem IsConfluentHeunSolutionOn.eq (h : IsConfluentHeunSolutionOn ε α q γ δ w U) {z : ℂ}
    (hz : z ∈ U) :
    deriv (deriv w) z + (γ / z + δ / (z - 1) + ε) * deriv w z
      + (α * z - q) / (z * (z - 1)) * w z = 0 :=
  h.2 z hz

/-- A solution of the confluent Heun equation on `U` is a solution on every subset of `U`. -/
theorem IsConfluentHeunSolutionOn.mono (h : IsConfluentHeunSolutionOn ε α q γ δ w U)
    (hVU : V ⊆ U) : IsConfluentHeunSolutionOn ε α q γ δ w V :=
  ⟨h.differentiableOn.mono hVU, fun _ hz ↦ h.eq (hVU hz)⟩

/-! ### The coefficients of the local solution at `0` -/

/-- The Maclaurin coefficients `cⱼ` of the local solution of the confluent Heun equation at `0`:
`c₀ = 1`, `c₁ = -q/γ` and
`c_{j+2} = (((j + 1)(j + γ + δ - ε) - q) c_{j+1} + (εj + α) cⱼ) / ((j + 2)(j + 1 + γ))`.
When `γ ∈ {0, -1, -2, …}` one denominator vanishes and the values from there on are junk. -/
noncomputable def confluentHeunLocalCoeff (ε α q γ δ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -q / γ
  | j + 2 =>
      ((((j : ℂ) + 1) * ((j : ℂ) + γ + δ - ε) - q) * confluentHeunLocalCoeff ε α q γ δ (j + 1)
        + (ε * j + α) * confluentHeunLocalCoeff ε α q γ δ j) / (((j : ℂ) + 2) * ((j : ℂ) + 1 + γ))

/-- The coefficient `c₀ = 1`. -/
@[simp]
theorem confluentHeunLocalCoeff_zero (ε α q γ δ : ℂ) : confluentHeunLocalCoeff ε α q γ δ 0 = 1 :=
  (rfl)

/-- The coefficient `c₁ = -q/γ`. -/
@[simp]
theorem confluentHeunLocalCoeff_one (ε α q γ δ : ℂ) :
    confluentHeunLocalCoeff ε α q γ δ 1 = -q / γ :=
  (rfl)

/-- The defining recursion of the coefficients, with the division by `(j + 2)(j + 1 + γ)`. -/
theorem confluentHeunLocalCoeff_add_two (ε α q γ δ : ℂ) (j : ℕ) :
    confluentHeunLocalCoeff ε α q γ δ (j + 2) =
      ((((j : ℂ) + 1) * ((j : ℂ) + γ + δ - ε) - q) * confluentHeunLocalCoeff ε α q γ δ (j + 1)
        + (ε * j + α) * confluentHeunLocalCoeff ε α q γ δ j) /
          (((j : ℂ) + 2) * ((j : ℂ) + 1 + γ)) :=
  (rfl)

/-- The first step of the recurrence, `γ c₁ = -q`, for `γ ≠ 0`. -/
theorem mul_confluentHeunLocalCoeff_one (hγ : γ ≠ 0) :
    γ * confluentHeunLocalCoeff ε α q γ δ 1 = -q := by
  rw [confluentHeunLocalCoeff_one, mul_div_cancel₀ _ hγ]

/-- **The three-term recurrence** of the coefficients, for `j + 1 + γ ≠ 0`:
`(j + 2)(j + 1 + γ) c_{j+2} = ((j + 1)(j + γ + δ - ε) - q) c_{j+1} + (εj + α) cⱼ`. -/
theorem confluentHeunLocalCoeff_recurrence {j : ℕ} (hγ : (j : ℂ) + 1 + γ ≠ 0) :
    ((j : ℂ) + 2) * ((j : ℂ) + 1 + γ) * confluentHeunLocalCoeff ε α q γ δ (j + 2) =
      (((j : ℂ) + 1) * ((j : ℂ) + γ + δ - ε) - q) * confluentHeunLocalCoeff ε α q γ δ (j + 1)
        + (ε * j + α) * confluentHeunLocalCoeff ε α q γ δ j := by
  have h2 : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : j + 2 ≠ 0)
  rw [confluentHeunLocalCoeff_add_two, mul_div_cancel₀ _ (mul_ne_zero h2 hγ)]

/-! ### The local solution at `0` -/

/-- The local solution `∑ cⱼ zʲ` of the confluent Heun equation at `0`. It is the sum of a series
converging on the unit disc (`TauCeti.hasSum_confluentHeunLocal`), and junk outside it. -/
noncomputable def confluentHeunLocal (ε α q γ δ z : ℂ) : ℂ :=
  ∑' j : ℕ, confluentHeunLocalCoeff ε α q γ δ j * z ^ j

/-- Unfolding `confluentHeunLocal`. -/
theorem confluentHeunLocal_def (ε α q γ δ z : ℂ) :
    confluentHeunLocal ε α q γ δ z = ∑' j : ℕ, confluentHeunLocalCoeff ε α q γ δ j * z ^ j :=
  (rfl)

/-- The local solution has value `1` at `0`. -/
@[simp]
theorem confluentHeunLocal_zero (ε α q γ δ : ℂ) : confluentHeunLocal ε α q γ δ 0 = 1 := by
  rw [confluentHeunLocal_def, tsum_eq_single 0 fun j hj ↦ by simp [hj]]
  simp

/-! ### The Frobenius recursion -/

/-- The Maclaurin coefficients `γ, ε - δ, -δ, -δ, …` of `z f(z) = γ + δ z/(z - 1) + ε z`. -/
private def frobF (ε γ δ : ℂ) : ℕ → ℂ
  | 0 => γ
  | 1 => ε - δ
  | _ + 2 => -δ

/-- The Maclaurin coefficients `0, q, q - α, q - α, …` of `z² g(z) = z(αz - q)/(z - 1)`. -/
private def frobG (α q : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => q
  | _ + 2 => q - α

/-- The defect of the Frobenius recursion at the exponent `0` at index `s`:
`Q(s) cₛ + ∑_{k < s} (k f_{s-k} + g_{s-k}) cₖ` with `Q(s) = s(s - 1) + γ s`. -/
private noncomputable def frobDefect (ε α q γ δ : ℂ) (s : ℕ) : ℂ :=
  ((0 + s) * (0 + s - 1) + frobF ε γ δ 0 * (0 + s) + frobG α q 0) *
      confluentHeunLocalCoeff ε α q γ δ s +
    ∑ k ∈ range s, ((0 + k) * frobF ε γ δ (s - k) + frobG α q (s - k)) *
      confluentHeunLocalCoeff ε α q γ δ k

private theorem frobDefect_one :
    frobDefect ε α q γ δ 1 = γ * confluentHeunLocalCoeff ε α q γ δ 1 + q := by
  simp [frobDefect, frobF, frobG]

/-- Consecutive instances of the Frobenius recursion differ by the three-term recurrence. -/
private theorem frobDefect_add_two (j : ℕ) :
    frobDefect ε α q γ δ (j + 2) = frobDefect ε α q γ δ (j + 1) +
      (((j : ℂ) + 2) * ((j : ℂ) + 1 + γ) * confluentHeunLocalCoeff ε α q γ δ (j + 2) -
        ((((j : ℂ) + 1) * ((j : ℂ) + γ + δ - ε) - q) * confluentHeunLocalCoeff ε α q γ δ (j + 1)
          + (ε * j + α) * confluentHeunLocalCoeff ε α q γ δ j)) := by
  -- below the index `j` the summands of both sums are `(q - α - δ k) cₖ`
  have hsum : ∑ k ∈ range j, ((0 + k) * frobF ε γ δ (j + 2 - k) + frobG α q (j + 2 - k)) *
        confluentHeunLocalCoeff ε α q γ δ k =
      ∑ k ∈ range j, ((0 + k) * frobF ε γ δ (j + 1 - k) + frobG α q (j + 1 - k)) *
        confluentHeunLocalCoeff ε α q γ δ k := by
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, j = k + m + 1 := ⟨j - k - 1, by have := mem_range.1 hk; omega⟩
    rw [show k + m + 1 + 2 - k = m + 1 + 2 by omega, show k + m + 1 + 1 - k = m + 2 by omega]
    simp [frobF, frobG]
  simp only [frobDefect, sum_range_succ, hsum, show j + 2 - j = 2 by omega,
    show j + 2 - (j + 1) = 1 by omega, show j + 1 - j = 1 by omega]
  simp only [frobF, frobG]
  push_cast
  ring

/-- For `γ ∉ {0, -1, -2, …}` the coefficients satisfy the Frobenius recursion at every index. -/
private theorem frobDefect_eq_zero (hγ : ∀ n : ℕ, γ ≠ -n) (s : ℕ) :
    frobDefect ε α q γ δ s = 0 := by
  have hrec (j : ℕ) : (j : ℂ) + 1 + γ ≠ 0 := fun h ↦ hγ (j + 1) (by push_cast; linear_combination h)
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s, ih with
    | 0, _ => simp [frobDefect, frobG]
    | 1, _ =>
      rw [frobDefect_one, mul_confluentHeunLocalCoeff_one (by simpa using hγ 0), neg_add_cancel]
    | j + 2, ih =>
      rw [frobDefect_add_two, ih (j + 1) (by omega), confluentHeunLocalCoeff_recurrence (hrec j)]
      ring

/-- For all parameters, the Frobenius recursion holds up to a constant from some index on: the
three-term recurrence fails at most at the one index `j` with `j + 1 + γ = 0`. -/
private theorem exists_frobDefect_eq :
    ∃ N : ℕ, ∀ s, N ≤ s → frobDefect ε α q γ δ s = frobDefect ε α q γ δ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖γ‖
  refine ⟨N + 1, fun s hs ↦ ?_⟩
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    have hj : (j : ℂ) + 1 + γ ≠ 0 := by
      intro h
      have h' : ((j + 1 : ℕ) : ℂ) = -γ := by push_cast; linear_combination h
      have := congrArg norm h'
      rw [norm_neg, Complex.norm_natCast] at this
      have : (N : ℝ) ≤ j := by exact_mod_cast (by omega : N ≤ j)
      push_cast at *
      linarith
    rw [frobDefect_add_two, ih, confluentHeunLocalCoeff_recurrence hj, sub_self, add_zero]

/-! ### Convergence -/

/-- A point of the open unit disc is not `1`. -/
private theorem sub_one_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : z - 1 ≠ 0 :=
  sub_ne_zero.2 fun h ↦ by simp [h] at hz

/-- A sequence `a, b, c, c, …` has power series sum `a + b z + c z² / (1 - z)` on the unit
disc. -/
private theorem hasSum_mul_pow_of_eq_add_two {u : ℕ → ℂ} {c z : ℂ} (hz : ‖z‖ < 1)
    (hu : ∀ n, u (n + 2) = c) :
    HasSum (fun s ↦ u s * z ^ s) (u 0 + u 1 * z + c * z ^ 2 / (1 - z)) := by
  rw [← hasSum_nat_add_iff' 2]
  convert (hasSum_geometric_of_norm_lt_one hz).mul_left (c * z ^ 2) using 1
  · funext n
    rw [hu, pow_add]
    ring
  · simp only [sum_range_succ, sum_range_zero]
    ring

/-- `z f(z) = γ + δ z/(z - 1) + ε z = γ + (ε - δ) z - δ z² - δ z³ - ⋯` on the unit disc. -/
private theorem hasSum_frobF {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasSum (fun s ↦ frobF ε γ δ s * z ^ s) (z * (γ / z + δ / (z - 1) + ε)) := by
  have hz1 := sub_one_ne_zero_of_norm_lt_one hz
  have hz1' : 1 - z ≠ 0 := fun h ↦ hz1 (by linear_combination -h)
  convert hasSum_mul_pow_of_eq_add_two hz (u := frobF ε γ δ) (c := -δ) fun _ ↦ rfl using 1
  simp only [frobF]
  field_simp
  ring

/-- `z² g(z) = z(αz - q)/(z - 1) = q z + (q - α) z² + (q - α) z³ + ⋯` on the unit disc. -/
private theorem hasSum_frobG {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun s ↦ frobG α q s * z ^ s) (z ^ 2 * ((α * z - q) / (z * (z - 1)))) := by
  have hz1 := sub_one_ne_zero_of_norm_lt_one hz
  have hz1' : 1 - z ≠ 0 := fun h ↦ hz1 (by linear_combination -h)
  convert hasSum_mul_pow_of_eq_add_two hz (u := frobG α q) (c := q - α) fun _ ↦ rfl using 1
  simp only [frobG]
  field_simp
  ring

/-- The series of the local solution has radius of convergence at least `1`, for all
parameters. -/
private theorem ofReal_one_le_radius_confluentHeunLocalCoeff :
    ENNReal.ofReal 1 ≤ (ofScalars ℂ (confluentHeunLocalCoeff ε α q γ δ)).radius := by
  obtain ⟨N, hN⟩ := exists_frobDefect_eq (ε := ε) (α := α) (q := q) (γ := γ) (δ := δ)
  refine le_radius_ofScalars_of_regularSingular (ρ := 0) (fs := frobF ε γ δ) (gs := frobG α q)
    (es := fun _ ↦ -frobDefect ε α q γ δ N) (s₀ := N)
    (le_radius_ofScalars_of_summable_sub (z₀ := 0) _ fun z hz0 hz ↦ by
      rw [sub_zero] at hz0 hz ⊢
      exact (hasSum_frobF hz (norm_pos_iff.mp hz0)).summable)
    (le_radius_ofScalars_of_summable_sub (z₀ := 0) _ fun z _ hz ↦ by
      rw [sub_zero] at hz ⊢
      exact (hasSum_frobG hz).summable)
    (le_radius_ofScalars_of_summable_sub (z₀ := 0) _ fun z _ hz ↦ by
      rw [sub_zero] at hz ⊢
      exact (summable_geometric_of_norm_lt_one hz).mul_left _) fun s hs ↦ ?_
  have h := sub_eq_zero.2 (hN s hs)
  rw [frobDefect] at h
  linear_combination h

/-- The local solution is the sum of its series on the unit disc. -/
private theorem hasFPowerSeriesOnBall_confluentHeunLocal :
    HasFPowerSeriesOnBall (confluentHeunLocal ε α q γ δ)
      (ofScalars ℂ (confluentHeunLocalCoeff ε α q γ δ)) 0 (ENNReal.ofReal 1) :=
  hasFPowerSeriesOnBall_tsum_mul_pow _ (by norm_num) ofReal_one_le_radius_confluentHeunLocalCoeff

/-- **Convergence of the local solution.** For all parameters, the series `∑ cⱼ zʲ` converges on
the unit disc to `confluentHeunLocal ε α q γ δ z`. -/
theorem hasSum_confluentHeunLocal {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun j ↦ confluentHeunLocalCoeff ε α q γ δ j * z ^ j)
      (confluentHeunLocal ε α q γ δ z) := by
  rw [← eball_ofReal, mem_eball_zero_iff] at hz
  exact hasFPowerSeriesOnBall_confluentHeunLocal.hasSum_ofScalars hz

/-- For all parameters, the local solution is analytic on the unit disc. -/
theorem analyticOnNhd_confluentHeunLocal :
    AnalyticOnNhd ℂ (confluentHeunLocal ε α q γ δ) (ball 0 1) := fun _ hz ↦
  hasFPowerSeriesOnBall_confluentHeunLocal.analyticAt_of_mem (by rwa [eball_ofReal])

/-! ### The equation -/

/-- The polynomial form of the equation on the slit punctured unit disc, by Frobenius theory at
the regular singular point `0`. -/
private theorem confluentHeunLocal_ode_of_mem_slitPlane (hγ : ∀ n : ℕ, γ ≠ -n) {z : ℂ}
    (hz : z ∈ slitPlane) (hz1 : ‖z‖ < 1) :
    z * (z - 1) * deriv (deriv (confluentHeunLocal ε α q γ δ)) z
      + (γ * (z - 1) + δ * z + ε * z * (z - 1)) * deriv (confluentHeunLocal ε α q γ δ) z
      + (α * z - q) * confluentHeunLocal ε α q γ δ z = 0 := by
  obtain ⟨-, -, hode⟩ := regularSingular_solution (z₀ := 0) (ρ := 0) (r := 1)
    (f := fun z ↦ γ / z + δ / (z - 1) + ε) (g := fun z ↦ (α * z - q) / (z * (z - 1)))
    (fs := frobF ε γ δ) (gs := frobG α q) (a := confluentHeunLocalCoeff ε α q γ δ)
    (w := confluentHeunLocal ε α q γ δ)
    (fun z hz hz1 ↦ by
      rw [sub_zero] at hz hz1 ⊢
      exact hasSum_frobF hz1 (norm_pos_iff.mp hz))
    (fun z _ hz1 ↦ by
      rw [sub_zero] at hz1 ⊢
      exact hasSum_frobG hz1)
    (by simp [frobG]) (fun s _ ↦ by
      have h := frobDefect_eq_zero (ε := ε) (α := α) (q := q) (δ := δ) hγ s
      simp only [frobDefect] at h
      linear_combination h)
    (by funext z; simp [confluentHeunLocal_def])
  have h := hode z (by simpa using hz) (by simpa using hz1)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz1' := sub_one_ne_zero_of_norm_lt_one hz1
  field_simp at h
  linear_combination h

/-- **The local solution solves the equation in polynomial form.** For `γ ∉ {0, -1, -2, …}`,
`w = confluentHeunLocal ε α q γ δ` satisfies
`z(z - 1) w'' + (γ(z - 1) + δz + εz(z - 1)) w' + (αz - q) w = 0`, the confluent Heun equation
multiplied by `z(z - 1)`, at every point of the unit disc, including `0`. -/
theorem confluentHeunLocal_ode (hγ : ∀ n : ℕ, γ ≠ -n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z * (z - 1) * deriv (deriv (confluentHeunLocal ε α q γ δ)) z
      + (γ * (z - 1) + δ * z + ε * z * (z - 1)) * deriv (confluentHeunLocal ε α q γ δ) z
      + (α * z - q) * confluentHeunLocal ε α q γ δ z = 0 := by
  -- the left side is analytic on the disc and vanishes near `1 / 2`, hence everywhere
  have hw := analyticOnNhd_confluentHeunLocal (ε := ε) (α := α) (q := q) (γ := γ) (δ := δ)
  have hw' := hw.deriv
  have hw'' := hw'.deriv
  have hP : AnalyticOnNhd ℂ (fun z ↦ z * (z - 1) * deriv (deriv (confluentHeunLocal ε α q γ δ)) z
      + (γ * (z - 1) + δ * z + ε * z * (z - 1)) * deriv (confluentHeunLocal ε α q γ δ) z
      + (α * z - q) * confluentHeunLocal ε α q γ δ z) (ball 0 1) := fun y hy ↦ by
    have := hw y hy
    have := hw' y hy
    have := hw'' y hy
    fun_prop
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hslit : (1 / 2 : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    norm_num
  refine hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
    hhalf ?_ hz
  filter_upwards [isOpen_slitPlane.mem_nhds hslit, isOpen_ball.mem_nhds hhalf] with y hy hy1
  exact confluentHeunLocal_ode_of_mem_slitPlane hγ hy (mem_ball_zero_iff.mp hy1)

/-- **The local solution of the confluent Heun equation.** For `γ ∉ {0, -1, -2, …}`,
`confluentHeunLocal ε α q γ δ` solves the confluent Heun equation (DLMF 31.12.1) on the punctured
unit disc. -/
theorem isConfluentHeunSolutionOn_confluentHeunLocal (hγ : ∀ n : ℕ, γ ≠ -n) :
    IsConfluentHeunSolutionOn ε α q γ δ (confluentHeunLocal ε α q γ δ) (ball 0 1 \ {0}) := by
  refine ⟨fun z hz ↦ (analyticOnNhd_confluentHeunLocal z hz.1).differentiableAt
    |>.differentiableWithinAt, fun z hz ↦ ?_⟩
  have h := confluentHeunLocal_ode (ε := ε) (α := α) (q := q) (δ := δ) hγ hz.1
  have hz0 : z ≠ 0 := hz.2
  have hz1 := sub_one_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz.1)
  field_simp
  linear_combination h

end TauCeti
