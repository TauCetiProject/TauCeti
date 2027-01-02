/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
public import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Group.Basic

/-!
# The local Heun function at `0`

The local Heun function `Hl(a, q; α, β, γ, δ; z) = ∑ cⱼ zʲ` (DLMF 31.3.1) is the solution of
Heun's equation analytic at `0` with value `1` there when `a ≠ 0` and
`∀ n : ℕ, γ ≠ -n`. Under these conditions its Maclaurin coefficients satisfy
`c₀ = 1`, `aγ c₁ = q c₀` and the three-term recurrence (DLMF 31.3.2–31.3.4)

`Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁`, with `Pⱼ = (j - 1 + α)(j - 1 + β)`,
`Qⱼ = j((j - 1 + γ)(1 + a) + aδ + ε)` and `Rⱼ = a(j + 1)(j + γ)`.

## Main definitions

* `TauCeti.heunP`, `TauCeti.heunQ`, `TauCeti.heunR`: the coefficients `Pⱼ`, `Qⱼ`, `Rⱼ`.
* `TauCeti.heunLocalCoeff a q α β γ δ j`: the coefficient `cⱼ`.
* `TauCeti.heunLocal a q α β γ δ z`: the sum `∑ cⱼ zʲ`.

## Main results

* `TauCeti.isRecurrenceSolution_heunLocalCoeff`: the divided recurrence for all parameters.
* `TauCeti.mul_heunLocalCoeff_one`, `TauCeti.heunR_mul_heunLocalCoeff_add_two`: the recurrence.
* `TauCeti.heunLocalCoeff_zero_left_succ`: for `a = 0`, every `cⱼ` with `j ≥ 1` vanishes.
* `TauCeti.heunLocal_zero_left`: `Hl(0, q; α, β, γ, δ; z) = 1` for every `z`.
* `TauCeti.le_radius_heunLocalSeries`, `TauCeti.hasSum_heunLocal`,
  `TauCeti.analyticOnNhd_heunLocal`: the series converges on `‖z‖ < min 1 ‖a‖` and its sum is
  analytic there.
* `TauCeti.exists_summable_norm_heunLocalCoeff_mul_pow_le`: a majorant of the series that is
  uniform for `q` in a disc.
* `TauCeti.differentiable_heunLocal`, `TauCeti.differentiable_deriv_heunLocal`: at every point of
  that disc `Hl` and its derivative are entire functions of `q`.
* `TauCeti.isHeunSolutionOn_heunLocal`: for `γ ∉ {0, -1, -2, …}` the sum solves Heun's equation
  on that disc minus `0`; `TauCeti.heunLocal_isHeunSolutionOn` collects these facts.
* `AnalyticAt.heunOperator`, `AnalyticOnNhd.heunOperator`: Heun's operator `TauCeti.heunOperator`
  applied to an analytic function is analytic.
* `TauCeti.IsHeunSolutionOn.of_analyticOnNhd`: a function analytic on a preconnected open set that
  solves Heun's equation on a nonempty open subset solves it on the whole set off `0`, `1`, `a`.
* `TauCeti.eventuallyEq_mul_heunLocal`, `TauCeti.heunLocal_unique`: for `a ≠ 0` and
  `γ ∉ {0, -1, -2, …}`, a solution on a punctured neighbourhood of `0` that is analytic at `0` is
  `w(0) Hl` near `0`.

## Implementation notes

For `a ≠ 0`, convergence is a majorant argument for the recurrence
`cₙ₊₂ = Aₙ cₙ₊₁ + Bₙ cₙ`, in which
`Aₙ + Bₙ → 1` and `Bₙ → -1/a`: the quantity `max (η ‖cₙ₊₁‖) ‖cₙ₊₁ - cₙ‖` grows at most like `rⁿ`
for every `r > 1 / min 1 ‖a‖`. The accessory parameter enters `Aₙ` only through `q / Rₙ₊₁ → 0`, so
the majorant is uniform for `q` in a disc, and `Hl` and its derivative are entire in `q` by
Weierstrass's theorem on locally uniform limits. The equation is verified on coefficients: for a
power series `w = ∑ bₙ zⁿ`, `z² (z - 1)(z - a)` times the left-hand side of Heun's equation is the
power series whose coefficient of `zⁿ⁺²` is `Rₙ₊₁ bₙ₊₂ - (Qₙ₊₁ + q) bₙ₊₁ + Pₙ₊₁ bₙ`, and whose
coefficients of `z⁰` and `z¹` are `0` and `aγ b₁ - q b₀`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §3.3, (3.3.2)–(3.3.4), pp. 34–35.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, (8.4)–(8.6),
  pp. 143–144.
* *NIST Digital Library of Mathematical Functions*, 31.3.1–31.3.4.

The definitions, the majorant argument and the coefficient form of the equation are adapted from
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Heun/LocalSeries.lean` (`heunLocalCoeff`, `heunLocal`, `hasFPowerSeriesOnBall_heunLocal`,
`hasSum_heunOperator`, `heunLocal_isHeunSolutionOn`) and `DLMF/Heun/LocalSolutions.lean`
(`eventuallyEq_heunLocal_of_analyticAt`).
-/

public section

noncomputable section

open Complex Filter FormalMultilinearSeries Metric
open scoped Topology

namespace TauCeti

/-- The coefficient `Pⱼ = (j - 1 + α)(j - 1 + β)` of the three-term recurrence of the local Heun
function (DLMF 31.3.4). -/
def heunP (α β : ℂ) (j : ℕ) : ℂ := ((j : ℂ) - 1 + α) * ((j : ℂ) - 1 + β)

/-- The coefficient `Qⱼ = j((j - 1 + γ)(1 + a) + aδ + ε)` of the three-term recurrence of the
local Heun function, with `ε = α + β + 1 - γ - δ` (DLMF 31.3.4). -/
def heunQ (a α β γ δ : ℂ) (j : ℕ) : ℂ :=
  (j : ℂ) * (((j : ℂ) - 1 + γ) * (1 + a) + a * δ + heunEps α β γ δ)

/-- The coefficient `Rⱼ = a(j + 1)(j + γ)` of the three-term recurrence of the local Heun
function (DLMF 31.3.4). -/
def heunR (a γ : ℂ) (j : ℕ) : ℂ := a * ((j : ℂ) + 1) * ((j : ℂ) + γ)

/-- The Maclaurin coefficients `cⱼ` of the local Heun function `Hl(a, q; α, β, γ, δ; z)`
(DLMF 31.3.2–31.3.3): `c₀ = 1`, `c₁ = q/(aγ)` and `cⱼ₊₁ = ((Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁)/Rⱼ`. When
`a = 0` or `γ ∈ {0, -1, -2, …}` some denominator vanishes and Lean's convention `x / 0 = 0`
applies. -/
def heunLocalCoeff (a q α β γ δ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => q / (a * γ)
  | j + 2 =>
      ((heunQ a α β γ δ (j + 1) + q) * heunLocalCoeff a q α β γ δ (j + 1)
        - heunP α β (j + 1) * heunLocalCoeff a q α β γ δ j) / heunR a γ (j + 1)

/-- The local Heun function `Hl(a, q; α, β, γ, δ; z) = ∑ cⱼ zʲ` (DLMF 31.3.1). The series
converges on `‖z‖ < min 1 ‖a‖` (`TauCeti.hasSum_heunLocal`); elsewhere the value is Lean's `tsum`,
which is `0` for a divergent series. -/
def heunLocal (a q α β γ δ z : ℂ) : ℂ := ∑' j : ℕ, heunLocalCoeff a q α β γ δ j * z ^ j

variable {a q α β γ δ : ℂ}

/-- The defining formula of `Pⱼ`. -/
theorem heunP_def (α β : ℂ) (j : ℕ) : heunP α β j = ((j : ℂ) - 1 + α) * ((j : ℂ) - 1 + β) := (rfl)

/-- `Pₙ₊₁ = (n + α)(n + β)`. -/
theorem heunP_add_one (α β : ℂ) (n : ℕ) :
    heunP α β (n + 1) = ((n : ℂ) + α) * ((n : ℂ) + β) := by
  rw [heunP_def]
  push_cast
  ring

/-- `Pₙ₊₁ = 0` exactly when `α = -n` or `β = -n`. -/
@[simp]
theorem heunP_add_one_eq_zero_iff (α β : ℂ) (n : ℕ) :
    heunP α β (n + 1) = 0 ↔ α = -n ∨ β = -n := by
  simp only [heunP_add_one, mul_eq_zero, add_eq_zero_iff_eq_neg']

/-- The defining formula of `Qⱼ`. -/
theorem heunQ_def (a α β γ δ : ℂ) (j : ℕ) :
    heunQ a α β γ δ j = (j : ℂ) * (((j : ℂ) - 1 + γ) * (1 + a) + a * δ + heunEps α β γ δ) :=
  (rfl)

/-- The defining formula of `Rⱼ`. -/
theorem heunR_def (a γ : ℂ) (j : ℕ) : heunR a γ j = a * ((j : ℂ) + 1) * ((j : ℂ) + γ) := (rfl)

/-- `Rⱼ₊₁ = a (j + 2) (j + 1 + γ)`. -/
theorem heunR_add_one (a γ : ℂ) (j : ℕ) :
    heunR a γ (j + 1) = a * ((2 + j) * ((1 + γ) + j)) := by
  rw [heunR_def]
  push_cast
  ring

/-- The defining series of `Hl`. -/
theorem heunLocal_def (a q α β γ δ z : ℂ) :
    heunLocal a q α β γ δ z = ∑' j : ℕ, heunLocalCoeff a q α β γ δ j * z ^ j :=
  (rfl)

/-- For `a ≠ 0` and `γ ≠ -j`, the coefficient `Rⱼ` does not vanish. -/
theorem heunR_ne_zero (ha : a ≠ 0) {j : ℕ} (hγ : γ ≠ -j) : heunR a γ j ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ha (by exact_mod_cast j.succ_ne_zero)) fun h ↦ hγ ?_
  linear_combination h

/-- `c₀ = 1`. -/
@[simp] theorem heunLocalCoeff_zero : heunLocalCoeff a q α β γ δ 0 = 1 := (rfl)

/-- `c₁ = q/(aγ)`, which is `0` when `aγ = 0`. -/
@[simp] theorem heunLocalCoeff_one : heunLocalCoeff a q α β γ δ 1 = q / (a * γ) := (rfl)

/-- The recurrence of the coefficients of `Hl` as the definition gives it. -/
theorem heunLocalCoeff_add_two (j : ℕ) :
    heunLocalCoeff a q α β γ δ (j + 2) =
      ((heunQ a α β γ δ (j + 1) + q) * heunLocalCoeff a q α β γ δ (j + 1)
        - heunP α β (j + 1) * heunLocalCoeff a q α β γ δ j) / heunR a γ (j + 1) :=
  (rfl)

/-- The coefficients of `Hl` solve the recurrence `cⱼ₊₁ = ((Qⱼ + q)/Rⱼ) cⱼ + (-Pⱼ/Rⱼ) cⱼ₋₁` for
`j ≥ 1`. When some `Rⱼ` vanishes, both sides use `x / 0 = 0`. -/
theorem isRecurrenceSolution_heunLocalCoeff : IsRecurrenceSolution
    (fun n => -heunP α β n / heunR a γ n) (fun n => (heunQ a α β γ δ n + q) / heunR a γ n)
    (heunLocalCoeff a q α β γ δ) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [heunLocalCoeff_add_two, Nat.add_sub_cancel]
  ring

/-- The sequence of coefficients of `Hl` is not zero, since `c₀ = 1`. -/
@[simp] theorem heunLocalCoeff_ne_zero : heunLocalCoeff a q α β γ δ ≠ 0 := fun h => by
  simpa using congrFun h 0

/-- For `a ≠ 0`, `γ ∉ {-1, -2, …}` and `α, β ∉ {0, -1, -2, …}` the coefficients `-Pₙ/Rₙ` with
`n ≥ 1` are nonzero. -/
theorem neg_heunP_div_heunR_ne_zero (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n + 1))
    (hα : ∀ n : ℕ, α ≠ -n) (hβ : ∀ n : ℕ, β ≠ -n) ⦃n : ℕ⦄ (hn : 1 ≤ n) :
    -heunP α β n / heunR a γ n ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine div_ne_zero (neg_ne_zero.2 ?_) (heunR_ne_zero ha (by exact_mod_cast hγ n))
  simp [hα n, hβ n]

/-- The first relation `aγ c₁ = q c₀` of the coefficients of `Hl` (DLMF 31.3.2), for `aγ ≠ 0`. -/
theorem mul_heunLocalCoeff_one (ha : a ≠ 0) (hγ : γ ≠ 0) :
    a * γ * heunLocalCoeff a q α β γ δ 1 = q * heunLocalCoeff a q α β γ δ 0 := by
  rw [heunLocalCoeff_one, heunLocalCoeff_zero, mul_div_cancel₀ _ (mul_ne_zero ha hγ), mul_one]

/-- The three-term recurrence `Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁` of the coefficients of `Hl`
(DLMF 31.3.3), written for `j + 1 ≥ 1`, when `Rⱼ₊₁ ≠ 0`. -/
theorem heunR_mul_heunLocalCoeff_add_two {j : ℕ} (hR : heunR a γ (j + 1) ≠ 0) :
    heunR a γ (j + 1) * heunLocalCoeff a q α β γ δ (j + 2) =
      (heunQ a α β γ δ (j + 1) + q) * heunLocalCoeff a q α β γ δ (j + 1)
        - heunP α β (j + 1) * heunLocalCoeff a q α β γ δ j := by
  rw [heunLocalCoeff_add_two, mul_div_cancel₀ _ hR]

/-- If `cₘ₊₁ = cₘ₊₂ = 0` and `Rₘ₊₁ ≠ 0`, then the recurrence gives `Pₘ₊₁ cₘ = 0`. -/
theorem heunP_mul_heunLocalCoeff_eq_zero {m : ℕ} (hR : heunR a γ (m + 1) ≠ 0)
    (h₁ : heunLocalCoeff a q α β γ δ (m + 1) = 0) (h₂ : heunLocalCoeff a q α β γ δ (m + 2) = 0) :
    heunP α β (m + 1) * heunLocalCoeff a q α β γ δ m = 0 := by
  simpa [h₁, h₂] using heunR_mul_heunLocalCoeff_add_two (q := q) (δ := δ) (α := α) (β := β) hR

/-- For `a = 0` the coefficients `cⱼ` with `j ≥ 1` are `x / 0 = 0`. -/
theorem heunLocalCoeff_zero_left_succ (n : ℕ) : heunLocalCoeff 0 q α β γ δ (n + 1) = 0 := by
  rcases n with _ | n
  · simp
  · simp [heunLocalCoeff_add_two, heunR]

/-- For `a = 0` every coefficient of `Hl` of positive index is `x / 0 = 0`, so
`Hl(0, q; α, β, γ, δ; z) = 1` for every `z`. -/
@[simp] theorem heunLocal_zero_left (q α β γ δ z : ℂ) : heunLocal 0 q α β γ δ z = 1 := by
  rw [heunLocal_def, tsum_eq_single 0 fun j hj ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [heunLocalCoeff_zero_left_succ, zero_mul]]
  rw [heunLocalCoeff_zero, pow_zero, mul_one]

/-- `Hl(a, q; α, β, γ, δ; 0) = 1`. -/
@[simp] theorem heunLocal_zero : heunLocal a q α β γ δ 0 = 1 := by
  rw [heunLocal, tsum_eq_single 0 fun j hj ↦ by simp [zero_pow hj]]
  simp

/-! ### Convergence -/

/-- `j (b + c j) / Rⱼ₊₁` tends to `c / a`. -/
theorem tendsto_natCast_mul_div_heunR (a b c γ : ℂ) :
    Tendsto (fun j : ℕ ↦ (j : ℂ) * ((b + c * j) / heunR a γ (j + 1))) atTop (𝓝 (c / a)) := by
  have h₁ := tendsto_add_mul_div_add_mul_atTop_nhds 0 2 1 (one_ne_zero (α := ℂ))
  have h₂ := tendsto_add_mul_div_add_mul_atTop_nhds b (1 + γ) c (one_ne_zero (α := ℂ))
  have h := (h₁.mul h₂).const_mul a⁻¹
  rw [div_one, div_one, one_mul, ← div_eq_inv_mul] at h
  refine h.congr fun j ↦ ?_
  rw [heunR_add_one, div_mul_div_comm, ← div_eq_inv_mul, div_div, mul_div_assoc']
  congr 1 <;> ring

/-- `Pⱼ / Rⱼ → 1/a` as `j → ∞`; for `a = 0` both sides are `0`. -/
theorem tendsto_heunP_div_heunR (a α β γ : ℂ) :
    Tendsto (fun j : ℕ => heunP α β j / heunR a γ j) atTop (𝓝 a⁻¹) := by
  have h₁ := tendsto_add_mul_div_add_mul_atTop_nhds (α - 1) 1 1 (one_ne_zero (α := ℂ))
  have h₂ := tendsto_add_mul_div_add_mul_atTop_nhds (β - 1) γ 1 (one_ne_zero (α := ℂ))
  have h := (h₁.mul h₂).const_mul a⁻¹
  simp only [div_one, mul_one] at h
  refine h.congr fun j => ?_
  rw [heunP_def, heunR_def, div_mul_div_comm, ← div_eq_inv_mul, div_div]
  congr 1 <;> ring

/-- `(Qⱼ + q) / Rⱼ → 1 + 1/a` as `j → ∞`, for `a ≠ 0`. -/
theorem tendsto_heunQ_add_div_heunR (ha : a ≠ 0) (q α β γ δ : ℂ) :
    Tendsto (fun j : ℕ => (heunQ a α β γ δ j + q) / heunR a γ j) atTop (𝓝 (1 + a⁻¹)) := by
  have h₁ := tendsto_add_mul_div_add_mul_atTop_nhds 0 1 1 (one_ne_zero (α := ℂ))
  have h₂ := tendsto_add_mul_div_add_mul_atTop_nhds
    ((γ - 1) * (1 + a) + a * δ + heunEps α β γ δ) γ (1 + a) (one_ne_zero (α := ℂ))
  have h₃ := tendsto_add_mul_div_add_mul_atTop_nhds q 1 0 (one_ne_zero (α := ℂ))
  have h₄ := tendsto_add_mul_div_add_mul_atTop_nhds 1 γ 0 (one_ne_zero (α := ℂ))
  have h := ((h₁.mul h₂).add (h₃.mul h₄)).const_mul a⁻¹
  have he : a⁻¹ * (1 / 1 * ((1 + a) / 1) + 0 / 1 * (0 / 1)) = 1 + a⁻¹ := by
    field_simp
    ring
  rw [he] at h
  refine h.congr fun j => ?_
  rw [heunQ_def, heunR_def, div_mul_div_comm, div_mul_div_comm, ← add_div, ← div_eq_inv_mul,
    div_div]
  congr 1 <;> ring

/-- In the recurrence `cₙ₊₂ = Aₙ cₙ₊₁ + Bₙ cₙ` of the coefficients of `Hl`,
`Aₙ + Bₙ → 1` for `a ≠ 0`. -/
private theorem tendsto_heun_ratio_sum (a q α β γ δ : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ ↦ (heunQ a α β γ δ (n + 1) + q) / heunR a γ (n + 1) +
      -heunP α β (n + 1) / heunR a γ (n + 1) - 1) atTop (𝓝 0) := by
  have h := ((tendsto_heunQ_add_div_heunR ha q α β γ δ).add
    (tendsto_heunP_div_heunR a α β γ).neg).sub_const 1
  simpa [Function.comp_def, neg_div] using h.comp (tendsto_add_atTop_nat 1)

/-- In the recurrence `cₙ₊₂ = Aₙ cₙ₊₁ + Bₙ cₙ` of the coefficients of `Hl`, `Bₙ → -1/a`. -/
private theorem tendsto_neg_heunP_div_heunR_add_inv (a α β γ : ℂ) :
    Tendsto (fun n : ℕ ↦ -heunP α β (n + 1) / heunR a γ (n + 1) + 1 / a) atTop (𝓝 0) := by
  have h := (tendsto_heunP_div_heunR a α β γ).neg.add_const a⁻¹
  simpa [Function.comp_def, neg_div] using h.comp (tendsto_add_atTop_nat 1)

/-- The majorant step for the recurrence `cₙ₊₂ = Aₙ cₙ₊₁ + Bₙ cₙ` of the coefficients of `Hl`,
in which, for `a ≠ 0`, `Aₙ + Bₙ → 1` and `Bₙ → -1/a`: for every `r > 1 / min 1 ‖a‖` there is
`η > 0` such that `max (η ‖cₙ₊₁‖) ‖cₙ₊₁ - cₙ‖` eventually grows at most by the factor `r`,
uniformly for `q` in a disc. For `a = 0` the positive-index coefficients vanish and the bound is
immediate. -/
private theorem heunLocalCoeff_eventually_majorant (a α β γ δ : ℂ) (K : ℝ) {r : ℝ}
    (hr : 1 / min 1 ‖a‖ < r) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ q, ‖q‖ ≤ K →
      max (η * ‖heunLocalCoeff a q α β γ δ (n + 2)‖)
          ‖heunLocalCoeff a q α β γ δ (n + 2) - heunLocalCoeff a q α β γ δ (n + 1)‖ ≤
        r * max (η * ‖heunLocalCoeff a q α β γ δ (n + 1)‖)
          ‖heunLocalCoeff a q α β γ δ (n + 1) - heunLocalCoeff a q α β γ δ n‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨1, one_pos, .of_forall fun n q _ ↦ ?_⟩
    simp only [heunLocalCoeff_zero_left_succ, norm_zero, mul_zero, sub_zero, max_self]
    exact mul_nonneg (by simpa using hr.le) ((norm_nonneg _).trans (le_max_right _ _))
  have hρ : 0 < min 1 ‖a‖ := lt_min one_pos (norm_pos_iff.2 ha)
  have hia : 1 / ‖a‖ ≤ 1 / min 1 ‖a‖ := one_div_le_one_div_of_le hρ (min_le_right _ _)
  have hiρ : 1 ≤ 1 / min 1 ‖a‖ := by rw [le_div_iff₀ hρ, one_mul]; exact min_le_left _ _
  set ε := (r - 1 / min 1 ‖a‖) / 2 with hε_def
  have : 0 < ε := by linarith
  have hr1 : 1 / ‖a‖ + ε ≤ r := by linarith
  have hD : 0 < 1 / ‖a‖ + ε := by positivity
  set η := (r - 1) / (1 / ‖a‖ + ε)
  have hr2 : 1 + η * (1 / ‖a‖ + ε) ≤ r := by rw [div_mul_cancel₀ _ hD.ne']; linarith
  have hη : 0 < η := div_pos (by linarith) hD
  -- the part `q / Rₙ₊₁` of `Aₙ` tends to `0`, uniformly for `‖q‖ ≤ K`
  have hR : Tendsto (fun n : ℕ ↦ K * ‖(heunR a γ (n + 1))⁻¹‖) atTop (𝓝 0) := by
    have h := (tendsto_heun_ratio_sum a 1 α β γ δ ha).sub (tendsto_heun_ratio_sum a 0 α β γ δ ha)
    simpa using (h.congr (f₂ := fun n : ℕ ↦ (heunR a γ (n + 1))⁻¹) fun n ↦ by ring).norm.const_mul K
  refine ⟨η, hη, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_heun_ratio_sum a 0 α β γ δ ha) (η * ε / 4)
    (by positivity), hR.eventually_lt_const (show 0 < η * ε / 4 by positivity),
    Metric.tendsto_nhds.1 (tendsto_neg_heunP_div_heunR_add_inv a α β γ) (ε / 2)
    (by positivity)] with n h1 h3 h2 q hq
  rw [dist_zero_right] at h1 h2
  have h1' : ‖(heunQ a α β γ δ (n + 1) + q) / heunR a γ (n + 1) +
      -heunP α β (n + 1) / heunR a γ (n + 1) - 1‖ ≤ η * ε / 2 := by
    have hq' : ‖q * (heunR a γ (n + 1))⁻¹‖ ≤ K * ‖(heunR a γ (n + 1))⁻¹‖ := by
      rw [norm_mul]
      gcongr
    refine (congrArg _ (by ring)).trans_le ((norm_add_le ((heunQ a α β γ δ (n + 1) + 0) /
      heunR a γ (n + 1) + -heunP α β (n + 1) / heunR a γ (n + 1) - 1)
      (q * (heunR a γ (n + 1))⁻¹)).trans ?_)
    linarith
  apply max_mul_norm_sub_le_of_eq_mul_add_mul (μ := 1 / a) (by linarith : 0 ≤ η)
    (by simpa using hr1) (by simpa using hr2) _ h1' h2.le
  rw [heunLocalCoeff_add_two]
  ring

/-- The coefficients `cₙ` of `Hl` are entire functions of `q`. -/
@[fun_prop]
theorem differentiable_heunLocalCoeff (a α β γ δ : ℂ) (n : ℕ) :
    Differentiable ℂ fun q ↦ heunLocalCoeff a q α β γ δ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [heunLocalCoeff_one, div_eq_mul_inv]; fun_prop
  | more n ih₀ ih₁ =>
    simp only [heunLocalCoeff_add_two, div_eq_mul_inv]
    fun_prop

/-- **The majorant bound, uniformly in the accessory parameter.** For `0 ≤ t < min 1 ‖a‖` the
series `∑ ‖cₙ‖ tⁿ` of the coefficients of `Hl` has a summable majorant that does not depend on `q`
in a disc `‖q‖ ≤ K`. -/
theorem exists_summable_norm_heunLocalCoeff_mul_pow_le (α β γ δ : ℂ) (K : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < min 1 ‖a‖) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ q, ‖q‖ ≤ K → ∀ n, ‖heunLocalCoeff a q α β γ δ n‖ * t ^ n ≤ u n := by
  have hρ : 0 < min 1 ‖a‖ := ht0.trans_lt ht
  set r := 2 / (t + min 1 ‖a‖) with hr
  have htρ : 0 < t + min 1 ‖a‖ := by linarith
  have hr0 : 1 / min 1 ‖a‖ < r := by rw [hr, div_lt_div_iff₀ hρ htρ]; linarith
  have : 0 < r := by positivity
  have hrt : r * t < 1 := by rw [hr, div_mul_eq_mul_div, div_lt_one htρ]; linarith
  obtain ⟨η, hη, hev⟩ := heunLocalCoeff_eventually_majorant a α β γ δ K hr0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- every coefficient is bounded for `‖q‖ ≤ K`
  have hbdd (n : ℕ) : ∃ C, ∀ q, ‖q‖ ≤ K → ‖heunLocalCoeff a q α β γ δ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn
      (differentiable_heunLocalCoeff a α β γ δ n).continuous.continuousOn
    exact ⟨C, fun q hq ↦ hC q (mem_closedBall_zero_iff.2 hq)⟩
  choose C hC using hbdd
  set M := max (η * C (N + 1)) (C (N + 1) + C N)
  -- from the index `N` on, the majorant grows at most like `rᵏ`
  have hgrow {q : ℂ} (hq : ‖q‖ ≤ K) (k : ℕ) :
      max (η * ‖heunLocalCoeff a q α β γ δ (N + k + 1)‖)
        ‖heunLocalCoeff a q α β γ δ (N + k + 1) - heunLocalCoeff a q α β γ δ (N + k)‖ ≤
      r ^ k * M := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact max_le_max (by gcongr; exact hC _ q hq)
        ((norm_sub_le _ _).trans (add_le_add (hC _ q hq) (hC _ q hq)))
    | succ k ih =>
      refine (hN (N + k) (Nat.le_add_right N k) q hq).trans ?_
      rw [pow_succ', mul_assoc]
      gcongr
  refine ⟨fun n ↦ if n ≤ N then C n * t ^ n else
    (r * t) ^ (n - (N + 1)) * (M / η * t ^ (N + 1)), ?_, fun q hq n ↦ ?_⟩
  · refine (summable_nat_add_iff (N + 1)).1 (((summable_geometric_of_lt_one (by positivity)
      hrt).mul_right (M / η * t ^ (N + 1))).congr fun k ↦ ?_)
    rw [ite_eq_right (by lia), Nat.add_sub_cancel]
  · dsimp only
    split_ifs with hn
    · gcongr
      exact hC n q hq
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hn)
      have h : ‖heunLocalCoeff a q α β γ δ (N + k + 1)‖ ≤ r ^ k * M / η := by
        rw [le_div_iff₀' hη]
        exact (le_max_left _ _).trans (hgrow hq k)
      calc _ ≤ r ^ k * M / η * t ^ (N + k + 1) := by gcongr
        _ = _ := by
          rw [show N + k + 1 - (N + 1) = k by lia, mul_pow]
          ring

/-- The Maclaurin series of `Hl` has radius of convergence at least `min 1 ‖a‖`. -/
theorem le_radius_heunLocalSeries :
    ENNReal.ofReal (min 1 ‖a‖) ≤ (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
  refine (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).le_radius_of_summable ?_
  have ht' : (t : ℝ) < min 1 ‖a‖ := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at ht
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_heunLocalCoeff_mul_pow_le α β γ δ ‖q‖
    t.val_nonneg ht'
  exact .of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ by simpa [ofScalars_norm] using hle q le_rfl n) hu

/-- For `a ≠ 0`, `Hl` is the sum of its Maclaurin series on the disc `‖z‖ < min 1 ‖a‖`. -/
theorem hasFPowerSeriesOnBall_heunLocal (ha : a ≠ 0) :
    HasFPowerSeriesOnBall (heunLocal a q α β γ δ) (ofScalars ℂ (heunLocalCoeff a q α β γ δ)) 0
      (ENNReal.ofReal (min 1 ‖a‖)) := by
  have hpos : 0 < ENNReal.ofReal (min 1 ‖a‖) :=
    ENNReal.ofReal_pos.2 (lt_min one_pos (norm_pos_iff.2 ha))
  exact hasFPowerSeriesOnBall_tsum_mul_pow _ hpos le_radius_heunLocalSeries

/-- The Maclaurin series of `Hl(a, q; α, β, γ, δ; z)` converges to it on `‖z‖ < min 1 ‖a‖`
(DLMF 31.3.1). For `a = 0` this disc is empty. -/
theorem hasSum_heunLocal {z : ℂ} (hz : z ∈ ball (0 : ℂ) (min 1 ‖a‖)) :
    HasSum (fun j ↦ heunLocalCoeff a q α β γ δ j * z ^ j) (heunLocal a q α β γ δ z) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hz
  exact (hasFPowerSeriesOnBall_heunLocal ha).hasSum_ofScalars
    (eNorm_lt_ofReal_iff.2 (mem_ball_zero_iff.1 hz))

/-- `Hl` is analytic on the disc `‖z‖ < min 1 ‖a‖`. -/
theorem analyticOnNhd_heunLocal :
    AnalyticOnNhd ℂ (heunLocal a q α β γ δ) (ball 0 (min 1 ‖a‖)) := fun z hz ↦ by
  have ha : a ≠ 0 := by rintro rfl; simp at hz
  exact (hasFPowerSeriesOnBall_heunLocal ha).analyticAt_of_mem (by rwa [eball_ofReal])

/-! ### Dependence on the accessory parameter -/

/-- The local Heun function is jointly analytic in the accessory parameter and the variable
throughout the open disc `‖z‖ < min 1 ‖a‖`. -/
theorem analyticOnNhd_heunLocal_prod :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ heunLocal a p.1 α β γ δ p.2)
      (Set.univ ×ˢ ball 0 (min 1 ‖a‖)) := by
  rintro ⟨q, z⟩ ⟨_, hz⟩
  obtain ⟨t, hzt, ht⟩ := exists_between (mem_ball_zero_iff.1 hz)
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_heunLocalCoeff_mul_pow_le α β γ δ (‖q‖ + 1)
    ((norm_nonneg z).trans hzt.le) ht
  refine analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional
    (F := fun n (p : ℂ × ℂ) ↦ heunLocalCoeff a p.1 α β γ δ n * p.2 ^ n)
    (s := ball 0 (‖q‖ + 1) ×ˢ ball 0 t) hu
    (fun n ↦ (((differentiable_heunLocalCoeff a α β γ δ n).comp differentiable_fst).mul
      (by fun_prop)).differentiableOn)
    (isOpen_ball.prod isOpen_ball) ?_ (q, z) ⟨by simp, mem_ball_zero_iff.2 hzt⟩
  rintro n ⟨b, w⟩ ⟨hb, hw⟩
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w)
    (mem_ball_zero_iff.1 hw).le n) (norm_nonneg _)).trans (hle b (mem_ball_zero_iff.1 hb).le n)

/-- For `z` in the disc `‖z‖ < min 1 ‖a‖`, `Hl(a, q; α, β, γ, δ; z)` is an entire function of the
accessory parameter `q`. -/
theorem differentiable_heunLocal (α β γ δ : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (min 1 ‖a‖)) :
    Differentiable ℂ fun q ↦ heunLocal a q α β γ δ z := fun q ↦
  (analyticOnNhd_heunLocal_prod (a := a) (α := α) (β := β) (γ := γ) (δ := δ)
    (q, z) ⟨Set.mem_univ _, hz⟩).differentiableAt.comp (f := fun b ↦ (b, z)) q
      (differentiableAt_id.prodMk (differentiableAt_const z))

/-- For `z` in the disc `‖z‖ < min 1 ‖a‖`, the derivative of `Hl(a, q; α, β, γ, δ; ·)` at `z` is an
entire function of the accessory parameter `q`. -/
theorem differentiable_deriv_heunLocal (α β γ δ : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (min 1 ‖a‖)) :
    Differentiable ℂ fun q ↦ deriv (heunLocal a q α β γ δ) z := fun q ↦
  (analyticOnNhd_heunLocal_prod (a := a) (α := α) (β := β) (γ := γ) (δ := δ)
    (q, z) ⟨Set.mem_univ _, hz⟩).contDiffAt.differentiableAt_deriv_snd

/-! ### The equation on coefficients -/

/-- The coefficient of `zⁿ` in the power series of `z² (z - 1)(z - a)` times the left-hand side
of Heun's equation applied to `∑ bₙ zⁿ`. -/
private def heunResidual (a q α β γ δ : ℂ) (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => a * γ * b 1 - q * b 0
  | k + 2 => heunR a γ (k + 1) * b (k + 2) - (heunQ a α β γ δ (k + 1) + q) * b (k + 1)
      + heunP α β (k + 1) * b k

/-- `z² (z - 1)(z - a)` times the left-hand side of Heun's equation, in terms of the values
`z² w''`, `z w'`, `w`, for `z ≠ 1, a` (at `z = 0` both sides are `0`). -/
private theorem heun_lhs_mul {z W₂ W₁ W₀ : ℂ} (h₁ : z ≠ 1) (ha : z ≠ a) :
    z ^ 2 * (z - 1) * (z - a) * (W₂ + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * W₁
      + (α * β * z - q) / (z * (z - 1) * (z - a)) * W₀) =
    (z ^ 2 - (1 + a) * z + a) * (z ^ 2 * W₂) + ((γ + δ + heunEps α β γ δ) * z ^ 2
      - (γ * (1 + a) + δ * a + heunEps α β γ δ) * z + γ * a) * (z * W₁)
      + (α * β * z ^ 2 - q * z) * W₀ := by
  rcases eq_or_ne z 0 with rfl | h₀
  · simp
  have h₁' : z - 1 ≠ 0 := sub_ne_zero.2 h₁
  have ha' : z - a ≠ 0 := sub_ne_zero.2 ha
  field_simp
  ring

/-- For a power series `w = ∑ bₙ zⁿ`, `z² (z - 1)(z - a)` times the left-hand side of Heun's
equation, written with `z² w''` and `z w'`, is the power series with coefficients
`heunResidual a q α β γ δ b`. -/
private theorem hasSum_heunResidual {b : ℕ → ℂ} {w : ℂ → ℂ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall w (ofScalars ℂ b) 0 r) {z : ℂ} (hz : ‖z‖ₑ < r) :
    HasSum (fun n ↦ heunResidual a q α β γ δ b n * z ^ n)
      ((z ^ 2 - (1 + a) * z + a) * (z ^ 2 * deriv (deriv w) z) + ((γ + δ + heunEps α β γ δ) * z ^ 2
        - (γ * (1 + a) + δ * a + heunEps α β γ δ) * z + γ * a) * (z * deriv w z)
        + (α * β * z ^ 2 - q * z) * w z) := by
  set ε := heunEps α β γ δ
  have hF := h.hasSum_ofScalars hz
  have hY := h.hasSum_mul_deriv_ofScalars hz
  have hX := h.hasSum_sq_mul_deriv_deriv_ofScalars hz
  -- the parts of the series multiplying `1`, `z` and `z²`
  have hS := (hX.mul_left a).add (hY.mul_left (γ * a))
  have hU := ((hX.mul_left (-(1 + a))).add (hY.mul_left (-(γ * (1 + a) + δ * a + ε)))).add
    (hF.mul_left (-q))
  have hV := ((hX.add (hY.mul_left (γ + δ + ε))).add (hF.mul_left (α * β))).mul_left (z ^ 2)
  have hS2 := (hasSum_nat_add_iff' 2).mpr hS
  have hU1 := ((hasSum_nat_add_iff' 1).mpr hU).mul_left z
  refine (hasSum_nat_add_iff' 2).mp ?_
  convert (hS2.add hU1).add hV using 1
  · funext n
    simp only [heunResidual, heunR, heunQ, heunP, ε, heunEps]
    push_cast
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, heunResidual, Nat.cast_zero,
      Nat.cast_one]
    ring

/-- The coefficients of `Hl` make the residual vanish, for `a ≠ 0` and `γ ∉ {0, -1, -2, …}`. -/
private theorem heunResidual_heunLocalCoeff (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n) (n : ℕ) :
    heunResidual a q α β γ δ (heunLocalCoeff a q α β γ δ) n = 0 := by
  rcases n with _ | _ | k
  · rfl
  · rw [heunResidual, mul_heunLocalCoeff_one ha (by simpa using hγ 0), sub_self]
  · rw [heunResidual, heunR_mul_heunLocalCoeff_add_two (heunR_ne_zero ha (hγ (k + 1))),
      sub_sub_cancel_left, neg_add_cancel]

/-- For `γ ∉ {0, -1, -2, …}`, `Hl` solves Heun's equation on the disc `‖z‖ < min 1 ‖a‖`
minus `0`. For `a = 0` this set is empty. -/
theorem isHeunSolutionOn_heunLocal (hγ : ∀ n : ℕ, γ ≠ -n) :
    IsHeunSolutionOn a q α β γ δ (heunLocal a q α β γ δ) (ball 0 (min 1 ‖a‖) \ {0}) := by
  refine ⟨fun z hz ↦ (analyticOnNhd_heunLocal z hz.1).differentiableAt.differentiableWithinAt,
    fun z ⟨hz, hz0⟩ ↦ ?_⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hz
  have hz1 : z ≠ 1 := ne_of_mem_of_not_mem hz (by simp)
  have hza : z ≠ a := ne_of_mem_of_not_mem hz (by simp)
  have hT := hasSum_heunResidual (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    (hasFPowerSeriesOnBall_heunLocal (q := q) (α := α) (β := β) (γ := γ) (δ := δ) ha) (z := z)
    (eNorm_lt_ofReal_iff.2 (mem_ball_zero_iff.1 hz))
  simp only [heunResidual_heunLocalCoeff ha hγ, zero_mul] at hT
  rw [← heun_lhs_mul hz1 hza] at hT
  have hne : z ^ 2 * (z - 1) * (z - a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) (sub_ne_zero.2 hz1)) (sub_ne_zero.2 hza)
  exact (mul_eq_zero.1 (hasSum_zero.unique hT).symm).resolve_left hne

/-- **The local Heun function** (DLMF 31.3.1–31.3.4). The Maclaurin series of `Hl` converges to
it on `‖z‖ < min 1 ‖a‖`, its sum is analytic there with value `1` at `0`, and, for
`γ ∉ {0, -1, -2, …}`, it solves Heun's equation on that disc minus `0`. For `a = 0` the disc is
empty. -/
theorem heunLocal_isHeunSolutionOn (hγ : ∀ n : ℕ, γ ≠ -n) :
    (∀ z ∈ ball (0 : ℂ) (min 1 ‖a‖),
      HasSum (fun j ↦ heunLocalCoeff a q α β γ δ j * z ^ j) (heunLocal a q α β γ δ z)) ∧
    AnalyticOnNhd ℂ (heunLocal a q α β γ δ) (ball 0 (min 1 ‖a‖)) ∧
    heunLocal a q α β γ δ 0 = 1 ∧
    IsHeunSolutionOn a q α β γ δ (heunLocal a q α β γ δ) (ball 0 (min 1 ‖a‖) \ {0}) :=
  ⟨fun _ hz ↦ hasSum_heunLocal hz, analyticOnNhd_heunLocal, heunLocal_zero,
    isHeunSolutionOn_heunLocal hγ⟩

/-! ### Uniqueness -/

/-- For `γ ∉ {0, -1, -2, …}` and `a ≠ 0`, a coefficient sequence that makes the residual vanish is
a multiple of the coefficients of `Hl`. -/
private theorem eq_mul_heunLocalCoeff (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n) {b : ℕ → ℂ}
    (hE : heunResidual a q α β γ δ b = 0) (n : ℕ) : b n = b 0 * heunLocalCoeff a q α β γ δ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 := congrFun hE 1
    simp only [heunResidual, Pi.zero_apply] at h1
    have hγ0 : γ ≠ 0 := by simpa using hγ 0
    rw [heunLocalCoeff_one]
    field_simp
    linear_combination h1
  | more k ih₀ ih₁ =>
    have h2 := congrFun hE (k + 2)
    simp only [heunResidual, Pi.zero_apply, ih₁, ih₀] at h2
    rw [heunLocalCoeff_add_two, mul_div_assoc', eq_div_iff (heunR_ne_zero ha (hγ (k + 1)))]
    linear_combination h2

/-- **Uniqueness of the local solution.** For `a ≠ 0` and `γ ∉ {0, -1, -2, …}`, a solution of
Heun's equation on `U \ {0}`, for a neighbourhood `U` of `0`, that is analytic at `0` agrees with
`w(0) Hl` near `0`. -/
theorem eventuallyEq_mul_heunLocal (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n) {w : ℂ → ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 (0 : ℂ)) (hw : IsHeunSolutionOn a q α β γ δ w (U \ {0}))
    (hw0 : AnalyticAt ℂ w 0) :
    w =ᶠ[𝓝 0] fun z ↦ w 0 * heunLocal a q α β γ δ z := by
  obtain ⟨p, R, hp⟩ := hw0
  set b : ℕ → ℂ := p.coeff
  have hp' : HasFPowerSeriesOnBall w (ofScalars ℂ b) 0 R := by rwa [ofScalars_coeff]
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨t, -, ht, htR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hp.r_pos
  set r := min t (min ρ (min 1 ‖a‖))
  have hr : 0 < r :=
    lt_min (ENNReal.ofReal_pos.1 ht) (lt_min hρ (lt_min one_pos (norm_pos_iff.2 ha)))
  have hzR {z : ℂ} (hz : ‖z‖ < r) : ‖z‖ₑ < R :=
    (eNorm_lt_ofReal_iff.2 (hz.trans_le (min_le_left _ _))).trans htR
  have hE : heunResidual a q α β γ δ b = 0 := by
    refine eq_of_forall_norm_lt_hasSum_mul_pow (f := fun _ ↦ 0) hr (fun z hz ↦ ?_)
      fun z _ ↦ by simp
    convert hasSum_heunResidual (q := q) (α := α) (β := β) (γ := γ) (δ := δ) hp' (hzR hz) using 1
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hzb : z ∈ ball (0 : ℂ) (min 1 ‖a‖) :=
      mem_ball_zero_iff.2 (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hz1 : z ≠ 1 := ne_of_mem_of_not_mem hzb (by simp)
    have hza : z ≠ a := ne_of_mem_of_not_mem hzb (by simp)
    have hzU : z ∈ U \ {0} :=
      ⟨hρU (mem_ball_zero_iff.2 (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))), hz0⟩
    rw [← heun_lhs_mul hz1 hza, hw.eq hzU, mul_zero]
  have hb0 : b 0 = w 0 := by simpa using hp.coeff_zero
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  rw [mem_ball_zero_iff] at hz
  refine (hp'.hasSum_ofScalars (hzR hz)).unique ?_
  rw [← hb0]
  convert (hasSum_heunLocal (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    (mem_ball_zero_iff.2 (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).mul_left
    (b 0) using 1
  funext n
  rw [eq_mul_heunLocalCoeff ha hγ hE n, mul_assoc]

/-- **Uniqueness of the local solution.** For `a ≠ 0` and `γ ∉ {0, -1, -2, …}`, a solution of
Heun's equation on a punctured disc `0 < ‖z‖ < r` that extends analytically to `0` with value `1`
is `Hl` near `0`. -/
theorem heunLocal_unique (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n) {w : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hw : IsHeunSolutionOn a q α β γ δ w (ball 0 r \ {0})) (hw0 : AnalyticAt ℂ w 0)
    (hw1 : w 0 = 1) :
    w =ᶠ[𝓝 0] heunLocal a q α β γ δ := by
  simpa [hw1] using eventuallyEq_mul_heunLocal ha hγ (ball_mem_nhds 0 hr) hw hw0

/-- Heun's operator `D` applied to a function analytic at `z` is analytic at `z`. -/
theorem _root_.AnalyticAt.heunOperator {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (TauCeti.heunOperator a α β γ δ f) z := by
  have h1 := hf.deriv
  have _ := h1.deriv
  rw [show TauCeti.heunOperator a α β γ δ f = _ from funext (heunOperator_apply a α β γ δ f)]
  fun_prop

/-- Heun's operator `D` applied to a function analytic on a neighbourhood of `s` is analytic on a
neighbourhood of `s`. -/
theorem _root_.AnalyticOnNhd.heunOperator {f : ℂ → ℂ} {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (TauCeti.heunOperator a α β γ δ f) s :=
  fun z hz ↦ (hf z hz).heunOperator

open Set in
/-- A function that is analytic on a preconnected open set `U` and solves Heun's equation on a
nonempty open subset `V ⊆ U` solves it on `U` without the singular points `0`, `1` and `a`. -/
theorem IsHeunSolutionOn.of_analyticOnNhd {w : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHeunSolutionOn a q α β γ δ w V) (hU : IsPreconnected U) (hw : AnalyticOnNhd ℂ w U)
    (hV : IsOpen V) (hVU : V ⊆ U) (hne : V.Nonempty) :
    IsHeunSolutionOn a q α β γ δ w (U \ {0, 1, a}) := by
  -- The equation, cleared of denominators, is the vanishing of a function analytic on `U`.
  set E : ℂ → ℂ := fun z ↦ heunOperator a α β γ δ w z - q * w z
  have hE : AnalyticOnNhd ℂ E U := hw.heunOperator.sub (analyticOnNhd_const.mul hw)
  have hfin : ({0, 1, a} : Set ℂ).Finite := toFinite _
  obtain ⟨z₀, hz₀V, hz₀⟩ := (hfin.countable.dense_compl ℂ).inter_open_nonempty V hV hne
  have h₀ : E =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hV.sdiff hfin.isClosed).mem_nhds ⟨hz₀V, hz₀⟩] with z hz
    exact sub_eq_zero.mpr
      (((isHeunSolutionOn_iff_eq_mul fun _ ↦ And.right).mp (h.mono sdiff_subset)).2 z hz)
  have hE0 := hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (hVU hz₀V) h₀
  exact (isHeunSolutionOn_iff_eq_mul fun _ ↦ And.right).mpr
    ⟨hw.differentiableOn.mono sdiff_subset, fun z hz ↦ sub_eq_zero.mp (hE0 hz.1)⟩

end TauCeti
