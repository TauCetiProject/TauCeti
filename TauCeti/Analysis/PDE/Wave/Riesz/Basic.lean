/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Orthochronous
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski.Orthochronous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz functions on Minkowski space

Let `E` be a real inner product space of dimension `n`, and write points of Minkowski space
`ℝ × E` as `(t, x)`, with `γ(t, x) = t² - ‖x‖²`. For `α ∈ ℂ` the *Riesz constant* is

`C(α, n) = 2^{1-α} π^{(1-n)/2} / (Γ(α/2) Γ((α - n + 1)/2))`

(`TauCeti.Minkowski.rieszConst`), an entire function of `α` since `1/Γ` is entire, and the
(future) *Riesz function* is

`R(α)(t, x) = C(α, n) γ(t, x)^{(α-n-1)/2}` for `‖x‖ < t`, and `R(α)(t, x) = 0` otherwise

(`TauCeti.Minkowski.rieszFunction`). Marcel Riesz's family `R(α)` interpolates the iterated
fundamental solutions of the wave operator `□ = ∂ₜ² - Δ`: for `Re α > n - 1` the function `R(α)`
is locally integrable, hence a distribution, the family continues analytically to all `α ∈ ℂ`, and
`□R(α + 2) = R(α)`, `R(0) = δ₀`, so that `R(2)` is the retarded fundamental solution of `□`. This
file sets up the constant and the function and proves the facts that hold before any continuation.
The namespace `TauCeti.Minkowski` separates these flat objects from their curved analogues on
convex domains of a Lorentzian manifold.

## Main results

All declarations are in the namespace `TauCeti.Minkowski`.

* `differentiable_rieszConst`: `α ↦ C(α, n)` is entire.
* `rieszConst_eq_mul_rieszConst_add_two`: `C(α, n) = α (α - n + 1) C(α + 2, n)`.
* `rieszConst_eq_zero_iff`: `C(α, n) = 0` exactly when `α ∈ {0, -2, -4, …}` or
  `α ∈ {n - 1, n - 3, …}`.
* `rieszConst_ofReal`, `rieszConst_pos`, `rieszConst_nonneg`: for real `α` the constant is real,
  and positive for `α > max 0 (n - 1)`.
* `rieszConst_add_two_mul`:
  `C(α + 2k, n) = 2^{1-α} π^{(1-n)/2} 4⁻ᵏ / (Γ(α/2 + k) Γ((α - n + 1)/2 + k))`.
* `summable_pow_mul_norm_rieszConst_add_two_mul`: `∑ₖ cᵏ ‖C(α + 2k, n)‖` converges for every `c`.
* `norm_rieszFunction_le_of_fst_le`: for `Re α ≥ n + 1` and `T ≥ 0`, `R(α)` is bounded on
  `{t ≤ T}` by `‖C(α, n)‖ T^{Re α - n - 1}`.
* `support_rieszFunction_subset`: `R(α)` is supported in the interior of the future cone.
* `mul_rieszFunction`: `γ R(α) = α (α - n + 1) R(α + 2)` pointwise, for every `α`.
* `rieszFunction_nonneg`: `R(α) ≥ 0` for real `α ≥ max 0 (n - 1)`.
* `rieszFunction_map_of_mem_orthochronousSubgroup`: `R(α)` is invariant under the orthochronous
  isometries of the Minkowski form.
* `rieszFunction_smul`: `R(α)` is homogeneous of degree `α - n - 1`.
* `continuous_rieszFunction`: `R(α)` is continuous for `Re α > n + 1`.
* `integrableOn_rieszFunction`, `locallyIntegrable_rieszFunction`: for `Re α > n - 1` and
  `n ≥ 1`, `R(α)` is integrable on every half-space `{t < T}`, and in particular locally
  integrable, for the product of Lebesgue measure in `t` and any Haar measure in `x`.

## Implementation notes

Local integrability is proved by Tonelli's theorem, integrating in `t` first. Put
`β = (Re α - n - 1)/2 > -1`. On the cone, `γ^β = (t - ‖x‖)^β (t + ‖x‖)^β`; the factor
`(t - ‖x‖)^β` is integrable in `t` because `β > -1`, and `(t + ‖x‖)^β ≤ (2‖x‖)^β + (2T)^β` for
`‖x‖ < t < T` is integrable over the ball `‖x‖ < T` because `β > -1 ≥ -n`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  ESI Lectures in Mathematics and Physics, EMS, 2007, Definition 1.2.1 and Lemma 1.2.2.
* M. Riesz, *L'intégrale de Riemann–Liouville et le problème de Cauchy*, Acta Math. **81**
  (1949), 1–223.
-/

public section

noncomputable section

open Complex MeasureTheory Module Set
open scoped ComplexOrder ENNReal

namespace TauCeti.Minkowski

/-! ### The Riesz constant -/

/-- The *Riesz constant* `C(α, n) = 2^{1-α} π^{(1-n)/2} / (Γ(α/2) Γ((α - n + 1)/2))`, the
normalisation of the Riesz function in space dimension `n`. It is entire in `α`
(`TauCeti.Minkowski.differentiable_rieszConst`), with `1/Γ` read as `(Γ ·)⁻¹`. -/
def rieszConst (n : ℕ) (α : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - α) * (Real.pi : ℂ) ^ ((1 - n : ℂ) / 2) * (Gamma (α / 2))⁻¹ *
    (Gamma ((α - n + 1) / 2))⁻¹

/-- The defining formula `C(α, n) = 2^{1-α} π^{(1-n)/2} (Γ(α/2))⁻¹ (Γ((α - n + 1)/2))⁻¹` of the
Riesz constant, for every `α ∈ ℂ`. -/
theorem rieszConst_def (n : ℕ) (α : ℂ) :
    rieszConst n α = (2 : ℂ) ^ (1 - α) * (Real.pi : ℂ) ^ ((1 - n : ℂ) / 2) *
      (Gamma (α / 2))⁻¹ * (Gamma ((α - n + 1) / 2))⁻¹ :=
  (rfl)

/-- The Riesz constant is an entire function of `α`. -/
theorem differentiable_rieszConst (n : ℕ) : Differentiable ℂ (rieszConst n) := by
  have h2 : Differentiable ℂ fun α : ℂ ↦ (2 : ℂ) ^ (1 - α) :=
    fun α ↦ (differentiableAt_id.const_sub 1).const_cpow (Or.inl two_ne_zero)
  exact ((h2.mul_const _).mul (differentiable_one_div_Gamma.comp
    (differentiable_id.div_const 2))).mul (differentiable_one_div_Gamma.comp
      (((differentiable_id.sub_const _).add_const 1).div_const 2))

/-- The recursion `C(α, n) = α (α - n + 1) C(α + 2, n)` of the Riesz constant, from
`Γ(z + 1) = z Γ(z)`. It holds for every `α`, both sides vanishing at `α = 0` and `α = n - 1`. -/
theorem rieszConst_eq_mul_rieszConst_add_two (n : ℕ) (α : ℂ) :
    rieszConst n α = α * (α - n + 1) * rieszConst n (α + 2) := by
  have h2 : (2 : ℂ) ^ (1 - α) = 4 * (2 : ℂ) ^ (1 - (α + 2)) := by
    rw [show 1 - α = 1 - (α + 2) + 2 by ring, cpow_add _ _ two_ne_zero]
    norm_num [mul_comm]
  have h3 : (α + 2) / 2 = α / 2 + 1 := by ring
  have h4 : (α + 2 - n + 1) / 2 = (α - n + 1) / 2 + 1 := by ring
  simp only [rieszConst_def, h2, h3, h4, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α / 2),
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((α - n + 1) / 2)]
  ring

/-- `C(0, n) = 0`, since `1/Γ(0) = 0`. -/
@[simp]
theorem rieszConst_zero (n : ℕ) : rieszConst n 0 = 0 := by
  simp [rieszConst_def]

/-- The zeros of the Riesz constant: `C(α, n) = 0` exactly when `α ∈ {0, -2, -4, …}` (the poles
of `Γ(α/2)`) or `α ∈ {n - 1, n - 3, n - 5, …}` (the poles of `Γ((α - n + 1)/2)`). -/
theorem rieszConst_eq_zero_iff (n : ℕ) (α : ℂ) :
    rieszConst n α = 0 ↔ (∃ k : ℕ, α = -(2 * k)) ∨ ∃ j : ℕ, α = n - 1 - 2 * j := by
  have h2 : (2 : ℂ) ^ (1 - α) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hπ : (Real.pi : ℂ) ^ ((1 - n : ℂ) / 2) ≠ 0 := by
    simp [cpow_eq_zero_iff, Real.pi_ne_zero]
  simp only [rieszConst_def, mul_eq_zero, h2, hπ, false_or, inv_eq_zero, Gamma_eq_zero_iff]
  refine or_congr (exists_congr fun k ↦ ?_) (exists_congr fun j ↦ ?_) <;>
    exact ⟨fun h ↦ by linear_combination 2 * h, fun h ↦ by linear_combination h / 2⟩

/-- `C(n - 1, n) = 0`, since `1/Γ(0) = 0`. -/
@[simp]
theorem rieszConst_natCast_sub_one (n : ℕ) : rieszConst n (n - 1) = 0 :=
  (rieszConst_eq_zero_iff n _).2 (Or.inr ⟨0, by simp⟩)

/-- In odd space dimension at least three the Riesz constant vanishes at order two. -/
theorem rieszConst_two {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) : rieszConst n 2 = 0 := by
  obtain ⟨_ | k, hk⟩ := hodd
  · omega
  refine (rieszConst_eq_zero_iff _ _).mpr (.inr ⟨k, ?_⟩)
  rw [hk]
  push_cast
  ring

/-- For real `α` the Riesz constant is the real number
`2^{1-α} π^{(1-n)/2} / (Γ(α/2) Γ((α - n + 1)/2))`. -/
theorem rieszConst_ofReal (n : ℕ) (x : ℝ) :
    rieszConst n x = ((2 : ℝ) ^ (1 - x) * Real.pi ^ ((1 - n : ℝ) / 2) *
      (Real.Gamma (x / 2))⁻¹ * (Real.Gamma ((x - n + 1) / 2))⁻¹ : ℝ) := by
  simp only [rieszConst_def, ofReal_mul, ofReal_inv, ← Gamma_ofReal,
    ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_cpow Real.pi_pos.le]
  push_cast
  ring

/-- For real `α` with `α > 0` and `α > n - 1` the Riesz constant is positive. -/
theorem rieszConst_pos {n : ℕ} {x : ℝ} (hx : 0 < x) (hxn : (n : ℝ) - 1 < x) :
    0 < rieszConst n x := by
  rw [rieszConst_ofReal, zero_lt_real]
  have h2 := Real.Gamma_pos_of_pos (show 0 < (x - n + 1) / 2 by linarith)
  positivity

/-- For real `α` with `α ≥ 0` and `α ≥ n - 1` the Riesz constant is nonnegative. -/
theorem rieszConst_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hxn : (n : ℝ) - 1 ≤ x) :
    0 ≤ rieszConst n x := by
  rw [rieszConst_ofReal, zero_le_real]
  have h2 := Real.Gamma_nonneg_of_nonneg (show 0 ≤ (x - n + 1) / 2 by linarith)
  positivity

/-- The Riesz constant along `α + 2ℕ`:
`C(α + 2k, n) = 2^{1-α} π^{(1-n)/2} 4⁻ᵏ / (Γ(α/2 + k) Γ((α - n + 1)/2 + k))`. -/
theorem rieszConst_add_two_mul (n : ℕ) (α : ℂ) (k : ℕ) :
    rieszConst n (α + 2 * k) = (2 : ℂ) ^ (1 - α) * (Real.pi : ℂ) ^ ((1 - n : ℂ) / 2) *
      (1 / 4) ^ k * (Gamma (α / 2 + k))⁻¹ * (Gamma ((α - n + 1) / 2 + k))⁻¹ := by
  have h2 : (2 : ℂ) ^ (1 - (α + 2 * k)) = 2 ^ (1 - α) * (1 / 4) ^ k := by
    rw [show 1 - (α + 2 * k) = 1 - α - (2 * k : ℕ) by push_cast; ring, cpow_sub _ _ two_ne_zero,
      cpow_natCast, pow_mul, one_div_pow, div_eq_mul_one_div]
    norm_num
  rw [rieszConst_def, h2, show (α + 2 * k) / 2 = α / 2 + k by ring,
    show (α + 2 * k - n + 1) / 2 = (α - n + 1) / 2 + k by ring]
  ring

/-- **Superexponential decay of the Riesz constant** along `α + 2ℕ`: `∑ₖ cᵏ ‖C(α + 2k, n)‖`
converges for every `c`, since `C(β, n) = β (β - n + 1) C(β + 2, n)`. -/
theorem summable_pow_mul_norm_rieszConst_add_two_mul (n : ℕ) (α : ℂ) (c : ℝ) :
    Summable fun k : ℕ ↦ c ^ k * ‖rieszConst n (α + 2 * k)‖ := by
  have h := (summable_norm_regularizedHGFun (a := {1}) (b := (α / 2) ::ₘ {(α - n + 1) / 2})
    (by simp) ((c : ℂ) / 4)).mul_left ‖(2 : ℂ) ^ (1 - α) * (Real.pi : ℂ) ^ ((1 - n : ℂ) / 2)‖
  refine .of_norm (h.congr fun k ↦ ?_)
  rw [regularizedHGFunCoeff_one_pair, rieszConst_add_two_mul]
  simp only [norm_mul, norm_div, norm_inv, norm_pow, norm_norm, norm_real, norm_one, div_pow,
    one_pow]
  ring

/-! ### The Riesz function -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- On the interior `{‖x‖ < t}` of the future cone, `γ(t, x) = t² - ‖x‖²` is positive. -/
theorem sq_sub_sq_norm_pos {p : ℝ × E} (hp : ‖p.2‖ < p.1) : 0 < p.1 ^ 2 - ‖p.2‖ ^ 2 := by
  have : ‖p.2‖ ^ 2 < p.1 ^ 2 := by gcongr
  linarith

/-- The (future) *Riesz function* on Minkowski space `ℝ × E`, `n = dim E`:
`R(α)(t, x) = C(α, n) (t² - ‖x‖²)^{(α-n-1)/2}` on the interior `{‖x‖ < t}` of the future cone,
and `0` elsewhere. For `Re α > n - 1` it is locally integrable
(`TauCeti.Minkowski.locallyIntegrable_rieszFunction`), and it is the Riesz distribution `R_+(α)`
only in that range. -/
def rieszFunction (α : ℂ) (p : ℝ × E) : ℂ :=
  if ‖p.2‖ < p.1 then
    rieszConst (finrank ℝ E) α * ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ ((α - finrank ℝ E - 1) / 2)
  else 0

/-- The defining formula of the Riesz function: `R(α)(t, x) = C(α, n) γ^{(α-n-1)/2}` if
`‖x‖ < t`, and `0` otherwise. -/
theorem rieszFunction_def (α : ℂ) (p : ℝ × E) :
    rieszFunction α p = if ‖p.2‖ < p.1 then
      rieszConst (finrank ℝ E) α * ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ ((α - finrank ℝ E - 1) / 2)
    else 0 :=
  (rfl)

/-- The Riesz function as the indicator of the interior `{‖x‖ < t}` of the future cone, applied
to `C(α, n) γ^{(α-n-1)/2}`. -/
theorem rieszFunction_eq_indicator (α : ℂ) :
    rieszFunction (E := E) α = {p : ℝ × E | ‖p.2‖ < p.1}.indicator fun p ↦
      rieszConst (finrank ℝ E) α *
        ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ ((α - finrank ℝ E - 1) / 2) := by
  funext p
  simp only [rieszFunction_def, indicator_apply, mem_ofPred_eq]

/-- On the interior `{‖x‖ < t}` of the future cone, `R(α)(t, x) = C(α, n) γ^{(α-n-1)/2}`. -/
@[simp]
theorem rieszFunction_of_norm_lt {α : ℂ} {p : ℝ × E} (hp : ‖p.2‖ < p.1) :
    rieszFunction α p = rieszConst (finrank ℝ E) α *
      ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ ((α - finrank ℝ E - 1) / 2) :=
  ite_eq_left hp

/-- Off the interior of the future cone, `R(α)(t, x) = 0`. -/
@[simp]
theorem rieszFunction_of_le {α : ℂ} {p : ℝ × E} (hp : p.1 ≤ ‖p.2‖) : rieszFunction α p = 0 :=
  ite_eq_right hp.not_gt

/-- The Riesz function is supported in the interior `{‖x‖ < t}` of the future cone. -/
theorem support_rieszFunction_subset (α : ℂ) :
    Function.support (rieszFunction (E := E) α) ⊆ {p | ‖p.2‖ < p.1} := fun _ hp ↦
  not_le.mp fun h ↦ hp (rieszFunction_of_le h)

/-- The recursion `γ R(α) = α (α - n + 1) R(α + 2)` of the Riesz functions, `γ(t, x) = t² - ‖x‖²`,
pointwise and for every `α ∈ ℂ`. -/
theorem mul_rieszFunction (α : ℂ) (p : ℝ × E) :
    ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) * rieszFunction α p =
      α * (α - finrank ℝ E + 1) * rieszFunction (α + 2) p := by
  rcases lt_or_ge ‖p.2‖ p.1 with hp | hp
  · have hγ : ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sq_sub_sq_norm_pos hp).ne'
    rw [rieszFunction_of_norm_lt hp, rieszFunction_of_norm_lt hp,
      rieszConst_eq_mul_rieszConst_add_two _ α,
      show (α + 2 - finrank ℝ E - 1) / 2 = (α - finrank ℝ E - 1) / 2 + 1 by ring,
      cpow_add _ _ hγ, cpow_one]
    ring
  · simp [rieszFunction_of_le hp]

/-- For real `α ≥ max 0 (n - 1)` the Riesz function is nonnegative. -/
theorem rieszFunction_nonneg {x : ℝ} (hx : 0 ≤ x) (hxn : (finrank ℝ E : ℝ) - 1 ≤ x)
    (p : ℝ × E) : 0 ≤ rieszFunction (x : ℂ) p := by
  rcases lt_or_ge ‖p.2‖ p.1 with hp | hp
  · have hγ := (sq_sub_sq_norm_pos hp).le
    rw [rieszFunction_of_norm_lt hp, show ((x : ℂ) - finrank ℝ E - 1) / 2 =
      ((x - finrank ℝ E - 1) / 2 : ℝ) by push_cast; ring, ← ofReal_cpow hγ]
    exact mul_nonneg (rieszConst_nonneg hx hxn) (zero_le_real.mpr (Real.rpow_nonneg hγ _))
  · simp [rieszFunction_of_le hp]

/-- **Lorentz invariance of the Riesz functions**: `R(α)` is invariant under every isometry of
the Minkowski form that preserves the time orientation, `R(α)(g p) = R(α)(p)`. -/
theorem rieszFunction_map_of_mem_orthochronousSubgroup {g : (minkowskiForm E).isometryGroup}
    (hg : g ∈ (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E))) (α : ℂ) (p : ℝ × E) :
    rieszFunction α ((g : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) p) = rieszFunction α p := by
  simp only [rieszFunction_def, norm_snd_lt_fst_map_iff_of_mem_orthochronousSubgroup hg,
    sq_sub_sq_norm_map_of_mem_isometryGroup]

/-- **Homogeneity of the Riesz function**: `R(α)(c p) = c^{α - n - 1} R(α)(p)` for `c > 0`. -/
theorem rieszFunction_smul {c : ℝ} (hc : 0 < c) (α : ℂ) (p : ℝ × E) :
    rieszFunction α (c • p) = (c : ℂ) ^ (α - finrank ℝ E - 1) * rieszFunction α p := by
  have hlt : ‖(c • p).2‖ < (c • p).1 ↔ ‖p.2‖ < p.1 := by
    simp [norm_smul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]
  by_cases hp : ‖p.2‖ < p.1
  · rw [rieszFunction_of_norm_lt (hlt.2 hp), rieszFunction_of_norm_lt hp]
    have hγ : (c • p).1 ^ 2 - ‖(c • p).2‖ ^ 2 = c ^ 2 * (p.1 ^ 2 - ‖p.2‖ ^ 2) := by
      simp [norm_smul, abs_of_pos hc]
      ring
    have hc2 : ((c ^ 2 : ℝ) : ℂ) ^ ((α - finrank ℝ E - 1) / 2) =
        (c : ℂ) ^ (α - finrank ℝ E - 1) := by
      rw [← Real.rpow_two, ← cpow_mul_ofReal_nonneg hc.le]
      congr 1
      push_cast
      ring
    rw [hγ, ofReal_mul, ofReal_mul_cpow (by positivity), hc2]
    ring
  · rw [rieszFunction_of_le (not_lt.1 (mt hlt.1 hp)), rieszFunction_of_le (not_lt.1 hp), mul_zero]

/-- The norm of the Riesz function on the cone: `‖R(α)(t, x)‖ = ‖C(α, n)‖ γ^{(Re α - n - 1)/2}`. -/
theorem norm_rieszFunction_of_norm_lt {α : ℂ} {p : ℝ × E} (hp : ‖p.2‖ < p.1) :
    ‖rieszFunction α p‖ = ‖rieszConst (finrank ℝ E) α‖ *
      (p.1 ^ 2 - ‖p.2‖ ^ 2) ^ ((α.re - finrank ℝ E - 1) / 2) := by
  rw [rieszFunction_of_norm_lt hp, norm_mul, norm_cpow_eq_rpow_re_of_pos (sq_sub_sq_norm_pos hp)]
  congr 2
  simp

/-- For `Re α ≥ n + 1` the Riesz function is bounded on every half-space `{t ≤ T}` of Minkowski
space: `‖R(α)(t, x)‖ ≤ ‖C(α, n)‖ T^{Re α - n - 1}` for `t ≤ T`, when `T ≥ 0`. -/
theorem norm_rieszFunction_le_of_fst_le {α : ℂ} (hα : (finrank ℝ E : ℝ) + 1 ≤ α.re) {T : ℝ}
    (hT : 0 ≤ T) {p : ℝ × E} (hp : p.1 ≤ T) :
    ‖rieszFunction α p‖ ≤ ‖rieszConst (finrank ℝ E) α‖ * T ^ (α.re - finrank ℝ E - 1) := by
  rcases lt_or_ge ‖p.2‖ p.1 with h | h
  · have h0 : 0 < p.1 := (norm_nonneg _).trans_lt h
    have hsq : p.1 ^ 2 - ‖p.2‖ ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
    have hpow : T ^ (α.re - finrank ℝ E - 1) = (T ^ 2) ^ ((α.re - finrank ℝ E - 1) / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hT, mul_div_cancel₀ _ two_ne_zero]
    rw [norm_rieszFunction_of_norm_lt h, hpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_sub_sq_norm_pos h).le hsq (by linarith)) (norm_nonneg _)
  · rw [rieszFunction_of_le h, norm_zero]
    positivity

/-- For `Re α > n + 1` the Riesz function is continuous on all of Minkowski space: the exponent
`(α - n - 1)/2` has positive real part, so `R(α)` vanishes on the light cone. -/
theorem continuous_rieszFunction {α : ℂ} (hα : (finrank ℝ E : ℝ) + 1 < α.re) :
    Continuous (rieszFunction (E := E) α) := by
  set w : ℂ := (α - finrank ℝ E - 1) / 2 with hwdef
  have hwre : w.re = (α.re - finrank ℝ E - 1) / 2 := by simp [hwdef]
  have hw : 0 < w.re := by rw [hwre]; linarith
  -- Off the past half-space `{t ≤ 0}`, `R(α)` is `f = C(α, n) (max γ 0)^w`, which is continuous.
  set f : ℝ × E → ℂ := fun p ↦
    rieszConst (finrank ℝ E) α * ((max (p.1 ^ 2 - ‖p.2‖ ^ 2) 0 : ℝ) : ℂ) ^ w
  have hf : Continuous f := continuous_const.mul <| continuous_iff_continuousAt.mpr fun p ↦
    (continuousAt_ofReal_cpow_const _ w (Or.inl hw)).comp
      (by fun_prop : Continuous fun p : ℝ × E ↦ max (p.1 ^ 2 - ‖p.2‖ ^ 2) 0).continuousAt
  have hf0 : ∀ p : ℝ × E, p.1 ^ 2 - ‖p.2‖ ^ 2 ≤ 0 → f p = 0 := fun p hp ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    simp [f, max_eq_right hp, zero_cpow hw0]
  have heq : rieszFunction (E := E) α = fun p ↦ if p.1 ≤ 0 then 0 else f p := by
    funext p
    split_ifs with ht
    · exact rieszFunction_of_le (ht.trans (norm_nonneg _))
    · rcases lt_or_ge ‖p.2‖ p.1 with hp | hp
      · rw [rieszFunction_of_norm_lt hp]
        simp [f, max_eq_left (sq_sub_sq_norm_pos hp).le, hwdef]
      · rw [rieszFunction_of_le hp, hf0 p (by nlinarith [norm_nonneg p.2])]
  rw [heq]
  exact Continuous.if_le continuous_const hf continuous_fst continuous_const fun p hp ↦
    (hf0 p (by rw [hp]; nlinarith [norm_nonneg p.2])).symm

/-- The Riesz function is measurable for every `α`. -/
theorem measurable_rieszFunction [MeasurableSpace E] [OpensMeasurableSpace E] (α : ℂ) :
    Measurable (rieszFunction (E := E) α) := by
  rw [rieszFunction_eq_indicator]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))

/-! ### Local integrability -/

omit [InnerProductSpace ℝ E] in
/-- The slab `{‖x‖ < t < T}` of the future cone below the time `T`. -/
private def slab (T : ℝ) : Set (ℝ × E) := {p | ‖p.2‖ < p.1 ∧ p.1 < T}

omit [InnerProductSpace ℝ E] in
/-- Membership in the slab `{‖x‖ < t < T}`. -/
private theorem mem_slab {T : ℝ} {p : ℝ × E} : p ∈ slab T ↔ ‖p.2‖ < p.1 ∧ p.1 < T :=
  Iff.rfl

omit [InnerProductSpace ℝ E] in
/-- The slab `{‖x‖ < t < T}` is measurable. -/
private theorem measurableSet_slab [MeasurableSpace E] [OpensMeasurableSpace E] (T : ℝ) :
    MeasurableSet (slab (E := E) T) :=
  (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × E ↦ ‖p.2‖) measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)

/-- The bound `(t² - r²)^β ≤ (t - r)^β ((2r)^β + (2T)^β)` for `0 < r < t < T`, valid for every
real `β`: the second factor dominates `(t + r)^β` whatever the sign of `β`. -/
private theorem rpow_sq_sub_sq_le {β r t T : ℝ} (hr : 0 < r) (hrt : r < t) (htT : t < T) :
    (t ^ 2 - r ^ 2) ^ β ≤ (t - r) ^ β * ((2 * r) ^ β + (2 * T) ^ β) := by
  rw [show t ^ 2 - r ^ 2 = (t - r) * (t + r) by ring, Real.mul_rpow (by linarith) (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
  rcases le_total β 0 with hβ | hβ
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hβ)
      (Real.rpow_nonneg (by linarith) _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith) hβ)

omit [InnerProductSpace ℝ E] in
/-- The integral in `t` of the weight `(t - ‖x‖)^β` over the slab `{‖x‖ < t < T}` of the future
cone is at most `∫_0^T s^β ds`, and vanishes unless `‖x‖ < T`. -/
private theorem lintegral_indicator_slab_le (β T : ℝ) (x : E) :
    ∫⁻ t, (slab T).indicator (fun p ↦ ENNReal.ofReal ((p.1 - ‖p.2‖) ^ β)) (t, x) ≤
      (Metric.ball (0 : E) T).indicator (fun _ ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (s ^ β)) x := by
  by_cases hx : ‖x‖ < T
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    calc ∫⁻ t, (slab T).indicator (fun p ↦ ENNReal.ofReal ((p.1 - ‖p.2‖) ^ β)) (t, x)
        ≤ ∫⁻ t, (Ioo 0 T).indicator (fun s ↦ ENNReal.ofReal (s ^ β)) (t - ‖x‖) := by
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : ‖x‖ < t ∧ t < T
          · rw [indicator_of_mem (mem_slab.mpr ht),
              indicator_of_mem (show t - ‖x‖ ∈ Ioo 0 T from
                ⟨sub_pos.mpr ht.1, by linarith [ht.2, norm_nonneg x]⟩)]
          · rw [indicator_of_notMem (mt mem_slab.mp ht)]
            exact zero_le
      _ = ∫⁻ s in Ioo 0 T, ENNReal.ofReal (s ^ β) := by
          rw [lintegral_sub_right_eq_self
            (fun t ↦ (Ioo 0 T).indicator (fun s ↦ ENNReal.ofReal (s ^ β)) t) ‖x‖,
            lintegral_indicator measurableSet_Ioo]
  · rw [indicator_of_notMem (by simpa using hx)]
    refine le_of_eq ?_
    rw [lintegral_congr fun t ↦
      indicator_of_notMem (fun h ↦ hx ((mem_slab.mp h).1.trans (mem_slab.mp h).2)) _,
      lintegral_zero]

omit [InnerProductSpace ℝ E] in
/-- On the slab `{‖x‖ < t < T}` of the future cone, off `{x = 0}`, `γ^β` is dominated by
`((2‖x‖)^β + (2T)^β) (t - ‖x‖)^β`. -/
private theorem indicator_slab_enorm_rpow_le {β T : ℝ} (hT : 0 < T) {p : ℝ × E} (hp0 : p.2 ≠ 0) :
    (slab T).indicator (fun p ↦ ‖(p.1 ^ 2 - ‖p.2‖ ^ 2) ^ β‖ₑ) p ≤
      ENNReal.ofReal ((2 * ‖p.2‖) ^ β + (2 * T) ^ β) *
        (slab T).indicator (fun p ↦ ENNReal.ofReal ((p.1 - ‖p.2‖) ^ β)) p := by
  by_cases hS : ‖p.2‖ < p.1 ∧ p.1 < T
  · have hγ := (sq_sub_sq_norm_pos hS.1).le
    rw [indicator_of_mem (mem_slab.mpr hS), indicator_of_mem (mem_slab.mpr hS),
      Real.eNorm_of_nonneg (Real.rpow_nonneg hγ _), ← ENNReal.ofReal_mul (add_nonneg
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))]
    exact ENNReal.ofReal_le_ofReal
      ((rpow_sq_sub_sq_le (norm_pos_iff.mpr hp0) hS.1 hS.2).trans_eq (mul_comm _ _))
  · rw [indicator_of_notMem (mt mem_slab.mp hS)]
    exact zero_le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `β > -1` and `n ≥ 1`, `γ^β = (t² - ‖x‖²)^β` is integrable on the slab `{‖x‖ < t < T}` of
the future cone. -/
private theorem integrableOn_slab_rpow [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {β : ℝ} (hβ : -1 < β) (T : ℝ) :
    IntegrableOn (fun p : ℝ × E ↦ (p.1 ^ 2 - ‖p.2‖ ^ 2) ^ β) (slab T) (volume.prod μ) := by
  -- For `T ≤ 0` the slab is empty.
  rcases le_or_gt T 0 with hT | hT
  · have : slab (E := E) T = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      linarith [norm_nonneg p.2, (mem_slab.mp hp).1, (mem_slab.mp hp).2]
    rw [this]
    exact integrableOn_empty
  set S : Set (ℝ × E) := slab T
  have hSm : MeasurableSet S := measurableSet_slab T
  set a : E → ℝ := fun x ↦ (2 * ‖x‖) ^ β + (2 * T) ^ β
  set w : ℝ × E → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal ((p.1 - ‖p.2‖) ^ β)
  have hwm : Measurable w := Measurable.indicator (by fun_prop) hSm
  -- On `S`, off the null set `{x = 0}`, `γ^β` is dominated by `a(x) (t - ‖x‖)^β`.
  have h0 : ∀ᵐ p ∂((volume : Measure ℝ).prod μ), p.2 ≠ 0 := by
    have : {p : ℝ × E | ¬p.2 ≠ 0} = univ ×ˢ {0} := by ext; simp
    rw [ae_iff, this, Measure.prod_prod, measure_singleton, mul_zero]
  have hbound : ∀ᵐ p ∂((volume : Measure ℝ).prod μ),
      S.indicator (fun p ↦ ‖(p.1 ^ 2 - ‖p.2‖ ^ 2) ^ β‖ₑ) p ≤ ENNReal.ofReal (a p.2) * w p := by
    filter_upwards [h0] with p hp0
    exact indicator_slab_enorm_rpow_le hT hp0
  -- `a` is integrable on the ball `‖x‖ < T`, since `β > -1 ≥ -n`.
  have ha : IntegrableOn a (Metric.ball 0 T) μ := by
    have h1 : IntegrableOn (fun x : E ↦ (2 * ‖x‖) ^ β) (Metric.ball 0 T) μ := by
      simp_rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
      exact (integrableOn_norm_rpow_ball (mu := μ)
        (by linarith [show (1 : ℝ) ≤ finrank ℝ E from Nat.one_le_cast.mpr finrank_pos])).const_mul
        (2 ^ β)
    exact h1.add (integrableOn_const (measure_ball_lt_top (μ := μ)).ne)
  set K := ∫⁻ s in Ioo 0 T, ENNReal.ofReal (s ^ β)
  have hK : K < ∞ := ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr hβ).setLIntegral_lt_top
  refine ⟨(by fun_prop : Measurable fun p : ℝ × E ↦ (p.1 ^ 2 - ‖p.2‖ ^ 2) ^ β).aestronglyMeasurable,
    ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator hSm]
  calc ∫⁻ p, S.indicator (fun p ↦ ‖(p.1 ^ 2 - ‖p.2‖ ^ 2) ^ β‖ₑ) p ∂(volume.prod μ)
      ≤ ∫⁻ p, ENNReal.ofReal (a p.2) * w p ∂(volume.prod μ) := lintegral_mono_ae hbound
    _ = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (a x) * w (t, x) ∂volume ∂μ :=
        lintegral_prod_symm' _ ((by fun_prop : Measurable fun p : ℝ × E ↦
          ENNReal.ofReal (a p.2)).mul hwm)
    _ ≤ ∫⁻ x, (Metric.ball (0 : E) T).indicator (fun x ↦ ENNReal.ofReal (a x) * K) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, indicator_mul_right]
        gcongr
        exact lintegral_indicator_slab_le β T x
    _ = (∫⁻ x in Metric.ball 0 T, ENNReal.ofReal (a x) ∂μ) * K := by
        rw [lintegral_indicator measurableSet_ball, lintegral_mul_const' _ _ hK.ne]
    _ < ∞ := ENNReal.mul_lt_top ha.setLIntegral_lt_top hK

/-- For `Re α > n - 1` and `n ≥ 1`, the Riesz function is integrable on every half-space
`{t < T}` of Minkowski space, for Lebesgue measure in `t` and any Haar measure `μ` in `x`. The
support of `R(α)` meets such a half-space in a bounded set, so this is local integrability together
with integrability towards the past. -/
theorem integrableOn_rieszFunction [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) (T : ℝ) :
    IntegrableOn (rieszFunction α) {p : ℝ × E | p.1 < T} (volume.prod μ) := by
  -- On the slab `{‖x‖ < t < T}`, `‖R(α)‖ = ‖C(α, n)‖ γ^β` with `β = (Re α - n - 1)/2 > -1`.
  have hslab : IntegrableOn (rieszFunction α) (slab T) (volume.prod μ) :=
    ((integrableOn_slab_rpow (μ := μ) (β := (α.re - finrank ℝ E - 1) / 2) (by linarith) T).const_mul
      ‖rieszConst (finrank ℝ E) α‖).mono' (measurable_rieszFunction α).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_slab T)).mpr (Filter.Eventually.of_forall fun p hp ↦
        (norm_rieszFunction_of_norm_lt (mem_slab.mp hp).1).le))
  -- Off the cone `R(α)` vanishes, so integrability on the slab gives it on `{t < T}`.
  exact hslab.of_forall_sdiff_eq_zero (measurableSet_lt measurable_fst measurable_const)
    fun p ⟨hpT, hp⟩ ↦ rieszFunction_of_le (not_lt.mp fun h ↦ hp (mem_slab.mpr ⟨h, hpT⟩))

/-- **Local integrability of the Riesz function.** For `Re α > n - 1` and `n ≥ 1`, `R(α)` is locally
integrable on Minkowski space `ℝ × E`, for Lebesgue measure in `t` and any Haar measure `μ` in
`x`; with `μ = volume` this is local integrability for the volume of `ℝ × E`. -/
theorem locallyIntegrable_rieszFunction [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) :
    LocallyIntegrable (rieszFunction α) (volume.prod μ) := fun p ↦
  ⟨{q | q.1 < p.1 + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds (lt_add_one p.1),
    integrableOn_rieszFunction hα _⟩

end TauCeti.Minkowski
