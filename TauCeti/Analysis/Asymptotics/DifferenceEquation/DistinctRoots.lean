/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.DifferenceEquation.FormalSolution
import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Comparison
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Recessive
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Second-order linear difference equations with distinct characteristic roots

Consider the difference equation

  `w (n + 2) + f n * w (n + 1) + g n * w n = 0`

whose coefficients have Poincaré expansions `f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ` as `n → ∞`, and
let the characteristic equation `ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5) have distinct roots. This file
proves that for each root `ρ` there is a solution with the expansion `w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ` of
DLMF 2.9.8, where `α` and the `aₛ` are given by DLMF 2.9.6 and 2.9.7. The moduli of the two roots
may be equal. The two solutions are linearly independent and span all solutions, and the one of
smaller size, if there is one, is recessive.

## Main results

* `TauCeti.exists_difference_solution_hasAsymptoticExpansion`: if `g` vanishes nowhere, a solution
  for all `n` with the expansion `ρⁿ n^α ∑ aₛ n⁻ˢ`.
* `TauCeti.exists_difference_solution`: the same, with coefficients given by the recursion DLMF
  2.9.7 and the expansion written as a bound of each remainder.
* `TauCeti.tendsto_casoratian_div_mul`, `TauCeti.eventually_casoratian_ne_zero`: the Casoratian of
  `w₁ n ∼ ρ₁ⁿ n^α₁` and `w₂ n ∼ ρ₂ⁿ n^α₂`, divided by `w₁ n * w₂ n`, tends to `ρ₂ - ρ₁`; so it does
  not vanish for large `n`.
* `TauCeti.eq_zero_of_mul_add_mul_eventuallyEq_zero`,
  `TauCeti.exists_eventuallyEq_mul_add_mul_of_isEquivalent`: two such sequences are linearly
  independent, and if they are solutions they span all solutions, for large `n`.
* `TauCeti.isLittleO_of_isEquivalent_of_not_eventuallyEq_const_mul`: the solution for `ρ₁` is
  recessive if `|ρ₁| < |ρ₂|`, or `|ρ₁| = |ρ₂|` and `Re α₁ < Re α₂`.
* `TauCeti.difference_solution_unique`: the solution for `ρ₁` is unique for large `n` if
  `|ρ₁| < |ρ₂|`, or `|ρ₁| = |ρ₂|` and `Re α₁ ≤ Re α₂`.

## Implementation notes

The existence theorems extend the solution for large `n` of
`TauCeti.exists_eventually_difference_solution` to all `n`. The other results use only the leading
terms: `w (n + 1) / w n → ρ` for `w n ∼ ρⁿ n^α`, which gives the limit of the Casoratian.

## References

* NIST Digital Library of Mathematical Functions, §2.9(i), equations (2.9.1)–(2.9.8),
  <https://dlmf.nist.gov/2.9.i>.
* R. Wong and H. Li, Asymptotic expansions for second-order linear difference equations,
  *J. Comput. Appl. Math.* 41 (1992), 65–94.
* The statements on independence and recessive solutions are adapted from
  `DLMF/AsymptoticApproximations/ODE/Difference.lean` in B. Braams' `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter Finset Asymptotics Complex
open scoped Topology

namespace TauCeti

/-! ### Growth of `ρⁿ n^α` -/

/-- `ρ₁ⁿ n^α₁ = o(ρ₂ⁿ n^α₂)` if `|ρ₁| < |ρ₂|`, or `|ρ₁| = |ρ₂|` and `Re α₁ < Re α₂`. -/
private theorem isLittleO_pow_mul_cpow {ρ₁ ρ₂ α₁ α₂ : ℂ}
    (h : ‖ρ₁‖ < ‖ρ₂‖ ∨ ‖ρ₁‖ = ‖ρ₂‖ ∧ α₁.re < α₂.re) :
    (fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) =o[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂ := by
  rcases h with h | ⟨h, hα⟩
  · obtain ⟨r, h₁, h₂⟩ := exists_between h
    exact (isLittleO_pow_mul_cpow_pow_of_norm_lt α₁ h₁).trans (isLittleO_pow_pow_mul_cpow_of_norm_lt
      α₂ (by rwa [Real.norm_of_nonneg ((norm_nonneg _).trans h₁.le)]))
  · refine (IsBigO.of_bound 1 ?_).trans_isLittleO (isLittleO_norm_pow_mul_rpow_pow_mul_cpow ρ₂ hα)
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [norm_pow_mul_cpow _ _ hn, h, one_mul]
    exact Real.le_norm_self _

/-- `ρ₁ⁿ n^α₁ = O(ρ₂ⁿ n^α₂)` if `|ρ₁| < |ρ₂|`, or `|ρ₁| = |ρ₂|` and `Re α₁ ≤ Re α₂`. -/
private theorem isBigO_pow_mul_cpow {ρ₁ ρ₂ α₁ α₂ : ℂ}
    (h : ‖ρ₁‖ < ‖ρ₂‖ ∨ ‖ρ₁‖ = ‖ρ₂‖ ∧ α₁.re ≤ α₂.re) :
    (fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) =O[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂ := by
  rcases h with h | ⟨h, hα⟩
  · exact (isLittleO_pow_mul_cpow (.inl h)).isBigO
  rcases hα.lt_or_eq with hα | hα
  · exact (isLittleO_pow_mul_cpow (.inr ⟨h, hα⟩)).isBigO
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [norm_pow_mul_cpow _ _ hn, norm_pow_mul_cpow _ _ hn, h, hα, one_mul]

/-- `0ⁿ n^α` vanishes for `n ≠ 0`. -/
private theorem zero_pow_mul_cpow_eventuallyEq (α : ℂ) :
    (fun n : ℕ ↦ (0 : ℂ) ^ n * (n : ℂ) ^ α) =ᶠ[atTop] 0 := by
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [hn]

/-- If `w n ∼ 0ⁿ n^α`, then `w` vanishes for large `n`. -/
private theorem eventuallyEq_zero_of_isEquivalent {w : ℕ → ℂ} {α : ℂ}
    (hw : w ~[atTop] fun n : ℕ ↦ (0 : ℂ) ^ n * (n : ℂ) ^ α) : w =ᶠ[atTop] 0 :=
  isEquivalent_zero_iff_eventually_zero.1 (hw.congr_right (zero_pow_mul_cpow_eventuallyEq α))

/-- If `w n ∼ ρⁿ n^α`, then `w (n + 1) / w n → ρ`. -/
private theorem tendsto_add_one_div {w : ℕ → ℂ} {ρ α : ℂ}
    (hw : w ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) :
    Tendsto (fun n ↦ w (n + 1) / w n) atTop (𝓝 ρ) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventuallyEq_zero_of_isEquivalent hw] with n hn
    simp [hn]
  refine ((hw.comp_tendsto (tendsto_add_atTop_nat 1)).div hw).symm.tendsto_nhds ?_
  have hlim : Tendsto (fun n : ℕ ↦ ρ * (1 + (n : ℂ)⁻¹) ^ α) atTop (𝓝 (ρ * (1 + 0) ^ α)) := by
    refine tendsto_const_nhds.mul (Tendsto.cpow (tendsto_const_nhds.add
      tendsto_inv_atTop_nhds_zero_nat) tendsto_const_nhds (by simp))
  rw [add_zero, one_cpow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hc : (n : ℂ) ^ α ≠ 0 := by simp [cpow_eq_zero_iff, hn0]
  have h1 : ((n + 1 : ℕ) : ℂ) ^ α = (n : ℂ) ^ α * (1 + (n : ℂ)⁻¹) ^ α := by
    rw [← natCast_mul_cpow, mul_add, mul_inv_cancel₀ hn0, mul_one, Nat.cast_add_one]
  rw [Pi.div_apply, Function.comp_apply, h1, pow_succ]
  field_simp

/-! ### Existence -/

/-- **Solutions of a difference equation, for distinct characteristic roots** (DLMF 2.9.8). Under
the hypotheses of `TauCeti.exists_eventually_difference_solution`, if moreover `g` vanishes nowhere,
there is a solution of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for all `n` with the expansion
`w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`. -/
theorem exists_difference_solution_hasAsymptoticExpansion {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hgne : ∀ n, g n ≠ 0) (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0)
    (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1) (hρ₀ : fs 0 + 2 * ρ ≠ 0) :
    ∃ w : ℕ → ℂ, (∀ n, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ρ ^ n * (n : ℂ) ^ α * (n : ℂ)⁻¹ ^ s)
        (differenceCoeff fs gs ρ α) w := by
  obtain ⟨w, hw, hexp⟩ := exists_eventually_difference_solution hf hg hρ hα hρ₀
  obtain ⟨w', hw', hw'w⟩ := exists_difference_solution_eventuallyEq hgne hw
  exact ⟨w', hw', hexp.congr' hw'w.symm⟩

/-- The recursion DLMF 2.9.7 determines the coefficients up to the factor `a₀`. -/
private theorem eq_mul_differenceCoeff {fs gs a : ℕ → ℂ} {ρ α : ℂ} (hρ₀ : ρ * (fs 0 + 2 * ρ) ≠ 0)
    (ha : ∀ s : ℕ, 1 ≤ s → ρ * (fs 0 + 2 * ρ) * s * a s =
      ∑ r ∈ Icc 1 s, differenceKernel fs gs ρ (α + r - s) (r + 1) * a (s - r)) (s : ℕ) :
    a s = a 0 * differenceCoeff fs gs ρ α s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [differenceCoeff_zero, mul_one]
    refine mul_left_cancel₀ (mul_ne_zero hρ₀ (Nat.cast_ne_zero.2 hs.ne')) ?_
    rw [ha s hs, mul_left_comm, mul_differenceCoeff hρ₀, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [ih (s - r) (by have := mem_Icc.1 hr; omega), mul_left_comm]

/-- **Solutions of a difference equation, for distinct characteristic roots** (DLMF 2.9.4–2.9.8).
Let `f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ` with `f₀² ≠ 4 g₀`, and `g n ≠ 0` for every `n`. Let `ρ` be
a root of `ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5), let `α` be the exponent of DLMF 2.9.6, and let `a`
satisfy the recursion DLMF 2.9.7. Then `w (n + 2) + f n * w (n + 1) + g n * w n = 0` has a solution
with `w n - ρⁿ n^α ∑_{s < N} aₛ n⁻ˢ = O(|ρ|ⁿ n^{Re α - N})` for every `N`. The moduli of the two
roots may be equal. -/
theorem exists_difference_solution {f g fs gs a : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ((n : ℂ) ^ s)⁻¹) fs f)
    (hg : HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ((n : ℂ) ^ s)⁻¹) gs g)
    (hgne : ∀ n, g n ≠ 0) (hdisc : fs 0 ^ 2 ≠ 4 * gs 0)
    (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0) (hα : α = (fs 1 * ρ + gs 1) / (fs 0 * ρ + 2 * gs 0))
    (ha : ∀ s : ℕ, 1 ≤ s → ρ * (fs 0 + 2 * ρ) * s * a s =
      ∑ r ∈ Icc 1 s, (ρ ^ 2 * 2 ^ (r + 1) * Ring.choose (α + r - s) (r + 1) +
        ρ * ∑ q ∈ range (r + 2), Ring.choose (α + r - s) (r + 1 - q) * fs q + gs (r + 1)) *
          a (s - r)) :
    ∃ w : ℕ → ℂ, (∀ n, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      ∀ N : ℕ, (fun n : ℕ ↦ w n - ρ ^ n * (n : ℂ) ^ α * ∑ s ∈ range N, a s * ((n : ℂ) ^ s)⁻¹)
        =O[atTop] fun n : ℕ ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N) := by
  have hρ₀ : fs 0 + 2 * ρ ≠ 0 := fun h ↦
    hdisc (by linear_combination (fs 0 + 2 * ρ) * h - 4 * hρ)
  rcases eq_or_ne ρ 0 with rfl | hρ1
  · -- for `ρ = 0` the zero solution has the required size
    refine ⟨0, fun n ↦ by simp, fun N ↦ (isBigO_zero _ _).congr' ?_ .rfl⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  have hρ₀' := mul_ne_zero hρ1 hρ₀
  have hα' : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1 := by
    rw [hα, div_mul_cancel₀]
    exact fun h ↦ hρ₀' (by linear_combination 2 * hρ - h)
  have hac := eq_mul_differenceCoeff hρ₀' (a := a) fun s hs ↦ by
    simpa only [differenceKernel_def, mul_comm (Ring.choose _ _) (fs _)] using ha s hs
  obtain ⟨w, hw, hexp⟩ := exists_difference_solution_hasAsymptoticExpansion
    (by simpa only [inv_pow] using hf) (by simpa only [inv_pow] using hg) hgne hρ hα' hρ₀
  refine ⟨fun n ↦ a 0 * w n, fun n ↦ by linear_combination a 0 * hw n, fun N ↦ ?_⟩
  refine ((hexp.isBigO N).norm_right.const_mul_left (a 0)).congr' (.of_forall fun n ↦ ?_) ?_
  · simp only [smul_eq_mul, mul_sum, mul_sub, inv_pow]
    refine congrArg _ (sum_congr rfl fun s _ ↦ ?_)
    rw [hac s]
    ring
  · filter_upwards [eventually_ne_atTop 0] with n hn using norm_pow_mul_cpow_mul_inv_pow ρ α N hn

/-! ### Independence -/

section Casoratian

variable {f g w₁ w₂ w : ℕ → ℂ} {ρ₁ ρ₂ α₁ α₂ : ℂ}

/-- If `w₁ n ∼ ρ₁ⁿ n^α₁` and `w₂ n ∼ ρ₂ⁿ n^α₂`, then the Casoratian of `w₁` and `w₂`, divided by
`w₁ n * w₂ n`, tends to `ρ₂ - ρ₁`. -/
theorem tendsto_casoratian_div_mul (h₁ : ρ₁ ≠ 0) (h₂ : ρ₂ ≠ 0)
    (hw₁ : w₁ ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw₂ : w₂ ~[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂) :
    Tendsto (fun n ↦ (w₁ n * w₂ (n + 1) - w₁ (n + 1) * w₂ n) / (w₁ n * w₂ n)) atTop
      (𝓝 (ρ₂ - ρ₁)) := by
  refine ((tendsto_add_one_div hw₂).sub (tendsto_add_one_div hw₁)).congr' ?_
  filter_upwards [hw₁.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α₁ h₁),
    hw₂.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α₂ h₂)] with n hn₁ hn₂
  field_simp

/-- For `ρ₁ ≠ ρ₂`, both nonzero, the Casoratian of two sequences `w₁ n ∼ ρ₁ⁿ n^α₁` and
`w₂ n ∼ ρ₂ⁿ n^α₂` does not vanish for large `n`. -/
theorem eventually_casoratian_ne_zero (h₁ : ρ₁ ≠ 0) (h₂ : ρ₂ ≠ 0) (hne : ρ₁ ≠ ρ₂)
    (hw₁ : w₁ ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw₂ : w₂ ~[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂) :
    ∀ᶠ n in atTop, w₁ n * w₂ (n + 1) - w₁ (n + 1) * w₂ n ≠ 0 := by
  filter_upwards [(tendsto_casoratian_div_mul h₁ h₂ hw₁ hw₂).eventually_ne
    (sub_ne_zero.2 hne.symm)] with n hn h
  exact hn (by rw [h, zero_div])

/-- **The solutions for two distinct characteristic roots are linearly independent**, also as germs
at infinity: if `c₁ w₁ n + c₂ w₂ n = 0` for large `n`, where `w₁ n ∼ ρ₁ⁿ n^α₁` and `w₂ n ∼ ρ₂ⁿ n^α₂`
with `ρ₁ ≠ ρ₂` nonzero, then `c₁ = c₂ = 0`. -/
theorem eq_zero_of_mul_add_mul_eventuallyEq_zero (h₁ : ρ₁ ≠ 0) (h₂ : ρ₂ ≠ 0) (hne : ρ₁ ≠ ρ₂)
    (hw₁ : w₁ ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw₂ : w₂ ~[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂) {c₁ c₂ : ℂ}
    (h : ∀ᶠ n in atTop, c₁ * w₁ n + c₂ * w₂ n = 0) : c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨n, hC, h0, h1⟩ := ((eventually_casoratian_ne_zero h₁ h₂ hne hw₁ hw₂).and
    (h.and ((tendsto_add_atTop_nat 1).eventually h))).exists
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hC
    linear_combination w₂ (n + 1) * h0 - w₂ n * h1
  · refine (mul_eq_zero.1 ?_).resolve_right hC
    linear_combination w₁ n * h1 - w₁ (n + 1) * h0

/-- **Two solutions for distinct characteristic roots span all solutions.** Every solution for large
`n` is, for large `n`, a linear combination of solutions `w₁ n ∼ ρ₁ⁿ n^α₁` and `w₂ n ∼ ρ₂ⁿ n^α₂`
with `ρ₁ ≠ ρ₂` nonzero. -/
theorem exists_eventuallyEq_mul_add_mul_of_isEquivalent (h₁ : ρ₁ ≠ 0) (h₂ : ρ₂ ≠ 0)
    (hne : ρ₁ ≠ ρ₂) (hs₁ : ∀ᶠ n in atTop, w₁ (n + 2) + f n * w₁ (n + 1) + g n * w₁ n = 0)
    (hs₂ : ∀ᶠ n in atTop, w₂ (n + 2) + f n * w₂ (n + 1) + g n * w₂ n = 0)
    (hs : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw₁ : w₁ ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw₂ : w₂ ~[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂) :
    ∃ c₁ c₂ : ℂ, w =ᶠ[atTop] fun n ↦ c₁ * w₁ n + c₂ * w₂ n :=
  exists_eventuallyEq_mul_add_mul_of_casoratian_ne_zero hs₁ hs₂ hs
    (eventually_casoratian_ne_zero h₁ h₂ hne hw₁ hw₂).frequently

/-- **Uniqueness next to a solution that is not smaller.** Let `w₂ n ∼ ρ₂ⁿ n^α₂` be a solution for
large `n`, where `ρ₁ ≠ ρ₂` and `ρ₁ⁿ n^α₁ = O(ρ₂ⁿ n^α₂)`. Then two solutions for large `n` that are
both asymptotic to `ρ₁ⁿ n^α₁` agree for large `n`. -/
private theorem eventuallyEq_of_isEquivalent {w' : ℕ → ℂ} (hne : ρ₁ ≠ ρ₂)
    (hle : (fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) =O[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂)
    (hs₂ : ∀ᶠ n in atTop, w₂ (n + 2) + f n * w₂ (n + 1) + g n * w₂ n = 0)
    (hs : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hs' : ∀ᶠ n in atTop, w' (n + 2) + f n * w' (n + 1) + g n * w' n = 0)
    (hw₂ : w₂ ~[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂)
    (hw : w ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw' : w' ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) : w =ᶠ[atTop] w' := by
  rcases eq_or_ne ρ₁ 0 with rfl | h₁
  · exact (eventuallyEq_zero_of_isEquivalent hw).trans (eventuallyEq_zero_of_isEquivalent hw').symm
  have h₂ : ρ₂ ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn, hn'⟩ := ((eventually_pow_mul_cpow_ne_zero α₁ h₁).and
      (isBigO_zero_right_iff.1 (hle.congr' .rfl (zero_pow_mul_cpow_eventuallyEq α₂)))).exists
    exact hn hn'
  obtain ⟨c₁, c₂, hc⟩ :=
    exists_eventuallyEq_mul_add_mul_of_isEquivalent h₁ h₂ hne hs hs₂ hs' hw hw₂
  have hw0 := hw.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α₁ h₁)
  have hw₂0 := hw₂.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α₂ h₂)
  have hd : (fun n ↦ w' n - w n) =o[atTop] w :=
    ((hw'.isLittleO.sub hw.isLittleO).congr_left fun n ↦ by simp).trans_isBigO hw.symm.isBigO
  -- the quotients `(w' - w) / w₂` and `(w' - w) (n + 1) / w₂ n` tend to `0`
  have hO : w =O[atTop] w₂ := (hw.isBigO.trans hle).trans hw₂.symm.isBigO
  have hq := (hd.trans_isBigO hO).tendsto_div_nhds_zero
  have hq1 := (hq.comp (tendsto_add_atTop_nat 1)).mul (tendsto_add_one_div hw₂)
  have hlim := (hq1.sub ((tendsto_add_one_div hw).mul hq))
  rw [zero_mul, mul_zero, sub_zero] at hlim
  -- and `(w (w' - w) (n + 1) - w (n + 1) (w' - w)) / (w w₂)` tends to `c₂ (ρ₂ - ρ₁)`
  have hc₂ : c₂ = 0 := by
    refine (mul_eq_zero.1 (tendsto_nhds_unique
      ((tendsto_casoratian_div_mul h₁ h₂ hw hw₂).const_mul c₂) (hlim.congr' ?_))).resolve_right
        (sub_ne_zero.2 hne.symm)
    filter_upwards [hw0, hw₂0, (tendsto_add_atTop_nat 1).eventually hw₂0, hc,
      (tendsto_add_atTop_nat 1).eventually hc] with n h0 h20 h21 hcn hcn1
    simp only [Function.comp_apply]
    rw [hcn, hcn1]
    field_simp
    ring
  subst hc₂
  have hc₁ : c₁ - 1 = 0 := by
    by_contra h0
    refine isLittleO_irrefl hw0.frequently ((isLittleO_const_mul_left_iff h0).1 (hd.congr' ?_ .rfl))
    filter_upwards [hc] with n hn
    rw [hn]
    ring
  filter_upwards [hc] with n hn
  rw [hn, sub_eq_zero.1 hc₁]
  ring

end Casoratian

/-! ### Recessive solutions and uniqueness -/

section Roots

variable {f g fs gs : ℕ → ℂ} {ρ₁ ρ₂ α₁ α₂ : ℂ}

/-- If `w n ∼ ρ₁ⁿ n^α₁` is a solution for large `n` and `ρ₁ ≠ 0`, then `ρ₁` is a characteristic
root. -/
private theorem root_of_isEquivalent {w : ℕ → ℂ} {f₀ g₀ : ℂ} (hf : Tendsto f atTop (𝓝 f₀))
    (hg : Tendsto g atTop (𝓝 g₀)) (h₁ : ρ₁ ≠ 0)
    (hs : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw : w ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) : ρ₁ ^ 2 + f₀ * ρ₁ + g₀ = 0 := by
  have hq := tendsto_add_one_div hw
  have hlim := (((hq.comp (tendsto_add_atTop_nat 1)).mul hq).add (hf.mul hq)).add hg
  rw [← pow_two] at hlim
  refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
  have hw0 := hw.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α₁ h₁)
  filter_upwards [hs, hw0, (tendsto_add_atTop_nat 1).eventually hw0] with n hn h0 h1
  rw [Function.comp_apply, div_mul_div_cancel₀ h1]
  field_simp
  linear_combination hn

/-- If the equation has a solution `w n ∼ ρ₁ⁿ n^α₁`, it has one for each root `ρ₂ ≠ ρ₁`, with the
leading asymptotics `ρ₂ⁿ n^α₂`, if `ρ₁ ≠ 0`. -/
private theorem exists_eventually_solution_isEquivalent {w : ℕ → ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ₂ : ρ₂ ^ 2 + fs 0 * ρ₂ + gs 0 = 0) (h₁ : ρ₁ ≠ 0) (hne : ρ₁ ≠ ρ₂)
    (hα₂ : α₂ * (fs 0 * ρ₂ + 2 * gs 0) = fs 1 * ρ₂ + gs 1)
    (hs : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw : w ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) :
    ∃ w₂ : ℕ → ℂ, (∀ᶠ n in atTop, w₂ (n + 2) + f n * w₂ (n + 1) + g n * w₂ n = 0) ∧
      w₂ ~[atTop] fun n : ℕ ↦ ρ₂ ^ n * (n : ℂ) ^ α₂ := by
  have hρ₁ := root_of_isEquivalent
    (hf.tendsto_coeff_zero_of_pow tendsto_inv_atTop_nhds_zero_nat)
    (hg.tendsto_coeff_zero_of_pow tendsto_inv_atTop_nhds_zero_nat) h₁ hs hw
  -- so `ρ₂` is a simple root
  have hsub : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have hsum : fs 0 + 2 * ρ₂ = ρ₂ - ρ₁ :=
    mul_left_cancel₀ hsub (by linear_combination hρ₂ - hρ₁)
  obtain ⟨w₂, hw₂, hexp⟩ := exists_eventually_difference_solution hf hg hρ₂ hα₂ (hsum ▸ hsub)
  refine ⟨w₂, hw₂, isEquivalent_of_isBigO_sub_formalDifferenceSolution_one
    (differenceCoeff_zero fs gs ρ₂ α₂) ?_⟩
  refine ((hexp.isBigO 1).norm_right.congr' (.of_forall fun n ↦ ?_) ?_)
  · simp [formalDifferenceSolution_def]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    simpa using norm_pow_mul_cpow_mul_inv_pow ρ₂ α₂ 1 hn

/-- **The recessive solution** (DLMF 2.9(i)). Let `ρ₂` be a root of `ρ² + f₀ ρ + g₀ = 0` with
exponent `α₂` as in DLMF 2.9.6, and let `w₁ n ∼ ρ₁ⁿ n^α₁` be a solution for large `n` with
`ρ₁ ≠ ρ₂`. If `|ρ₁| < |ρ₂|`, or `|ρ₁| = |ρ₂|` and `Re α₁ < Re α₂`, then `w₁` is recessive:
`w₁ = o(w)` for every solution `w` that is not eventually a constant multiple of `w₁`. -/
theorem isLittleO_of_isEquivalent_of_not_eventuallyEq_const_mul {w₁ w : ℕ → ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ₂ : ρ₂ ^ 2 + fs 0 * ρ₂ + gs 0 = 0) (hne : ρ₁ ≠ ρ₂)
    (hα₂ : α₂ * (fs 0 * ρ₂ + 2 * gs 0) = fs 1 * ρ₂ + gs 1)
    (hlt : ‖ρ₁‖ < ‖ρ₂‖ ∨ ‖ρ₁‖ = ‖ρ₂‖ ∧ α₁.re < α₂.re)
    (hs₁ : ∀ᶠ n in atTop, w₁ (n + 2) + f n * w₁ (n + 1) + g n * w₁ n = 0)
    (hs : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw₁ : w₁ ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw : ¬∃ c : ℂ, w =ᶠ[atTop] fun n ↦ c * w₁ n) : w₁ =o[atTop] w := by
  rcases eq_or_ne ρ₁ 0 with rfl | h₁
  · exact (isLittleO_zero w atTop).congr' (eventuallyEq_zero_of_isEquivalent hw₁).symm .rfl
  obtain ⟨w₂, hs₂, hw₂⟩ :=
    exists_eventually_solution_isEquivalent hf hg hρ₂ h₁ hne hα₂ hs₁ hw₁
  exact isLittleO_of_not_eventuallyEq_const_mul hs₁ hs₂ hs ((hw₁.isBigO.trans_isLittleO
    (isLittleO_pow_mul_cpow hlt)).trans_isBigO hw₂.symm.isBigO) hw

/-- **Uniqueness** (DLMF 2.9(i)). Let `ρ₂` be a root of `ρ² + f₀ ρ + g₀ = 0` with exponent `α₂` as
in DLMF 2.9.6, and let `ρ₁ ≠ ρ₂` with `|ρ₁| < |ρ₂|`, or `|ρ₁| = |ρ₂|` and `Re α₁ ≤ Re α₂`. Then two
solutions for large `n` that are both asymptotic to `ρ₁ⁿ n^α₁` agree for large `n`. If the two roots
have equal moduli and exponents of equal real part, this applies to both of them. -/
theorem difference_solution_unique {w w' : ℕ → ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ₂ : ρ₂ ^ 2 + fs 0 * ρ₂ + gs 0 = 0) (hne : ρ₁ ≠ ρ₂)
    (hα₂ : α₂ * (fs 0 * ρ₂ + 2 * gs 0) = fs 1 * ρ₂ + gs 1)
    (hle : ‖ρ₁‖ < ‖ρ₂‖ ∨ ‖ρ₁‖ = ‖ρ₂‖ ∧ α₁.re ≤ α₂.re)
    (hs : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hs' : ∀ᶠ n in atTop, w' (n + 2) + f n * w' (n + 1) + g n * w' n = 0)
    (hw : w ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁)
    (hw' : w' ~[atTop] fun n : ℕ ↦ ρ₁ ^ n * (n : ℂ) ^ α₁) : w =ᶠ[atTop] w' := by
  rcases eq_or_ne ρ₁ 0 with rfl | h₁
  · exact (eventuallyEq_zero_of_isEquivalent hw).trans (eventuallyEq_zero_of_isEquivalent hw').symm
  obtain ⟨w₂, hs₂, hw₂⟩ := exists_eventually_solution_isEquivalent hf hg hρ₂ h₁ hne hα₂ hs hw
  exact eventuallyEq_of_isEquivalent hne (isBigO_pow_mul_cpow hle) hs₂ hs hs' hw₂ hw hw'

end Roots

end TauCeti
