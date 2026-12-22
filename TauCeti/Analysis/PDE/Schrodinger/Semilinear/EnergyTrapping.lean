/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.GroundState
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Energy trapping below the ground state `W`

On a Euclidean space `E` of dimension `n > 2`, the energy-critical Schrödinger equation
`i∂ₜu + Δu = μ |u| ^ (pₙ - 2) u`, with `pₙ = 2n / (n - 2)` the critical Sobolev exponent, has the
conserved **energy**

`E_μ(f) = ½ ‖∇f‖₂² + (μ / pₙ) ∫ |f| ^ pₙ`

on the homogeneous space `\dot H^1(E)` (`TauCeti.HomogeneousH1.energy`, with the **potential
energy** `∫ |f| ^ pₙ` as `TauCeti.HomogeneousH1.potentialEnergy`). In the focusing case `μ = -1`
the ground state `W` of `TauCeti.Yamabe.groundStateW` sets the thresholds: its kinetic energy
`‖∇W‖₂²` (`TauCeti.Yamabe.kineticEnergyW`) and its energy `E(W) = ‖∇W‖₂² / n`
(`TauCeti.Yamabe.energyW`). This file proves the static variational estimates of Kenig and Merle
that trap functions of energy below `E(W)` on one side of the kinetic threshold; with
conservation of energy they trap solutions of the focusing equation on the side where they start.

The sharp Sobolev inequality normalized by `W` reads, in energy form,

`∫ |f| ^ pₙ ≤ ‖∇f‖₂² y ^ β`, where `y = ‖∇f‖₂² / ‖∇W‖₂²` and `β = 2 / (n - 2)`

(`TauCeti.HomogeneousH1.potentialEnergy_le_norm_sq_mul_rpow`), so that
`E_{-1}(f) ≥ ‖∇W‖₂² g(y)` with `g(y) = y / 2 - y ^ (1 + β) / pₙ`. The function `g` increases on
`[0, 1]`, decreases on `[1, ∞)`, and `g(1) = 1 / n = E(W) / ‖∇W‖₂²`. Writing
`δ₁ = (2 δ₀ / 3) ^ (1 / 2)` and `δ₂ = (2 / 3) δ₀ ^ (1 / 2)`, the results are:

* **below the threshold**: if `‖∇f‖₂ ≤ ‖∇W‖₂`, then `E_{-1}(f) ≥ ‖∇f‖₂² / n`
  (`TauCeti.HomogeneousH1.norm_sq_div_finrank_le_energy`); if moreover
  `E_{-1}(f) ≤ (1 - δ₀) E(W)`, then `‖∇f‖₂² ≤ (1 - δ₁) ‖∇W‖₂²`
  (`TauCeti.HomogeneousH1.norm_sq_le_one_sub_sqrt_mul_kineticEnergyW`), and in dimensions
  `n ≤ 6` the coercivity bound `‖∇f‖₂² - ∫ |f| ^ pₙ ≥ (2 δ₁ / 3) ‖∇f‖₂²` holds
  (`TauCeti.HomogeneousH1.mul_norm_sq_le_norm_sq_sub_potentialEnergy`);
* **above the threshold**: if `‖∇f‖₂ ≥ ‖∇W‖₂` and `E_{-1}(f) ≤ (1 - δ₀) E(W)`, then
  `‖∇f‖₂² ≥ (1 + δ₂) ‖∇W‖₂²` for `δ₀ ≤ 1`
  (`TauCeti.HomogeneousH1.one_add_mul_kineticEnergyW_le_norm_sq`) and
  `‖∇f‖₂² - ∫ |f| ^ pₙ ≤ -(2 / (n - 2)) (δ₂ / (1 + δ₂)) ‖∇f‖₂²` for `0 ≤ δ₀`
  (`TauCeti.HomogeneousH1.norm_sq_sub_potentialEnergy_le_neg_mul`);
* **the gap**: no `f` with `‖∇f‖₂ = ‖∇W‖₂` has `E_{-1}(f) < E(W)`
  (`TauCeti.HomogeneousH1.energyW_le_energy_of_norm_sq_eq`). Hence along a continuous curve in
  `\dot H^1(E)`, on a preconnected set of times, all of whose values have energy below `E(W)`,
  the sign of `‖∇u(t)‖₂ - ‖∇W‖₂` cannot change
  (`TauCeti.HomogeneousH1.norm_sq_lt_kineticEnergyW_iff_of_isPreconnected`).

The quantitative bounds rest on `1 - n g(y) ≤ (3 / 2) (1 - y)²` on `[0, 1]`,
`1 - n g(y) ≤ (9 / 4) (y - 1)²` on `[1, 2]`, and, for `n ≤ 6`,
`1 - n g(y) ≤ (27 / 8) (1 - y ^ β)²` on `[0, 1]`; for `n ≥ 4` they follow from Bernoulli's
inequality `y ^ β ≤ 1 + β (y - 1)`, and in dimensions `3` and `6` they are polynomial
inequalities in `y` and `y ^ (1 / 2)`. The restriction `n ≤ 6` is needed: for `f = λW`, with `δ₀`
chosen so that `E_{-1}(λW) = (1 - δ₀) E(W)`, the two sides of the coercivity bound are, to first
order in `1 - λ²`, `2 / (n - 2)` and `(2 / 3) (n / (3 (n - 2))) ^ (1 / 2)` times
`(1 - λ²) ‖∇f‖₂²`, and the first is the smaller one once `n (n - 2) > 27`.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, Lemma 3.4, Corollary 3.8, Theorem 3.9, Corollary 3.13 and Remark 3.14.
* R. Killip and M. Visan, *Nonlinear Schrödinger equations at critical regularity*, Clay Math.
  Proc. 17 (2013), Corollary 4.5.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Yamabe

/-! ### The real inequalities behind the trapping

For `n > 2`, `0 ≤ y` and `z = y ^ (2 / (n - 2))`, write
`Φ(y) = 1 - n (y / 2 - y z / pₙ) = 1 - n y / 2 + ((n - 2) / 2) y z`; when `y = ‖∇f‖₂² / ‖∇W‖₂²`,
`E_{-1}(f) ≤ (1 - δ₀) E(W)` forces `δ₀ ≤ Φ(y)`. -/

/-- The expression `Φ(y)` without the critical exponent. -/
private theorem one_sub_mul_sub_div_criticalExponent {n : ℕ} (hn : 2 < n) (y z : ℝ) :
    1 - (n : ℝ) * (y / 2 - y * z / criticalExponent n) =
      1 - n * y / 2 + ((n : ℝ) - 2) / 2 * y * z := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [criticalExponent_def]
  field_simp
  ring

/-- Bernoulli's inequality `y ^ β ≤ 1 + β (y - 1)` for `β = 2 / (n - 2) ≤ 1`, that is `n ≥ 4`. -/
private theorem rpow_le_one_add_mul {n : ℕ} (hn : 4 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    y ^ (2 / ((n : ℝ) - 2)) ≤ 1 + 2 / ((n : ℝ) - 2) * (y - 1) := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have := rpow_one_add_le_one_add_mul_self (s := y - 1) (by linarith)
    (p := 2 / ((n : ℝ) - 2)) (div_nonneg two_pos.le (by linarith))
    (by rw [div_le_one (by linarith)]; linarith)
  rwa [add_sub_cancel] at this

/-- For `n ≥ 4`, Bernoulli's inequality gives `Φ(y) ≤ (1 - y)²` for every `y ≥ 0`. -/
private theorem phi_le_sq_of_four_le {n : ℕ} (hn : 4 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    1 - n * y / 2 + ((n : ℝ) - 2) / 2 * y * y ^ (2 / ((n : ℝ) - 2)) ≤ (1 - y) ^ 2 := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hz := mul_le_mul_of_nonneg_left (rpow_le_one_add_mul hn hy)
    (mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ n - 2) two_pos.le) hy)
  have hid : ((n : ℝ) - 2) / 2 * y * (1 + 2 / ((n : ℝ) - 2) * (y - 1)) =
      ((n : ℝ) - 2) / 2 * y + y * (y - 1) := by
    field_simp
  nlinarith

/-- In dimension `3`, `y ^ (2 / (3 - 2)) = y ^ 2`. -/
private theorem rpow_three (y : ℝ) : y ^ (2 / (((3 : ℕ) : ℝ) - 2)) = y ^ 2 := by
  norm_num

/-- **Below the threshold**: `Φ(y) ≤ (3 / 2) (1 - y)²` for `0 ≤ y ≤ 1`, in every dimension. -/
private theorem phi_le_of_le_one {n : ℕ} (hn : 2 < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - (n : ℝ) * (y / 2 - y * y ^ (2 / ((n : ℝ) - 2)) / criticalExponent n) ≤
      3 / 2 * (1 - y) ^ 2 := by
  rw [one_sub_mul_sub_div_criticalExponent hn]
  rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
  · rw [rpow_three]
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (1 - y)) (sub_nonneg.2 hy1)]
  · nlinarith [phi_le_sq_of_four_le hn4 hy0, sq_nonneg (1 - y)]

/-- **Above the threshold**: `Φ(y) ≤ (9 / 4) (y - 1)²` for `1 ≤ y ≤ 2`, in every dimension. -/
private theorem phi_le_of_one_le {n : ℕ} (hn : 2 < n) {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    1 - (n : ℝ) * (y / 2 - y * y ^ (2 / ((n : ℝ) - 2)) / criticalExponent n) ≤
      9 / 4 * (y - 1) ^ 2 := by
  rw [one_sub_mul_sub_div_criticalExponent hn]
  rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
  · rw [rpow_three]
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (y - 1)) (by linarith : (0 : ℝ) ≤ 5 - 2 * y)]
  · nlinarith [phi_le_sq_of_four_le hn4 (by linarith : (0 : ℝ) ≤ y), sq_nonneg (y - 1)]

/-- **Coercivity**: `Φ(y) ≤ (27 / 8) (1 - y ^ (2 / (n - 2)))²` for `0 ≤ y ≤ 1` in dimensions
`n ≤ 6`. -/
private theorem phi_le_of_le_six {n : ℕ} (hn : 2 < n) (hn6 : n ≤ 6) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    1 - (n : ℝ) * (y / 2 - y * y ^ (2 / ((n : ℝ) - 2)) / criticalExponent n) ≤
      27 / 8 * (1 - y ^ (2 / ((n : ℝ) - 2))) ^ 2 := by
  rw [one_sub_mul_sub_div_criticalExponent hn]
  obtain rfl | rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  · rw [rpow_three]
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (1 - y)) (by nlinarith : (0 : ℝ) ≤ 27 / 8 * (1 + y) ^ 2 -
      (2 + y) / 2)]
  · norm_num
    nlinarith [sq_nonneg (1 - y)]
  · -- `β = 2 / 3`: Bernoulli gives `Φ(y) ≤ (1 - y)²` and `1 - y ^ β ≥ β (1 - y) ≥ 0`.
    have hΦ := phi_le_sq_of_four_le (by norm_num : 4 ≤ 5) hy0
    have hz := rpow_le_one_add_mul (by norm_num : 4 ≤ 5) hy0
    norm_num at hΦ hz ⊢
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 / 3 * (1 - y))
      (by linarith : 2 / 3 * (1 - y) ≤ 1 - y ^ (2 / 3 : ℝ)) 2
    nlinarith
  · -- `β = 1 / 2`: with `s = √y`, `Φ(y) = (1 - s)² (1 + 2 s)`.
    obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ y = s ^ 2 :=
      ⟨√y, Real.sqrt_nonneg _, (Real.sq_sqrt hy0).symm⟩
    have hs : (s ^ 2) ^ (2 / (((6 : ℕ) : ℝ) - 2)) = s := by
      rw [show (2 : ℝ) / (((6 : ℕ) : ℝ) - 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hs0]
    have hs1 : s ≤ 1 := by nlinarith
    rw [hs]
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (1 - s)) (sub_nonneg.2 hs1)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HomogeneousH1

/-! ### The energy -/

/-- The **potential energy** `∫ |f| ^ pₙ` of `f ∈ \dot H^1(E)`, `pₙ = 2n / (n - 2)` the critical
Sobolev exponent of `n = dim E > 2`, where `f` is read as a function in `L^{pₙ}(E; ℂ)` through the
Sobolev embedding `TauCeti.HomogeneousH1.sobolevEmbeddingL`. -/
def potentialEnergy (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) : ℝ :=
  ∫ x, ‖sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f x‖ ^
    criticalExponent (finrank ℝ E)

/-- Unfolding lemma for `TauCeti.HomogeneousH1.potentialEnergy`. -/
theorem potentialEnergy_def (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn f =
      ∫ x, ‖sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f x‖ ^
        criticalExponent (finrank ℝ E) :=
  (rfl)

/-- The potential energy is nonnegative. -/
theorem potentialEnergy_nonneg (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    0 ≤ potentialEnergy hn f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The **energy** `E_μ(f) = ½ ‖∇f‖₂² + (μ / pₙ) ∫ |f| ^ pₙ` of `f ∈ \dot H^1(E)`, conserved by the
energy-critical Schrödinger equation `i∂ₜu + Δu = μ |u| ^ (pₙ - 2) u`, where
`pₙ = 2n / (n - 2)` and `n = dim E > 2`. The sign `μ = 1` is defocusing and `μ = -1` focusing. -/
def energy (hn : 2 < finrank ℝ E) (μ : ℝ) (f : HomogeneousH1 E) : ℝ :=
  ‖f‖ ^ 2 / 2 + μ / criticalExponent (finrank ℝ E) * potentialEnergy hn f

/-- Unfolding lemma for `TauCeti.HomogeneousH1.energy`. -/
theorem energy_def (hn : 2 < finrank ℝ E) (μ : ℝ) (f : HomogeneousH1 E) :
    energy hn μ f = ‖f‖ ^ 2 / 2 + μ / criticalExponent (finrank ℝ E) * potentialEnergy hn f :=
  (rfl)

/-- For a nonpositive sign `μ ≤ 0`, the energy is at most the half kinetic energy
`‖∇f‖₂² / 2`. -/
theorem energy_le_norm_sq_div_two (hn : 2 < finrank ℝ E) {μ : ℝ} (hμ : μ ≤ 0)
    (f : HomogeneousH1 E) : energy hn μ f ≤ ‖f‖ ^ 2 / 2 := by
  rw [energy_def]
  have := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hμ (criticalExponent_pos hn).le) (potentialEnergy_nonneg hn f)
  linarith

/-- The potential energy in terms of the focusing energy:
`∫ |f| ^ pₙ = pₙ (‖∇f‖₂² / 2 - E_{-1}(f))`. -/
theorem potentialEnergy_eq_criticalExponent_mul (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn f = criticalExponent (finrank ℝ E) * (‖f‖ ^ 2 / 2 - energy hn (-1) f) := by
  have hp := (criticalExponent_pos hn).ne'
  rw [energy_def]
  field_simp
  ring

/-- **The sharp Sobolev inequality in energy form**: in dimension `n > 2`, every
`f ∈ \dot H^1(E)` satisfies `∫ |f| ^ pₙ ≤ ‖∇f‖₂² (‖∇f‖₂² / ‖∇W‖₂²) ^ (2 / (n - 2))`. -/
theorem potentialEnergy_le_norm_sq_mul_rpow (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn f ≤
      ‖f‖ ^ 2 * (‖f‖ ^ 2 / kineticEnergyW E) ^ (2 / ((finrank ℝ E : ℝ) - 2)) := by
  have hK := kineticEnergyW_pos hn
  have hP := potentialEnergy_nonneg hn f
  have hy : 0 ≤ ‖f‖ ^ 2 / kineticEnergyW E := div_nonneg (sq_nonneg _) hK.le
  have hn2 : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hn)
  -- With `r = 2 / pₙ`, the sharp inequality `P ^ r K ≤ K ^ r ‖∇f‖₂²` reads `P ^ r ≤ K ^ r y`.
  have hr0 : 0 < 2 / criticalExponent (finrank ℝ E) := div_pos two_pos (criticalExponent_pos hn)
  have hS := rpow_integral_norm_sobolevEmbeddingL_mul_kineticEnergyW_le hn f
  rw [← kineticEnergyW_eq_integral_rpow hn, ← potentialEnergy_def hn, ← le_div_iff₀ hK,
    mul_div_assoc] at hS
  -- Raise both sides to the power `r⁻¹ = pₙ / 2 = 1 + 2 / (n - 2)`.
  have hr : (2 / criticalExponent (finrank ℝ E))⁻¹ = 1 + 2 / ((finrank ℝ E : ℝ) - 2) := by
    rw [inv_div, criticalExponent_def]
    field_simp
    ring
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hP _) hS (inv_nonneg.2 hr0.le)
  rw [Real.rpow_rpow_inv hP hr0.ne', Real.mul_rpow (Real.rpow_nonneg hK.le _) hy,
    Real.rpow_rpow_inv hK.le hr0.ne', hr, Real.rpow_add' hy (by positivity), Real.rpow_one,
    ← mul_assoc, mul_div_cancel₀ _ hK.ne'] at h
  exact h

/-- The lower bound `E_{-1}(f) ≥ ‖∇W‖₂² g(y)`, `g(y) = y / 2 - y ^ (1 + β) / pₙ`, from the sharp
Sobolev inequality, with `y = ‖∇f‖₂² / ‖∇W‖₂²` and `β = 2 / (n - 2)`. -/
private theorem kineticEnergyW_mul_le_energy (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    kineticEnergyW E * (‖f‖ ^ 2 / kineticEnergyW E / 2 -
      ‖f‖ ^ 2 / kineticEnergyW E * (‖f‖ ^ 2 / kineticEnergyW E) ^
        (2 / ((finrank ℝ E : ℝ) - 2)) / criticalExponent (finrank ℝ E)) ≤
      energy hn (-1) f := by
  have hK := kineticEnergyW_pos hn
  have hp := criticalExponent_pos hn
  have hS := potentialEnergy_le_norm_sq_mul_rpow hn f
  rw [energy_def, mul_sub, mul_div_assoc', mul_div_cancel₀ _ hK.ne', mul_div_assoc',
    ← mul_assoc, mul_div_cancel₀ _ hK.ne', neg_div, neg_mul, ← sub_eq_add_neg, div_mul_eq_mul_div,
    one_mul]
  gcongr

/-- An energy bound `E_{-1}(f) ≤ (1 - δ₀) E(W)` gives `δ₀ ≤ Φ(y)` for `y = ‖∇f‖₂² / ‖∇W‖₂²`. -/
private theorem le_one_sub_mul_of_energy_le (hn : 2 < finrank ℝ E) {f : HomogeneousH1 E}
    {δ₀ : ℝ} (hE : energy hn (-1) f ≤ (1 - δ₀) * energyW E) :
    δ₀ ≤ 1 - (finrank ℝ E : ℝ) * (‖f‖ ^ 2 / kineticEnergyW E / 2 -
      ‖f‖ ^ 2 / kineticEnergyW E * (‖f‖ ^ 2 / kineticEnergyW E) ^
        (2 / ((finrank ℝ E : ℝ) - 2)) / criticalExponent (finrank ℝ E)) := by
  have hK := kineticEnergyW_pos hn
  have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have h := (kineticEnergyW_mul_le_energy hn f).trans hE
  rw [energyW_eq_kineticEnergyW_div_finrank hn, show (1 - δ₀) * (kineticEnergyW E / finrank ℝ E) =
    kineticEnergyW E * ((1 - δ₀) / finrank ℝ E) by ring] at h
  have h' := le_of_mul_le_mul_left h hK
  rw [le_div_iff₀ hn0] at h'
  linarith

/-! ### Energy trapping -/

/-- **Energy below the threshold**: if `‖∇f‖₂ ≤ ‖∇W‖₂`, then `E_{-1}(f) ≥ ‖∇f‖₂² / n`. In
particular the energy is nonnegative there. -/
theorem norm_sq_div_finrank_le_energy (hn : 2 < finrank ℝ E) {f : HomogeneousH1 E}
    (hf : ‖f‖ ^ 2 ≤ kineticEnergyW E) : ‖f‖ ^ 2 / finrank ℝ E ≤ energy hn (-1) f := by
  have hK := kineticEnergyW_pos hn
  have hy0 : 0 ≤ ‖f‖ ^ 2 / kineticEnergyW E := div_nonneg (sq_nonneg _) hK.le
  have hy1 : ‖f‖ ^ 2 / kineticEnergyW E ≤ 1 := (div_le_one hK).2 hf
  have hn2 : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hn)
  -- `∫ |f| ^ pₙ ≤ ‖∇f‖₂² y ^ β ≤ ‖∇f‖₂²`, and `1 / 2 - 1 / pₙ = 1 / n`.
  have hP := (potentialEnergy_le_norm_sq_mul_rpow hn f).trans
    (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one hy0 hy1 (by positivity)))
  have hid : ‖f‖ ^ 2 / finrank ℝ E =
      ‖f‖ ^ 2 / 2 + -1 / criticalExponent (finrank ℝ E) * ‖f‖ ^ 2 := by
    rw [criticalExponent_def]
    field_simp
    ring
  rw [hid, energy_def]
  have := mul_le_mul_of_nonpos_left hP
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (criticalExponent_pos hn).le)
  linarith

/-- **The gap**: no `f ∈ \dot H^1(E)` with `‖∇f‖₂ = ‖∇W‖₂` has energy below `E(W)`. -/
theorem energyW_le_energy_of_norm_sq_eq (hn : 2 < finrank ℝ E) {f : HomogeneousH1 E}
    (hf : ‖f‖ ^ 2 = kineticEnergyW E) : energyW E ≤ energy hn (-1) f := by
  rw [energyW_eq_kineticEnergyW_div_finrank hn, ← hf]
  exact norm_sq_div_finrank_le_energy hn hf.le

/-- **Trapping along curves**: let `u` be continuous with values in `\dot H^1(E)` on a
preconnected set `I`, typically an interval of times, with energy `E_{-1}(u(t)) < E(W)` for every
`t ∈ I`. Then `‖∇u(s)‖₂ < ‖∇W‖₂` exactly when `‖∇u(t)‖₂ < ‖∇W‖₂`, for all `s, t ∈ I`. -/
theorem norm_sq_lt_kineticEnergyW_iff_of_isPreconnected (hn : 2 < finrank ℝ E)
    {X : Type*} [TopologicalSpace X] {I : Set X} (hI : IsPreconnected I)
    {u : X → HomogeneousH1 E} (hu : ContinuousOn u I)
    (hE : ∀ t ∈ I, energy hn (-1) (u t) < energyW E) {s t : X} (hs : s ∈ I) (ht : t ∈ I) :
    ‖u s‖ ^ 2 < kineticEnergyW E ↔ ‖u t‖ ^ 2 < kineticEnergyW E := by
  suffices key : ∀ a ∈ I, ∀ b ∈ I, ‖u a‖ ^ 2 < kineticEnergyW E → ‖u b‖ ^ 2 < kineticEnergyW E from
    ⟨key s hs t ht, key t ht s hs⟩
  intro a ha b hb hab
  by_contra hba
  obtain ⟨r, hr, hrK⟩ := hI.intermediate_value ha hb (hu.norm.pow 2)
    ⟨hab.le, not_lt.1 hba⟩
  exact (hE r hr).not_ge (energyW_le_energy_of_norm_sq_eq hn hrK)

/-- **Kinetic energy below the threshold**: if `‖∇f‖₂ ≤ ‖∇W‖₂` and `E_{-1}(f) ≤ (1 - δ₀) E(W)`,
then `‖∇f‖₂² ≤ (1 - δ₁) ‖∇W‖₂²` with `δ₁ = (2 δ₀ / 3) ^ (1 / 2)`. -/
theorem norm_sq_le_one_sub_sqrt_mul_kineticEnergyW (hn : 2 < finrank ℝ E)
    {f : HomogeneousH1 E} {δ₀ : ℝ} (hf : ‖f‖ ^ 2 ≤ kineticEnergyW E)
    (hE : energy hn (-1) f ≤ (1 - δ₀) * energyW E) :
    ‖f‖ ^ 2 ≤ (1 - √(2 * δ₀ / 3)) * kineticEnergyW E := by
  have hK := kineticEnergyW_pos hn
  have hy0 : 0 ≤ ‖f‖ ^ 2 / kineticEnergyW E := div_nonneg (sq_nonneg _) hK.le
  have hy1 : ‖f‖ ^ 2 / kineticEnergyW E ≤ 1 := (div_le_one hK).2 hf
  have h := (le_one_sub_mul_of_energy_le hn hE).trans (phi_le_of_le_one hn hy0 hy1)
  have hδ : √(2 * δ₀ / 3) ≤ 1 - ‖f‖ ^ 2 / kineticEnergyW E :=
    (Real.sqrt_le_left (sub_nonneg.2 hy1)).2 (by linarith)
  rw [← div_le_iff₀ hK]
  linarith

/-- **Coercivity below the threshold**: in dimension `2 < n ≤ 6`, if `‖∇f‖₂ ≤ ‖∇W‖₂` and
`E_{-1}(f) ≤ (1 - δ₀) E(W)`, then `‖∇f‖₂² - ∫ |f| ^ pₙ ≥ (2 δ₁ / 3) ‖∇f‖₂²` with
`δ₁ = (2 δ₀ / 3) ^ (1 / 2)`. -/
theorem mul_norm_sq_le_norm_sq_sub_potentialEnergy (hn : 2 < finrank ℝ E)
    (hn6 : finrank ℝ E ≤ 6) {f : HomogeneousH1 E} {δ₀ : ℝ} (hf : ‖f‖ ^ 2 ≤ kineticEnergyW E)
    (hE : energy hn (-1) f ≤ (1 - δ₀) * energyW E) :
    2 / 3 * √(2 * δ₀ / 3) * ‖f‖ ^ 2 ≤ ‖f‖ ^ 2 - potentialEnergy hn f := by
  have hK := kineticEnergyW_pos hn
  set y := ‖f‖ ^ 2 / kineticEnergyW E
  set z := y ^ (2 / ((finrank ℝ E : ℝ) - 2))
  have hy0 : 0 ≤ y := div_nonneg (sq_nonneg _) hK.le
  have hy1 : y ≤ 1 := (div_le_one hK).2 hf
  have hn2 : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hn)
  have hz1 : z ≤ 1 := Real.rpow_le_one hy0 hy1 (by positivity)
  have h := (le_one_sub_mul_of_energy_le hn hE).trans (phi_le_of_le_six hn hn6 hy0 hy1)
  -- `(2 / 3) δ₁ ≤ 1 - z`, and `‖∇f‖₂² - ∫ |f| ^ pₙ ≥ ‖∇f‖₂² (1 - z)`.
  have hδ : √(2 * δ₀ / 3) ≤ 3 / 2 * (1 - z) :=
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have hP := potentialEnergy_le_norm_sq_mul_rpow hn f
  nlinarith [sq_nonneg ‖f‖]

/-- **Kinetic energy above the threshold**: if `‖∇f‖₂ ≥ ‖∇W‖₂` and `E_{-1}(f) ≤ (1 - δ₀) E(W)`
with `δ₀ ≤ 1`, then `‖∇f‖₂² ≥ (1 + δ₂) ‖∇W‖₂²` with `δ₂ = (2 / 3) δ₀ ^ (1 / 2)`. -/
theorem one_add_mul_kineticEnergyW_le_norm_sq (hn : 2 < finrank ℝ E) {f : HomogeneousH1 E}
    {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1) (hf : kineticEnergyW E ≤ ‖f‖ ^ 2)
    (hE : energy hn (-1) f ≤ (1 - δ₀) * energyW E) :
    (1 + 2 / 3 * √δ₀) * kineticEnergyW E ≤ ‖f‖ ^ 2 := by
  have hK := kineticEnergyW_pos hn
  have hy1 : 1 ≤ ‖f‖ ^ 2 / kineticEnergyW E := (one_le_div hK).2 hf
  rw [← le_div_iff₀ hK]
  rcases le_or_gt (‖f‖ ^ 2 / kineticEnergyW E) 2 with hy2 | hy2
  · have h := (le_one_sub_mul_of_energy_le hn hE).trans (phi_le_of_one_le hn hy1 hy2)
    have hδ : √δ₀ ≤ 3 / 2 * (‖f‖ ^ 2 / kineticEnergyW E - 1) :=
      (Real.sqrt_le_left (by linarith)).2 (by linarith)
    linarith
  · have hδ : √δ₀ ≤ 1 := Real.sqrt_le_one.2 hδ₀
    linarith

/-- **Coercivity above the threshold**: if `‖∇f‖₂ ≥ ‖∇W‖₂` and `E_{-1}(f) ≤ (1 - δ₀) E(W)` with
`0 ≤ δ₀`, then `‖∇f‖₂² - ∫ |f| ^ pₙ ≤ -(2 / (n - 2)) (δ₂ / (1 + δ₂)) ‖∇f‖₂²` with
`δ₂ = (2 / 3) δ₀ ^ (1 / 2)`. -/
theorem norm_sq_sub_potentialEnergy_le_neg_mul (hn : 2 < finrank ℝ E) {f : HomogeneousH1 E}
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hf : kineticEnergyW E ≤ ‖f‖ ^ 2)
    (hE : energy hn (-1) f ≤ (1 - δ₀) * energyW E) :
    ‖f‖ ^ 2 - potentialEnergy hn f ≤
      -(2 / ((finrank ℝ E : ℝ) - 2)) * (2 / 3 * √δ₀ / (1 + 2 / 3 * √δ₀)) * ‖f‖ ^ 2 := by
  have hK := kineticEnergyW_pos hn
  have hn2 : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hn)
  have hδ₂ : 0 ≤ 2 / 3 * √δ₀ := by positivity
  have hβ : 0 ≤ 2 / ((finrank ℝ E : ℝ) - 2) := by positivity
  -- `(1 - δ₀) ‖∇W‖₂² ≤ ‖∇f‖₂² / (1 + δ₂)`: for `δ₀ ≤ 1` by the bound on `‖∇f‖₂²`, and for `δ₀ > 1`
  -- because the left side is negative.
  have key : (1 - δ₀) * kineticEnergyW E ≤ ‖f‖ ^ 2 / (1 + 2 / 3 * √δ₀) := by
    rw [le_div_iff₀ (by linarith)]
    rcases le_or_gt δ₀ 1 with hδ₀' | hδ₀'
    · nlinarith [one_add_mul_kineticEnergyW_le_norm_sq hn hδ₀' hf hE]
    · have := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - δ₀ ≤ 0) hK.le)
        (by linarith : 0 ≤ 1 + 2 / 3 * √δ₀)
      linarith [sq_nonneg ‖f‖]
  -- `‖∇f‖₂² - ∫ |f| ^ pₙ = pₙ E_{-1}(f) - (2 / (n - 2)) ‖∇f‖₂²`, `pₙ E(W) = (2 / (n - 2)) ‖∇W‖₂²`.
  have hpE := mul_le_mul_of_nonneg_left hE (criticalExponent_pos hn).le
  have hpEW : criticalExponent (finrank ℝ E) * ((1 - δ₀) * energyW E) =
      2 / ((finrank ℝ E : ℝ) - 2) * ((1 - δ₀) * kineticEnergyW E) := by
    rw [energyW_eq_kineticEnergyW_div_finrank hn, criticalExponent_def]
    field_simp
  have hpa : ‖f‖ ^ 2 - criticalExponent (finrank ℝ E) * (‖f‖ ^ 2 / 2) =
      -(2 / ((finrank ℝ E : ℝ) - 2)) * ‖f‖ ^ 2 := by
    rw [criticalExponent_def]
    field_simp
    ring
  have hrhs : -(2 / ((finrank ℝ E : ℝ) - 2)) * (2 / 3 * √δ₀ / (1 + 2 / 3 * √δ₀)) * ‖f‖ ^ 2 =
      -(2 / ((finrank ℝ E : ℝ) - 2)) * ‖f‖ ^ 2 +
        2 / ((finrank ℝ E : ℝ) - 2) * (‖f‖ ^ 2 / (1 + 2 / 3 * √δ₀)) := by
    field_simp
    ring
  rw [potentialEnergy_eq_criticalExponent_mul hn, mul_sub, hrhs]
  linarith [mul_le_mul_of_nonneg_left key hβ]

end HomogeneousH1

end TauCeti
