/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

# The energy of one bit of a horizon

The area law `S = k_B c³ A / (4 G hbar)` and the Gibbons–Hawking temperature
`T = hbar H / (2 π k_B)` of a horizon with Hubble rate `H` fix the energy of one bit.

## i. Overview

A bit has the area `a₀ = 4 ℓ_P² log 2`, with `ℓ_P² = G hbar / c³`, so that its entropy is
`k_B log 2`. Multiplying by the temperature gives its energy, `k_B T log 2 = H c³ a₀ / (8 π G)`.
The right side is the Clausius ratio per unit area, `T · dS/dA = H c³ / (8 π G)`, times the area
of the bit. Erasing a bit therefore costs at least `hbar H log 2 / (2 π)`, provided that the
heat `Q` released satisfies the Landauer–Clausius bound `T · S(a₀) ≤ Q`, which enters as the
hypothesis `hQ` and is not derived here.

This is the step that follows the Unruh temperature and the Clausius relation in Jacobson's
derivation of the Einstein equation from the area law.

## ii. Key results

- `HorizonBit.chain_eq` : `k_B · T · log 2 = H c³ a₀ / (8 π G)`.
- `HorizonBit.clausius_density` : `T · dS/dA = H c³ / (8 π G)`.
- `HorizonBit.erase_bit_costs_horizonBitEnergy` : erasing a bit costs at least that energy.
- `HorizonBit.erase_N_bits_cost` : erasing `N` bits costs at least `N` times that energy.
- `HorizonBit.horizonBitEnergy_formula` : the energy is `hbar H log 2 / (2 π)`.
-/

@[expose] public section

namespace HorizonBit

open Real

/-- The squared Planck length `ℓ_P² = G hbar / c³`. -/
noncomputable def planckLengthSq (G hbar c : ℝ) : ℝ := G * hbar / c ^ 3

/-- The area of one bit, `a₀ = 4 ℓ_P² log 2`. -/
noncomputable def bitArea (G hbar c : ℝ) : ℝ := 4 * planckLengthSq G hbar c * log 2

/-- The area-law entropy `S(A) = k_B c³ A / (4 G hbar)`. -/
noncomputable def areaEntropy (kB G hbar c A : ℝ) : ℝ := kB * c ^ 3 * A / (4 * G * hbar)

/-- The Gibbons–Hawking temperature `T = hbar H / (2 π k_B)`. -/
noncomputable def gibbonsHawkingTemperature (kB hbar H : ℝ) : ℝ := hbar * H / (2 * π * kB)

/-- The energy of one bit, `H c³ a₀ / (8 π G)`. -/
noncomputable def horizonBitEnergy (G hbar c H : ℝ) : ℝ :=
  H * c ^ 3 / (8 * π * G) * bitArea G hbar c

variable {kB G hbar c H Q : ℝ}

/-- One bit of area has entropy `k_B log 2`. -/
theorem areaEntropy_bitArea (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    areaEntropy kB G hbar c (bitArea G hbar c) = kB * log 2 := by
  unfold areaEntropy bitArea planckLengthSq
  field_simp

theorem gibbonsHawkingTemperature_pos (hkB : 0 < kB) (hhb : 0 < hbar) (hH : 0 < H) :
    0 < gibbonsHawkingTemperature kB hbar H := by
  unfold gibbonsHawkingTemperature
  positivity

theorem horizonBitEnergy_pos (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (hH : 0 < H) :
    0 < horizonBitEnergy G hbar c H := by
  have := log_pos (by norm_num : (1 : ℝ) < 2)
  unfold horizonBitEnergy bitArea planckLengthSq
  positivity

/-- `k_B · T · log 2 = H c³ a₀ / (8 π G)`. -/
theorem chain_eq (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    kB * gibbonsHawkingTemperature kB hbar H * log 2 = horizonBitEnergy G hbar c H := by
  unfold gibbonsHawkingTemperature horizonBitEnergy bitArea planckLengthSq
  field_simp
  ring

/-- `T · dS/dA = H c³ / (8 π G)`, the Clausius relation per unit area. -/
theorem clausius_density (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    gibbonsHawkingTemperature kB hbar H * (kB * c ^ 3 / (4 * G * hbar)) =
      H * c ^ 3 / (8 * π * G) := by
  unfold gibbonsHawkingTemperature
  field_simp
  ring

/-- Erasing one bit of the horizon costs at least `H c³ a₀ / (8 π G)`. -/
theorem erase_bit_costs_horizonBitEnergy (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar)
    (hc : 0 < c)
    (hQ : gibbonsHawkingTemperature kB hbar H * areaEntropy kB G hbar c (bitArea G hbar c) ≤ Q) :
    horizonBitEnergy G hbar c H ≤ Q := by
  rw [areaEntropy_bitArea hG hhb hc] at hQ
  have := chain_eq (H := H) hkB hG hhb hc
  linarith

/-- Erasing `N` bits costs at least `N` times the energy of one bit. -/
theorem erase_N_bits_cost (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (N : ℕ)
    (hQ : gibbonsHawkingTemperature kB hbar H *
      areaEntropy kB G hbar c (N * bitArea G hbar c) ≤ Q) :
    (N : ℝ) * horizonBitEnergy G hbar c H ≤ Q := by
  have e : areaEntropy kB G hbar c (N * bitArea G hbar c) =
      N * areaEntropy kB G hbar c (bitArea G hbar c) := by
    unfold areaEntropy
    ring
  rw [e, areaEntropy_bitArea hG hhb hc] at hQ
  have : gibbonsHawkingTemperature kB hbar H * (N * (kB * log 2)) =
      N * horizonBitEnergy G hbar c H := by
    rw [← chain_eq hkB hG hhb hc]
    ring
  linarith

/-- The energy of a bit is monotone in the Hubble rate. -/
theorem horizonBitEnergy_mono {H' : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (h : H ≤ H') :
    horizonBitEnergy G hbar c H ≤ horizonBitEnergy G hbar c H' := by
  have hb : 0 ≤ bitArea G hbar c := by
    unfold bitArea planckLengthSq
    positivity
  unfold horizonBitEnergy
  have h2 : H * c ^ 3 / (8 * π * G) ≤ H' * c ^ 3 / (8 * π * G) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right h (by positivity)
  exact mul_le_mul_of_nonneg_right h2 hb

/-- For `H > 0` the energy of a bit is positive and equals `hbar H log 2 / (2 π)`. -/
theorem horizonBitEnergy_formula (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    (hH : 0 < H) :
    0 < horizonBitEnergy G hbar c H ∧
      horizonBitEnergy G hbar c H = hbar * H / (2 * π) * log 2 := by
  refine ⟨horizonBitEnergy_pos hG hhb hc hH, ?_⟩
  rw [← chain_eq (kB := kB) hkB hG hhb hc]
  unfold gibbonsHawkingTemperature
  field_simp

end HorizonBit
