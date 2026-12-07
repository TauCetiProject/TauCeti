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
of the bit, so `T · S(a₀) = horizonBitEnergy` and `T · S(N a₀) = N · horizonBitEnergy`.

## ii. Key results

- `HorizonBit.chain_eq` : `k_B · T · log 2 = H c³ a₀ / (8 π G)`.
- `HorizonBit.clausius_density` : `T · dS/dA = H c³ / (8 π G)`.
- `HorizonBit.gibbonsHawkingTemperature_mul_areaEntropy_bitArea` : `T · S(a₀) = horizonBitEnergy`.
- `HorizonBit.gibbonsHawkingTemperature_mul_areaEntropy_nat_mul_bitArea` :
  `T · S(N a₀) = N · horizonBitEnergy`.
- `HorizonBit.horizonBitEnergy_eq` : closed form `hbar * H / (2 * π) * log 2`.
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

variable {kB G hbar c H : ℝ}

/-- One bit of area has entropy `k_B log 2`. -/
theorem areaEntropy_bitArea (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    areaEntropy kB G hbar c (bitArea G hbar c) = kB * log 2 := by
  unfold areaEntropy bitArea planckLengthSq
  field_simp

/-- Positivity of the Gibbons–Hawking temperature for positive `kB`, `hbar`, and `H`. -/
theorem gibbonsHawkingTemperature_pos (hkB : 0 < kB) (hhb : 0 < hbar) (hH : 0 < H) :
    0 < gibbonsHawkingTemperature kB hbar H := by
  unfold gibbonsHawkingTemperature
  positivity

/-- Positivity of `horizonBitEnergy` for positive `G`, `hbar`, `c`, and `H`. -/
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

/-- Multiplying the Gibbons–Hawking temperature by the area-law entropy of `N` bits gives
`N * horizonBitEnergy`. -/
theorem gibbonsHawkingTemperature_mul_areaEntropy_nat_mul_bitArea
    (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (N : ℕ) :
    gibbonsHawkingTemperature kB hbar H *
        areaEntropy kB G hbar c ((N : ℝ) * bitArea G hbar c) =
      (N : ℝ) * horizonBitEnergy G hbar c H := by
  have e : areaEntropy kB G hbar c ((N : ℝ) * bitArea G hbar c) =
      (N : ℝ) * areaEntropy kB G hbar c (bitArea G hbar c) := by
    unfold areaEntropy
    ring
  rw [e, areaEntropy_bitArea hG hhb hc, ← chain_eq hkB hG hhb hc]
  ring

/-- Multiplying the Gibbons–Hawking temperature by the area-law entropy of one bit gives
`horizonBitEnergy`. -/
theorem gibbonsHawkingTemperature_mul_areaEntropy_bitArea
    (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    gibbonsHawkingTemperature kB hbar H * areaEntropy kB G hbar c (bitArea G hbar c) =
      horizonBitEnergy G hbar c H := by
  simpa using gibbonsHawkingTemperature_mul_areaEntropy_nat_mul_bitArea hkB hG hhb hc 1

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

/-- Closed form of the energy of one bit: `hbar * H / (2 * π) * log 2`. -/
theorem horizonBitEnergy_eq (hG : 0 < G) (hc : 0 < c) :
    horizonBitEnergy G hbar c H = hbar * H / (2 * π) * log 2 := by
  unfold horizonBitEnergy bitArea planckLengthSq
  field_simp
  ring

end HorizonBit
