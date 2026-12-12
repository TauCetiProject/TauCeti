/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

# Boundary bits and the Bekenstein–Hawking entropy

A boundary that carries `N` independent bits has entropy `N · log 2`. If each bit occupies the
area `a² = 4 ℓ² log 2`, the area law `S = A / (4 ℓ²)` returns exactly that entropy, and
conversely the area law fixes the area of a bit.

## i. Overview

For a length `ℓ`, one bit has area `bitAreaOfLength ℓ = 4 ℓ² log 2`, and `N` bits have area
`N · bitAreaOfLength ℓ` and entropy `N · log 2`. The Bekenstein–Hawking entropy of an area `A` is
`A / (4 ℓ²)`. Then `S(N · bitAreaOfLength ℓ) = N · log 2`, and for `N ≥ 1` the entropy of `N`
units of area `a²` equals `N · log 2` if and only if `a² = bitAreaOfLength ℓ`.

## ii. Key results

- `HorizonBit.boundaryBitsEntropy_add` : entropy is additive in the number of bits.
- `HorizonBit.boundaryArea_pos` : `N ≥ 1` bits have positive area, for `ℓ ≠ 0`.
- `HorizonBit.bekensteinHawkingEntropy_boundaryArea` : `S(N · bitAreaOfLength ℓ) = N · log 2`.
- `HorizonBit.bekensteinHawkingEntropy_eq_iff` : the area law holds for `N` units of area `a²`
  if and only if `a² = bitAreaOfLength ℓ`.
-/

@[expose] public noncomputable section

namespace HorizonBit

open Real

/-- The area of one bit at length `ℓ`: `4 ℓ² log 2`. -/
def bitAreaOfLength (ℓ : ℝ) : ℝ := 4 * ℓ ^ 2 * log 2

theorem bitAreaOfLength_pos {ℓ : ℝ} (hℓ : ℓ ≠ 0) : 0 < bitAreaOfLength ℓ := by
  have := log_pos one_lt_two
  unfold bitAreaOfLength
  positivity

/-- The entropy of `N` independent bits: `N · log 2`. -/
def boundaryBitsEntropy (N : ℕ) : ℝ := N * log 2

theorem boundaryBitsEntropy_add (N₁ N₂ : ℕ) :
    boundaryBitsEntropy (N₁ + N₂) = boundaryBitsEntropy N₁ + boundaryBitsEntropy N₂ := by
  unfold boundaryBitsEntropy
  push_cast
  ring

theorem boundaryBitsEntropy_pos {N : ℕ} (hN : 1 ≤ N) : 0 < boundaryBitsEntropy N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold boundaryBitsEntropy
  exact mul_pos hN' (log_pos one_lt_two)

/-- The area of `N` bits at length `ℓ`: `N · (4 ℓ² log 2)`. -/
def boundaryArea (ℓ : ℝ) (N : ℕ) : ℝ := N * bitAreaOfLength ℓ

theorem boundaryArea_pos {ℓ : ℝ} (hℓ : ℓ ≠ 0) {N : ℕ} (hN : 1 ≤ N) : 0 < boundaryArea ℓ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold boundaryArea
  exact mul_pos hN' (bitAreaOfLength_pos hℓ)

/-- The Bekenstein–Hawking entropy of an area `A` at length `ℓ`: `A / (4 ℓ²)`. -/
def bekensteinHawkingEntropy (A ℓ : ℝ) : ℝ := A / (4 * ℓ ^ 2)

/-- The area law on the area of `N` bits returns `N · log 2`. -/
theorem bekensteinHawkingEntropy_boundaryArea {ℓ : ℝ} (hℓ : ℓ ≠ 0) (N : ℕ) :
    bekensteinHawkingEntropy (boundaryArea ℓ N) ℓ = boundaryBitsEntropy N := by
  unfold bekensteinHawkingEntropy boundaryArea bitAreaOfLength boundaryBitsEntropy
  field_simp

/-- The area law holds for `N ≥ 1` units of area `a²` if and only if `a²` is the area of one
bit. -/
theorem bekensteinHawkingEntropy_eq_iff {ℓ a : ℝ} (hℓ : ℓ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    bekensteinHawkingEntropy (N * a ^ 2) ℓ = boundaryBitsEntropy N ↔
      a ^ 2 = bitAreaOfLength ℓ := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  have h4 : 4 * ℓ ^ 2 ≠ 0 := by positivity
  unfold bekensteinHawkingEntropy boundaryBitsEntropy bitAreaOfLength
  rw [div_eq_iff h4]
  constructor
  · intro h
    apply mul_left_cancel₀ hN'
    linarith
  · intro h
    rw [h]
    ring

end HorizonBit
