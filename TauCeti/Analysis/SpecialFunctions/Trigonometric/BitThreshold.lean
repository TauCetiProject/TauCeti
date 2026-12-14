/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# Dimensional bit-gate availability

Defines the available boundary-bit count `bitsAvailable d cm = ((d : ℝ) - 3) * cm + 1`
over a dimensional mass invariant `cm`, shows collapse to `1` at `cm = 0`, proves the
threshold equivalence `1 ≤ bitsAvailable d cm ↔ 0 ≤ cm` for `4 ≤ d`, and establishes
monotonicity in dimension and positivity.

## Main results

* `TauCeti.TightBinding.bitsAvailable`: `((d : ℝ) - 3) * cm + 1`.
* `TauCeti.TightBinding.bitsAvailable_eq_one_of_cm_zero`: collapse to `1` at `cm = 0`.
* `TauCeti.TightBinding.one_le_bitsAvailable_iff`: `1 ≤ bitsAvailable d cm ↔ 0 ≤ cm` for `4 ≤ d`.
* `TauCeti.TightBinding.one_le_bitsAvailable`: `1 ≤ bitsAvailable d cm` for `4 ≤ d`, `0 ≤ cm`.
* `TauCeti.TightBinding.bitsAvailable_mono_dimension`: monotonicity in `d` for `0 ≤ cm`.
* `TauCeti.TightBinding.bitsAvailable_pos`: positivity for `4 ≤ d`, `0 ≤ cm`.
-/

@[expose] public section

namespace TauCeti.TightBinding

/-! ## Bit availability gate -/

/-- Bits available at dimension `d` over the dimensional mass invariant `cm`:
`((d : ℝ) - 3) * cm + 1`. -/
noncomputable def bitsAvailable (d : ℕ) (cm : ℝ) : ℝ := ((d : ℝ) - 3) * cm + 1

/-- When the mass invariant vanishes, the available bits collapse to `1`. -/
lemma bitsAvailable_eq_one_of_cm_zero (d : ℕ) : bitsAvailable d 0 = 1 := by
  unfold bitsAvailable
  ring

/-- Threshold gate at `d ≥ 4`: reaching at least one bit is equivalent to
nonnegativity of the mass invariant. -/
lemma one_le_bitsAvailable_iff {d : ℕ} {cm : ℝ} (hd : 4 ≤ d) :
    1 ≤ bitsAvailable d cm ↔ 0 ≤ cm := by
  unfold bitsAvailable
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : (0 : ℝ) < (d : ℝ) - 3 := by linarith
  constructor
  · intro h
    have hnn : (0 : ℝ) ≤ ((d : ℝ) - 3) * cm := by linarith
    exact nonneg_of_mul_nonneg_right hnn hm
  · intro h
    have hnn : (0 : ℝ) ≤ ((d : ℝ) - 3) * cm := mul_nonneg hm.le h
    linarith

/-- At `d ≥ 4` with nonnegative mass invariant, at least one bit is available. -/
lemma one_le_bitsAvailable {d : ℕ} {cm : ℝ} (hd : 4 ≤ d) (hcm : 0 ≤ cm) :
    1 ≤ bitsAvailable d cm :=
  (one_le_bitsAvailable_iff hd).mpr hcm

/-- Monotonicity in the dimension at fixed nonnegative mass invariant. -/
lemma bitsAvailable_mono_dimension {d₁ d₂ : ℕ} {cm : ℝ} (hcm : 0 ≤ cm)
    (h : d₁ ≤ d₂) : bitsAvailable d₁ cm ≤ bitsAvailable d₂ cm := by
  unfold bitsAvailable
  have hcast : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h
  have hmul : ((d₁ : ℝ) - 3) * cm ≤ ((d₂ : ℝ) - 3) * cm :=
    mul_le_mul_of_nonneg_right (by linarith) hcm
  linarith

/-- Positivity of the available bits at `d ≥ 4` with nonnegative mass invariant. -/
lemma bitsAvailable_pos {d : ℕ} {cm : ℝ} (hd : 4 ≤ d) (hcm : 0 ≤ cm) :
    0 < bitsAvailable d cm :=
  lt_of_lt_of_le zero_lt_one (one_le_bitsAvailable hd hcm)

end TauCeti.TightBinding
