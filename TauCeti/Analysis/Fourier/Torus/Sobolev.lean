/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fourier.Torus.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The isotropic Sobolev multiplier on the torus

The isotropic Sobolev space `Hˢ(𝕋ᵈ)` with the squared norm `∑ₖ (1 + |k|²)ˢ |f̂(k)|²` is isometric
to `L²(𝕋ᵈ)` by the inverse multiplier. Its embedding into `L²(𝕋ᵈ)` is realised on `L²` as the
Fourier multiplier with the symbol `(1 + |k|²) ^ (-s/2)`.

## Main definitions

* `TauCeti.UnitAddTorus.sobolevWeight`: the symbol `(1 + ∑ⱼ kⱼ²) ^ (-s/2)`.
* `TauCeti.UnitAddTorus.sobolevMultiplier`: the Fourier multiplier with symbol `sobolevWeight d s`.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.UnitAddTorus

/-- The isotropic Sobolev symbol `(1 + |k|²) ^ (-s/2)`. -/
def sobolevWeight (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : ℝ :=
  (1 + ∑ j, ((k j : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2))

/-- The value of the isotropic Sobolev symbol at `k` is `(1 + ∑ⱼ kⱼ²) ^ (-s/2)`. -/
theorem sobolevWeight_def (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    sobolevWeight d s k = (1 + ∑ j, ((k j : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) := by
  rw [sobolevWeight]

/-- The isotropic Sobolev symbol is nonnegative. -/
theorem sobolevWeight_nonneg (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : 0 ≤ sobolevWeight d s k :=
  Real.rpow_nonneg (by positivity) _

/-- The isotropic Sobolev symbol is bounded by `1`, so that it defines a bounded multiplier. -/
theorem abs_sobolevWeight_le_one (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    |sobolevWeight d s k| ≤ 1 := by
  unfold sobolevWeight
  have h1 : (1 : ℝ) ≤ 1 + ∑ j, ((k j : ℤ) : ℝ) ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by
    have : (0 : ℝ) ≤ (s : ℝ) := s.val_nonneg
    linarith)

/-- The norm of the entry of the Sobolev symbol at `k` is `sobolevWeight d s k`. -/
theorem nnnorm_sobolevSymbol (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    (‖boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s) k‖₊ : ℝ) =
      sobolevWeight d s k := by
  rw [coe_nnNorm, norm_boundedSymbol, abs_of_nonneg (sobolevWeight_nonneg d s k)]

/-- The isotropic Sobolev symbol decreases in `∑ⱼ kⱼ²`. -/
theorem sobolevWeight_le_sobolevWeight {d : ℕ} (s : ℝ≥0) {k l : Fin d → ℤ}
    (h : ∑ j, ((k j : ℤ) : ℝ) ^ 2 ≤ ∑ j, ((l j : ℤ) : ℝ) ^ 2) :
    sobolevWeight d s l ≤ sobolevWeight d s k :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
    (neg_nonpos.mpr (by positivity))

/-- The embedding of the isotropic Sobolev space `Hˢ(𝕋ᵈ)` into `L²(𝕋ᵈ)`, realised on `L²` as the
multiplier with symbol `sobolevWeight d s`. -/
def sobolevMultiplier (d : ℕ) (s : ℝ≥0) :=
  fourierMultiplier (boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s))

/-- `sobolevMultiplier d s` is the Fourier multiplier with symbol `sobolevWeight d s`. -/
theorem sobolevMultiplier_def (d : ℕ) (s : ℝ≥0) :
    sobolevMultiplier d s =
      fourierMultiplier (boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s)) := by
  rw [sobolevMultiplier]

end TauCeti.UnitAddTorus
