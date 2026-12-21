/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.OrbitalDecay

/-!
# Decay of Bessel orbital averages

A power bound on a matrix coefficient gives decay of its absolute orbital integral in the
scaled Bessel length. The integral is controlled by the unit ball in the conjugated Bessel
subgroup, so the estimate can be used with a lower bound for a Bessel period at the base point.

## Main results

* `TauCeti.lintegral_le_mul_scaledBesselLength_rpow_neg`: for a base point below the scaling
  threshold, the orbital integral decays like the scaled Bessel length to the power `-a`.

## References

* [ShortProof]: the orbital decay step in `New.exists_isDecayMajorant_besselAverage`, in
  `grh/src/New/Spanning/Bessel/CutTailBound.lean` of [lsernau/grh-lean][short-proof]
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* https://github.com/TauCetiProject/TauCeti/pull/50762 (sqrt-of-2): the statement and proof are
  adapted from it.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {s : ℕ}

local notation "G" => unitaryGroupOf (gradedGram X s (1 : 𝕜))
local notation "R" => gradedBesselGroup X s (1 : 𝕜)

/-- An orbit integral of a kernel decaying with exponent `a + A` decays like the scaled
Bessel length to the power `-a`, provided the base point lies below the scaling threshold.
The constant uses the measure of the unit ball for the Bessel subgroup conjugated by `x`. -/
theorem lintegral_le_mul_scaledBesselLength_rpow_neg [MeasurableSpace R] [MeasurableMul R]
    (ν : Measure R) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (x y : G) {b : ℝ} (hx : besselLength x ≤ b ^ (6 * ((s + 1) / 2)))
    {f : G → ℝ≥0∞} {C : ℝ≥0} {a A : ℝ} (ha : 0 ≤ a)
    (hA : 2 * Module.finrank ℝ (Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) < A)
    (hf : ∀ g, f g ≤ (C : ℝ≥0∞) *
      ENNReal.ofReal (‖((g : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ ^
        (-(a + A)))) :
    ∫⁻ u : R, f (x⁻¹ * u.val * y) ∂ν ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal (scaledBesselLength y b ^ (-a))) *
      (ENNReal.ofReal (3 ^ Module.finrank ℝ (Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) * A /
        (A - 2 * Module.finrank ℝ (Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜))) *
        ν {u : R | ‖(((x⁻¹ * u.val * x : G) : GL (X ⊕ Fin s) 𝕜) :
          Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) - 1‖ ≤ 1}) := by
  obtain ⟨h, hh⟩ := (besselLength_le_iff x).mp hx
  let x' : G := h.val * x
  let ball (z : G) : Set R := {u | ‖(((z⁻¹ * u.val * z : G) : GL (X ⊕ Fin s) 𝕜) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) - 1‖ ≤ 1}
  -- Changing the representative of `x` just translates the orbit parameter.
  have horbit : (∫⁻ u : R, f (x'⁻¹ * u.val * y) ∂ν) = ∫⁻ u : R, f (x⁻¹ * u.val * y) ∂ν := by
    simpa [x', mul_assoc] using lintegral_mul_left_eq_self (μ := ν)
      (fun u : R ↦ f (x⁻¹ * u.val * y)) h⁻¹
  -- The change of representative conjugates the subgroup's ball parameter.
  have hball : ν (ball x') = ν (ball x) := by
    have he (u : R) : x'⁻¹ * u.val * x' = x⁻¹ * (h⁻¹ * u * h).val * x := by
      simp [x', mul_assoc]
    have hpre : ball x' = (fun u ↦ h⁻¹ * u) ⁻¹' ((fun u ↦ u * h) ⁻¹' ball x) := by
      ext u
      simp only [ball, Set.mem_preimage, Set.mem_ofPred_eq, he]
    rw [hpre, measure_preimage_mul, measure_preimage_mul_right]
  have hw : scaledBesselLength y b ≤
      max 1 (((R).rightCosetOpNorm y + 1) /
        (‖((x' : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ + 1)) := by
    rw [scaledBesselLength_def, besselLength_def]
    refine max_le_max le_rfl (div_le_div_of_nonneg_left ?_ (by positivity) hh)
    exact add_nonneg (((R).le_rightCosetOpNorm_iff).mpr fun _ ↦ norm_nonneg _) zero_le_one
  rw [← horbit, ← hball]
  refine ((R).lintegral_le_mul_rightCosetOpNorm_rpow_neg gradedGram_one_mem_unitary ν x' y ha hA
    hf).trans ?_
  refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl
  have hy : 1 ≤ scaledBesselLength y b := by
    rw [scaledBesselLength_eq_scaledRightCosetLength]
    exact (R).one_le_scaledRightCosetLength _ y
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hy) hw (neg_nonpos.mpr ha)

end TauCeti
