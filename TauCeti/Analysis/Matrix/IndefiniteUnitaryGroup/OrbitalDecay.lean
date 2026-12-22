/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CosetNorm
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall

/-!
# Decay of orbital averages on matrix isometry groups

A power-decaying kernel retains power decay after averaging over a subgroup `H`. The decay is
measured by the infimum of operator norms over the right coset `H y`, relative to the norm of the
base point `x`, and the normalization is the measure of a unit ball in the subgroup conjugated by
`x`.

## Main results

* `Subgroup.lintegral_le_mul_rightCosetOpNorm_rpow_neg`: the orbital integral of a kernel
  decaying with exponent `a + A` is bounded by the clipped coset-norm ratio to the power `-a`
  times the conjugated unit-ball volume.

## References

* [ShortProof]: the orbital decay step in `New.exists_isDecayMajorant_besselAverage`, in
  `grh/src/New/Spanning/Bessel/CutTailBound.lean` of [lsernau/grh-lean][short-proof]
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* https://github.com/TauCetiProject/TauCeti/pull/50762 (sqrt-of-2): the statement and proof are
  adapted from it.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Subgroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  {J : Matrix n n 𝕜} (H : Subgroup (Matrix.unitaryGroupOf J))

/-- The absolute orbital average of a kernel decaying with exponent `a + A` decays with
exponent `a` in the right coset norm plus one, relative to the norm of the base point `x`
plus one. The ratio is clipped below at `1`. The remaining exponent `A` is spent on the
orbital integral. No measurability of `f` is needed for this lower-integral bound. -/
theorem lintegral_le_mul_rightCosetOpNorm_rpow_neg (hJ : J ∈ unitary (Matrix n n 𝕜))
    [MeasurableSpace H] [MeasurableMul H] (ν : Measure H) [ν.IsMulRightInvariant]
    (x y : Matrix.unitaryGroupOf J) {f : Matrix.unitaryGroupOf J → ℝ≥0∞}
    {C : ℝ≥0} {a A : ℝ} (ha : 0 ≤ a) (hA : 2 * Module.finrank ℝ (Matrix n n 𝕜) < A)
    (hf : ∀ g, f g ≤ (C : ℝ≥0∞) * ENNReal.ofReal (‖((g : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-(a + A)))) :
    ∫⁻ s : H, f (x⁻¹ * s.val * y) ∂ν ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal
        ((max 1 ((H.rightCosetOpNorm y + 1) / (‖((x : GL n 𝕜) : Matrix n n 𝕜)‖ + 1))) ^ (-a))) *
      (ENNReal.ofReal (3 ^ Module.finrank ℝ (Matrix n n 𝕜) * A /
        (A - 2 * Module.finrank ℝ (Matrix n n 𝕜))) *
        ν {s : H | ‖(((x⁻¹ * s.val * x : Matrix.unitaryGroupOf J) : GL n 𝕜) :
          Matrix n n 𝕜) - 1‖ ≤ 1}) := by
  cases isEmpty_or_nonempty n
  · have hA₀ : 0 < A := lt_of_le_of_lt (by positivity) hA
    have hexp : -(a + A) ≠ 0 := neg_ne_zero.mpr (add_pos_of_nonneg_of_pos ha hA₀).ne'
    have hf₀ (g : Matrix.unitaryGroupOf J) : f g = 0 := by
      simpa only [Subsingleton.elim ((g : GL n 𝕜) : Matrix n n 𝕜) 0, norm_zero,
        Real.zero_rpow hexp, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero] using hf g
    simp [hf₀]
  let j := (MulAut.conj x⁻¹).toMonoidHom.comp H.subtype
  let N (g : Matrix.unitaryGroupOf J) := ‖((g : GL n 𝕜) : Matrix n n 𝕜)‖
  let w := max 1 ((H.rightCosetOpNorm y + 1) / (N x + 1))
  have he (s : H) : j s * (x⁻¹ * y) = x⁻¹ * s.val * y := by
    simp [j, mul_assoc]
  have hN (g : Matrix.unitaryGroupOf J) : 1 ≤ N g :=
    Matrix.one_le_norm_val_of_mem_unitaryGroupOf hJ g.property
  have hw (s : H) : w ≤ N (x⁻¹ * s.val * y) := by
    refine max_le (hN _) ((div_le_iff₀ (by dsimp [N]; positivity)).mpr ?_)
    have hmul : N (x * (x⁻¹ * s.val * y)) ≤ N x * N (x⁻¹ * s.val * y) := norm_mul_le _ _
    simp only [mul_assoc, mul_inv_cancel_left] at hmul
    calc
      H.rightCosetOpNorm y + 1 ≤ N (s.val * y) + 1 := add_le_add (H.rightCosetOpNorm_le y s) le_rfl
      _ ≤ N x * N (x⁻¹ * s.val * y) + N (x⁻¹ * s.val * y) :=
        add_le_add (by simpa only [mul_assoc] using hmul) (hN _)
      _ = N (x⁻¹ * s.val * y) * (N x + 1) := by ring
  have hpoint (s : H) : f (x⁻¹ * s.val * y) ≤ (C * ENNReal.ofReal (w ^ (-a))) *
      ENNReal.ofReal (N (x⁻¹ * s.val * y) ^ (-A)) := by
    refine (hf _).trans ?_
    have hs : 0 < N (x⁻¹ * s.val * y) := zero_lt_one.trans_le (hN _)
    have hw₀ : 0 < w := zero_lt_one.trans_le (le_max_left _ _)
    have hpow := Real.rpow_le_rpow_of_nonpos hw₀ (hw s) (neg_nonpos.mpr ha)
    calc
      _ = ((C : ℝ≥0∞) * ENNReal.ofReal (N (x⁻¹ * s.val * y) ^ (-a))) *
          ENNReal.ofReal (N (x⁻¹ * s.val * y) ^ (-A)) := by
        rw [neg_add, Real.rpow_add hs, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← mul_assoc]
      _ ≤ _ := by gcongr
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul']
  · have h := Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant
      ν hJ j (x⁻¹ * y) hA
    gcongr
    simpa [he, j, N, mul_assoc] using h
  · finiteness

end Subgroup
