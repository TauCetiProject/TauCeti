/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Sobolev
public import TauCeti.Analysis.Normed.Operator.SNumbers.Entropy.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Fourier.Torus.ApproximationNumber
import TauCeti.Analysis.Normed.Operator.SNumbers.Entropy.Carl
import TauCeti.Analysis.Normed.Operator.SNumbers.Entropy.Hilbert

/-!
# Entropy numbers of the isotropic Sobolev embedding on the torus

The radius needed to cover the image of the Sobolev unit ball in `L²(𝕋ᵈ)` by `2ⁿ` balls has
order `n ^ (-s/d)`. The upper estimate follows from Carl's inequality over the complex numbers.
The reverse estimate uses the Hilbert space comparison `aₙ ≤ 2 eₙ`. Both arguments include
the identity operator at `s = 0`.

This extends the univariate order in Dung, Temlyakov and Ullrich, *Hyperbolic Cross
Approximation* (2018), (6.2.1), p. 99, to the isotropic multiplier in positive dimension.
-/

public section

open Asymptotics Filter
open scoped NNReal

namespace TauCeti.UnitAddTorus

/-- The dyadic entropy numbers of the embedding of `Hˢ(𝕋ᵈ)` into `L²(𝕋ᵈ)` are bounded above
and below by positive multiples of `n ^ (-s/d)` for every positive index. -/
theorem entropyNumber_sobolevMultiplier {d : ℕ} (hd : 1 ≤ d) (s : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-((s : ℝ) / d)) ≤ ((sobolevMultiplier d s).entropyNumber n : ℝ) ∧
        ((sobolevMultiplier d s).entropyNumber n : ℝ) ≤ C * (n : ℝ) ^ (-((s : ℝ) / d)) := by
  let T := sobolevMultiplier d s
  let r := (s : ℝ) / d
  have hK : (fun n ↦ (T.kolmogorovNumber n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-r) := by
    refine .of_bound ((3 : ℝ) ^ (s : ℝ)) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg NNReal.zero_le_coe, Real.norm_of_nonneg (by positivity)]
    exact (NNReal.coe_le_coe.mpr (T.kolmogorovNumber_le_singularValue n)).trans
      (singularValue_sobolevMultiplier_le s hn)
  -- Shift to positive indices so the comparison function never vanishes.
  have he := ContinuousLinearMap.isBigO_entropyNumber_of_isBigO_kolmogorovNumber hK
  obtain ⟨C, hC⟩ := (isBigO_nat_atTop_iff fun n hn ↦
    absurd hn (Real.rpow_pos_of_pos (by positivity) _).ne').1
      (he.comp_tendsto (tendsto_add_atTop_nat 1))
  let A := (1 + (d : ℝ)) ^ (-((s : ℝ) / 2))
  refine ⟨A * 2 ^ (-r) / 2, max C 1, by positivity, by positivity, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hshift : (2 * (n : ℝ)) ^ (-r) ≤ ((n : ℝ) + 1) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (by positivity))
    have hcomp : (T.singularValue n : ℝ) ≤ 2 * (T.entropyNumber n : ℝ) := by
      exact_mod_cast T.singularValue_le_two_mul_entropyNumber n
    calc
      A * 2 ^ (-r) / 2 * (n : ℝ) ^ (-r) = A * (2 * (n : ℝ)) ^ (-r) / 2 := by
        rw [Real.mul_rpow zero_le_two (by positivity)]
        ring
      _ ≤ A * ((n : ℝ) + 1) ^ (-r) / 2 := by
        gcongr
      _ ≤ (T.entropyNumber n : ℝ) := (div_le_iff₀' two_pos).2
        ((le_singularValue_sobolevMultiplier hd s n).trans hcomp)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := hC m
    simp only [Function.comp_apply, Real.norm_of_nonneg NNReal.zero_le_coe,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end TauCeti.UnitAddTorus
