/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.NormSq

/-!
# Nonnegative real translates on a closed sector

On the closed sector `|arg z| ≤ π - δ`, translating `z` by a nonnegative real number `t` cannot
bring it closer to `0` than `sin (min δ (π / 2)) * ‖z‖`. The constant is `1` when the sector lies
in the closed right half-plane, where translation to the right does not decrease the norm, and
`sin δ` otherwise, since the distance from `z` to the real axis is at least `sin δ * ‖z‖`.
Bounds of this kind control `β / (β + j)` uniformly in `j : ℕ` for large `β` in the sector, as in
confluence limits of hypergeometric functions in a lower parameter.

## Main results

* `Complex.sin_min_mul_norm_le_norm_add_ofReal_of_abs_arg_le`: on `|arg z| ≤ π - δ` with
  `-π / 2 ≤ δ`, `sin (min δ (π / 2)) * ‖z‖ ≤ ‖z + t‖` for every `t ≥ 0`.

The lemma is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Confluence.lean` (`mul_norm_le_norm_add_natCast_of_arg`).
-/

public section

open Real

namespace Complex

/-- On the closed sector `|arg z| ≤ π - δ` with `-π / 2 ≤ δ`, every translate of `z` by a
nonnegative real `t` satisfies `sin (min δ (π / 2)) * ‖z‖ ≤ ‖z + t‖`. The constant is `1` when
`π / 2 ≤ δ` and `sin δ` otherwise; it is positive exactly when `0 < δ`. -/
theorem sin_min_mul_norm_le_norm_add_ofReal_of_abs_arg_le {z : ℂ} {δ t : ℝ}
    (hδ : -(π / 2) ≤ δ) (hs : |arg z| ≤ π - δ) (ht : 0 ≤ t) :
    Real.sin (min δ (π / 2)) * ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  rcases le_or_gt 0 z.re with hre | hre
  · -- For `0 ≤ Re z`, adding `t` does not decrease the norm.
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sin_le_one _)).trans ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_ofReal_sq]
    nlinarith [mul_nonneg ht hre]
  · -- Otherwise `π / 2 < |arg z| ≤ π - δ`, and `‖z‖ sin δ ≤ |Im z| ≤ ‖z + t‖`.
    have harg : π / 2 < |arg z| := lt_of_not_ge fun h => hre.not_ge (abs_arg_le_pi_div_two_iff.1 h)
    rw [min_eq_left (by linarith)]
    have hsin : Real.sin δ ≤ |Real.sin (arg z)| := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two hδ
        (by linarith) (by linarith : δ ≤ π - |arg z|)
      rw [Real.sin_pi_sub] at hmono
      rwa [Real.abs_sin_eq_sin_abs_of_abs_le_pi (abs_arg_le_pi z)]
    calc Real.sin δ * ‖z‖ ≤ |Real.sin (arg z)| * ‖z‖ := by gcongr
      _ = |z.im| := by rw [← norm_mul_sin_arg, abs_mul, abs_norm, mul_comm]
      _ ≤ ‖z + (t : ℂ)‖ := by simpa using abs_im_le_norm (z + t)

end Complex
