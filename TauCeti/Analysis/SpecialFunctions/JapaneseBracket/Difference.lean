/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Differences of powers of the Japanese bracket

On a seminormed group `E`, write `⟨x⟩ = (1 + ‖x‖ ^ 2) ^ (1 / 2)` for the Japanese bracket.
For every real `s`, the difference of two values of `⟨·⟩ ^ s` is controlled by one power less of
the bracket at one of the two points:

`|⟨ξ⟩ ^ s - ⟨η⟩ ^ s| ≤ |s| 2 ^ (|s - 1| / 2) ⟨η⟩ ^ (s - 1) ⟨ξ - η⟩ ^ (|s - 1| + 1)`

(`TauCeti.abs_one_add_norm_sq_rpow_sub_le`). Both sides depend on `ξ` and `η` only through
`‖ξ‖`, `‖η‖` and `‖ξ - η‖ ≥ |‖ξ‖ - ‖η‖|`, so it suffices to prove the estimate on the real line.
There the derivative of `⟨t⟩ ^ s` has absolute value at most `|s| ⟨t⟩ ^ (s - 1)`, so by the mean
value theorem the difference is at most `|ξ - η|` times `|s| ⟨w⟩ ^ (s - 1)` for some `w` between
`η` and `ξ`. Peetre's inequality (`TauCeti.one_add_norm_add_sq_rpow_le_mul`) moves the weight from
`w` to `η` at the cost of `2 ^ (|s - 1| / 2) ⟨w - η⟩ ^ |s - 1|`, and
`|w - η| ≤ |ξ - η| ≤ ⟨ξ - η⟩`.

This is the symbol estimate behind the commutator of the Bessel potential `J^s` with
multiplication by a Schwartz function, which gains one derivative
(`TemperedDistribution.exists_smulLeftCLM_besselPotential_sub_eq_and_norm_le`).

## Main declarations

* `TauCeti.abs_one_add_norm_sq_rpow_sub_le`: the difference estimate.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 6 (commutators of `Λ^s` with multiplication operators).
-/

public section

namespace TauCeti

/-- The derivative of the bracket power `⟨x⟩ ^ s = (1 + x ^ 2) ^ (s / 2)` on the real line has norm
at most `|s| ⟨x⟩ ^ (s - 1)`. -/
private theorem norm_fderiv_one_add_norm_sq_rpow_le (s x : ℝ) :
    ‖fderiv ℝ (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) x‖ ≤ |s| * (1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) := by
  rw [(hasStrictFDerivAt_one_add_norm_sq_rpow (s / 2) x).hasFDerivAt.fderiv, norm_smul, norm_smul,
    innerSL_apply_norm, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs (2 * (s / 2)),
    show 2 * (s / 2) = s by ring]
  -- `‖x‖ ≤ ⟨x⟩`, and `⟨x⟩ ^ (s - 2) ⟨x⟩ = ⟨x⟩ ^ (s - 1)`.
  have hx : ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  calc (1 + ‖x‖ ^ 2) ^ (s / 2 - 1) * (|s| * ‖x‖)
      ≤ (1 + ‖x‖ ^ 2) ^ (s / 2 - 1) * (|s| * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ = |s| * ((1 + ‖x‖ ^ 2) ^ (s / 2 - 1) * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
    _ = |s| * (1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) := by
        rw [← Real.rpow_add (by positivity)]
        ring_nf

/-- The difference estimate on the real line, by the mean value theorem and Peetre's
inequality. -/
private theorem abs_one_add_norm_sq_rpow_sub_le_real (s ξ η : ℝ) :
    |(1 + ‖ξ‖ ^ 2) ^ (s / 2) - (1 + ‖η‖ ^ 2) ^ (s / 2)| ≤
      |s| * 2 ^ (|s - 1| / 2) * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) *
        (1 + ‖ξ - η‖ ^ 2) ^ ((|s - 1| + 1) / 2) := by
  set C := |s| * 2 ^ (|s - 1| / 2) * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) *
    (1 + ‖ξ - η‖ ^ 2) ^ (|s - 1| / 2)
  have hd : Differentiable ℝ fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (s / 2) :=
    fun x ↦ (hasStrictFDerivAt_one_add_norm_sq_rpow (s / 2) x).hasFDerivAt.differentiableAt
  -- On the segment from `η` to `ξ` the derivative is at most `C`, by Peetre's inequality at `η`.
  have hbound : ∀ w ∈ segment ℝ η ξ,
      ‖fderiv ℝ (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) w‖ ≤ C := by
    intro w hw
    have hP := one_add_norm_add_sq_rpow_le_mul (s - 1) η (w - η)
    rw [add_sub_cancel] at hP
    have hwη : (1 + ‖w - η‖ ^ 2) ^ (|s - 1| / 2) ≤ (1 + ‖ξ - η‖ ^ 2) ^ (|s - 1| / 2) := by
      gcongr
      exact norm_sub_le_of_mem_segment hw
    calc ‖fderiv ℝ (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) w‖
        ≤ |s| * (1 + ‖w‖ ^ 2) ^ ((s - 1) / 2) := norm_fderiv_one_add_norm_sq_rpow_le s w
      _ ≤ |s| * (2 ^ (|s - 1| / 2) * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) *
            (1 + ‖w - η‖ ^ 2) ^ (|s - 1| / 2)) := by gcongr
      _ ≤ |s| * (2 ^ (|s - 1| / 2) * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) *
            (1 + ‖ξ - η‖ ^ 2) ^ (|s - 1| / 2)) := by gcongr
      _ = C := by ring
  have hmv := (convex_segment η ξ).norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hd w) hbound
    (left_mem_segment ℝ η ξ) (right_mem_segment ℝ η ξ)
  rw [← Real.norm_eq_abs]
  -- Finally `‖ξ - η‖ ≤ ⟨ξ - η⟩`.
  have hξη : ‖ξ - η‖ ≤ (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  calc ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) - (1 + ‖η‖ ^ 2) ^ (s / 2)‖ ≤ C * ‖ξ - η‖ := hmv
    _ ≤ C * (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
        simp only [C, mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ - η‖ ^ 2)]
        ring_nf

/-- **Differences of bracket powers.** For every real `s`,

`|⟨ξ⟩ ^ s - ⟨η⟩ ^ s| ≤ |s| 2 ^ (|s - 1| / 2) ⟨η⟩ ^ (s - 1) ⟨ξ - η⟩ ^ (|s - 1| + 1)`,

where `⟨x⟩ ^ r = (1 + ‖x‖ ^ 2) ^ (r / 2)`. When `ξ - η` stays bounded, the difference is of the
order `s - 1` of the weight at `η`, one less than the weights themselves. -/
theorem abs_one_add_norm_sq_rpow_sub_le {E : Type*} [SeminormedAddCommGroup E] (s : ℝ)
    (ξ η : E) :
    |(1 + ‖ξ‖ ^ 2) ^ (s / 2) - (1 + ‖η‖ ^ 2) ^ (s / 2)| ≤
      |s| * 2 ^ (|s - 1| / 2) * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) *
        (1 + ‖ξ - η‖ ^ 2) ^ ((|s - 1| + 1) / 2) := by
  -- Apply the estimate on the real line to `‖ξ‖` and `‖η‖`, with `|‖ξ‖ - ‖η‖| ≤ ‖ξ - η‖`.
  have h := abs_one_add_norm_sq_rpow_sub_le_real s ‖ξ‖ ‖η‖
  simp only [norm_norm] at h
  refine h.trans ?_
  gcongr
  exact abs_norm_sub_norm_le ξ η

end TauCeti
