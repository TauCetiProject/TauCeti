/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Cauchy sequences controlled by a product estimate

If `xₙ` and `yₙ` are Cauchy sequences in seminormed groups, a sequence `zₙ` whose differences obey
the estimate `‖zₘ - zₙ‖ ≤ C (‖xₘ - xₙ‖ ‖yₘ‖ + ‖xₙ‖ ‖yₘ - yₙ‖)` of a product `zₙ = xₙ yₙ` is again
Cauchy (`CauchySeq.of_norm_sub_le_mul_add_mul`). This applies to a bilinear expression in `xₙ` and
`yₙ` that is only known to be bounded on a subspace where the sequences live, such as a product of
approximating Schwartz functions in a Sobolev space, before any continuous bilinear map on the
completion is available.
-/

public section

open Filter Topology

variable {X Y Z : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [SeminormedAddCommGroup Z]

/-- **Cauchy sequences controlled by a product estimate.** If `xₙ` and `yₙ` are Cauchy sequences
and `‖zₘ - zₙ‖ ≤ C (‖xₘ - xₙ‖ ‖yₘ‖ + ‖xₙ‖ ‖yₘ - yₙ‖)` for all `m` and `n`, then `zₙ` is a Cauchy
sequence. -/
theorem CauchySeq.of_norm_sub_le_mul_add_mul {x : ℕ → X} {y : ℕ → Y} {z : ℕ → Z}
    (hx : CauchySeq x) (hy : CauchySeq y) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ m n, ‖z m - z n‖ ≤ C * (‖x m - x n‖ * ‖y m‖ + ‖x n‖ * ‖y m - y n‖)) :
    CauchySeq z := by
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.1 hx.isBounded_range
  obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.1 hy.isBounded_range
  obtain ⟨bx, hbx₀, hbx, hbx'⟩ := cauchySeq_iff_le_tendsto_0.1 hx
  obtain ⟨by', hby₀, hby, hby'⟩ := cauchySeq_iff_le_tendsto_0.1 hy
  have hMx₀ : 0 ≤ Mx := (norm_nonneg _).trans (hMx _ ⟨0, rfl⟩)
  refine cauchySeq_iff_le_tendsto_0.2 ⟨fun N ↦ C * (bx N * My + Mx * by' N),
    fun N ↦ ?_, fun m n N hm hn ↦ ?_, ?_⟩
  · have hMy₀ : 0 ≤ My := (norm_nonneg _).trans (hMy _ ⟨0, rfl⟩)
    have := hbx₀ N
    have := hby₀ N
    positivity
  · rw [dist_eq_norm]
    refine (hz m n).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
    · exact mul_le_mul (by simpa [dist_eq_norm] using hbx m n N hm hn) (hMy _ ⟨m, rfl⟩)
        (norm_nonneg _) (hbx₀ N)
    · exact mul_le_mul (hMx _ ⟨n, rfl⟩) (by simpa [dist_eq_norm] using hby m n N hm hn)
        (norm_nonneg _) hMx₀
  · simpa using ((hbx'.mul_const My).add (hby'.const_mul Mx)).const_mul C
