/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounds on `Lᵖ` norms over a finite sum of measures

Let `0 < p < ∞` and let `μ ≤ ∑ᵢ νᵢ` for a finite family of measures `νᵢ`, for instance the
restrictions of `μ` to finitely many sets that cover the space, such as the cells of a mesh. This
file turns bounds on the norms of `f ∈ Lᵖ(μ)` over the `νᵢ` into a bound on `‖f‖`. If `μ = ∑ᵢ νᵢ`,
the `p`-th power of `‖f‖` is the sum of the corresponding powers
(`MeasureTheory.Lp.norm_rpow_eq_sum_of_ae_eq`).

## Main results

* `MeasureTheory.Lp.norm_le_mul_of_norm_le_mul_of_sum_rpow_le`: if `f` has norm at most `C bᵢ` over
  each `νᵢ` and `∑ᵢ bᵢ ^ p ≤ B ^ p`, then `‖f‖ ≤ C B`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- Let `0 < p < ∞`, let `μ ≤ ∑ᵢ νᵢ` for finitely many measures `νᵢ` and let `C, B ≥ 0`. If
`gᵢ ∈ Lᵖ(νᵢ)` agrees with `f ∈ Lᵖ(μ)` almost everywhere with respect to `νᵢ` and `‖gᵢ‖ ≤ C bᵢ` for
every `i`, and `∑ᵢ bᵢ ^ p ≤ B ^ p`, then `‖f‖ ≤ C B`. -/
theorem norm_le_mul_of_norm_le_mul_of_sum_rpow_le {α ι F : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup F] {μ : Measure α} {ν : ι → Measure α} {p : ℝ≥0∞}
    (hμ : μ ≤ Measure.sum ν) (hp₀ : p ≠ 0) (hp : p ≠ ∞) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    {b : ι → ℝ} (f : Lp F p μ) (g : ∀ i, Lp F p (ν i)) (hg : ∀ i, g i =ᵐ[ν i] f)
    (hgb : ∀ i, ‖g i‖ ≤ C * b i) (hbB : ∑ i, b i ^ p.toReal ≤ B ^ p.toReal) :
    ‖f‖ ≤ C * B := by
  have hpos := ENNReal.toReal_pos hp₀ hp
  -- `norm_nonneg` is not available for `p < 1`, where `Lᵖ` is not a normed group.
  have hn {μ : Measure α} (h : Lp F p μ) : 0 ≤ ‖h‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_nonneg
  have hnorm {μ : Measure α} (h : Lp F p μ) :
      ENNReal.ofReal (‖h‖ ^ p.toReal) = ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ := by
    rw [← Lp.eNorm_rpow_eq_lintegral hp₀ hp, Lp.eNorm_def, ← ENNReal.ofReal_rpow_of_nonneg (hn h)
      hpos.le, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top h)]
  have hsum : ‖f‖ ^ p.toReal ≤ ∑ i, ‖g i‖ ^ p.toReal := by
    have hg₀ (i : ι) : 0 ≤ ‖g i‖ ^ p.toReal := Real.rpow_nonneg (hn _) _
    rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hg₀ i),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg₀ i, hnorm]
    refine (lintegral_mono' hμ le_rfl).trans_eq ?_
    rw [lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hnorm]
    exact lintegral_congr_ae ((hg i).symm.fun_comp fun y ↦ ‖y‖ₑ ^ p.toReal)
  rw [← Real.rpow_le_rpow_iff (hn f) (mul_nonneg hC hB) hpos]
  refine hsum.trans ?_
  obtain rfl | hC₀ := hC.eq_or_lt
  · have h (i : ι) : ‖g i‖ = 0 := le_antisymm ((hgb i).trans_eq (zero_mul _)) (hn _)
    simp [h, Real.zero_rpow hpos.ne']
  have hb (i : ι) : 0 ≤ b i := nonneg_of_mul_nonneg_right ((hn _).trans (hgb i)) hC₀
  calc ∑ i, ‖g i‖ ^ p.toReal ≤ ∑ i, (C * b i) ^ p.toReal :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hn _) (hgb i) hpos.le
    _ = C ^ p.toReal * ∑ i, b i ^ p.toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow hC (hb i)
    _ ≤ (C * B) ^ p.toReal := by
        rw [Real.mul_rpow hC hB]
        gcongr

end MeasureTheory.Lp
