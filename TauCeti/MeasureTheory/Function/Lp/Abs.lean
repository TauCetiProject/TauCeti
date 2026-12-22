/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Absolute values of affine perturbations in `Lᵖ`

The map `t ↦ |1 + t g|` has first-order expansion `1 + t g` in every finite
`Lᵖ` seminorm when `g ∈ Lᵖ`. Pointwise the absolute value disappears for small `t`, and the
normalized remainder is dominated by `2 |g|`, so dominated convergence applies. This permits
squaring an affine perturbation to obtain a nonnegative density without changing its score.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {P : Measure X} {g : X → ℝ}

/-- Taking absolute values preserves the first-order affine expansion at the constant `1`
as `t → 0` in every finite `Lᵖ` seminorm. The direction need not be bounded. -/
theorem MemLp.tendsto_eLpNorm_abs_affine_remainder {p : ℝ≥0∞} (hg : MemLp g p P)
    (hp : p ≠ ∞) :
    Tendsto (fun t : ℝ ↦ eLpNorm
      (fun x ↦ t⁻¹ * (|1 + t * g x| - 1) - g x) p P) (𝓝[≠] 0) (𝓝 0) := by
  let R : ℝ → X → ℝ := fun t x ↦ t⁻¹ * (|1 + t * g x| - 1) - g x
  have hmeas (t : ℝ) : AEStronglyMeasurable (R t) P :=
    ((((hg.aestronglyMeasurable.const_mul t).const_add 1).norm.sub
      aestronglyMeasurable_const).const_mul t⁻¹).sub hg.aestronglyMeasurable
  have hbound (t : ℝ) (ht : t ≠ 0) (x : X) : ‖R t x‖ ≤ 2 * ‖g x‖ := by
    have ha : abs (|1 + t * g x| - 1) ≤ |t * g x| := by
      simpa using abs_abs_sub_abs_le_abs_sub (1 + t * g x) 1
    have hmul : |t⁻¹ * (|1 + t * g x| - 1)| ≤ |g x| := by
      rw [abs_mul]
      calc
        |t⁻¹| * abs (|1 + t * g x| - 1) ≤ |t⁻¹| * |t * g x| :=
          mul_le_mul_of_nonneg_left ha (abs_nonneg _)
        _ = |g x| := by rw [abs_mul, abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht),
          one_mul]
    have htri := norm_sub_le (t⁻¹ * (|1 + t * g x| - 1)) (g x)
    simp only [Real.norm_eq_abs] at htri ⊢
    dsimp [R]
    linarith
  have hlim (x : X) : Tendsto (fun t ↦ R t x) (𝓝[≠] 0) (𝓝 0) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < 1 + t * g x := by
      apply nhdsWithin_le_nhds
      have hc : Continuous (fun t : ℝ ↦ 1 + t * g x) := by fun_prop
      exact (hc.tendsto 0).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * g x))
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos, self_mem_nhdsWithin] with t hp (ht : t ≠ 0)
    dsimp [R]
    rw [abs_of_pos hp]
    field_simp
    ring
  simpa only [Pi.sub_def, sub_zero] using
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp (.of_forall hmeas) hg (C := 2)
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).mono fun t ht ↦
        ae_of_all P fun x ↦ by
          simpa only [Pi.zero_apply, sub_zero, ENNReal.coe_ofNat, ← ofReal_norm,
            ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
            ENNReal.ofReal_le_ofReal (hbound t ht x)) (ae_of_all P hlim)

end MeasureTheory
