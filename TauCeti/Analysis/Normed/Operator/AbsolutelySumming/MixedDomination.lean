/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.WeakLpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixed domination implies a summing bound

Let `T : C(K, 𝕜) →L[𝕜] E`, where `K` is compact and `𝕜` is a nontrivially normed field. Suppose a
probability measure `μ` and a constant `C ≥ 0` give the mixed estimate
`‖T f‖ ≤ C (∫ x, ‖f x‖ ∂μ) ^ (1 / q) ‖f‖ ^ (1 - 1 / q)` for every continuous `f`.
Then the `ℓ^q` norm of any finite image family is at most `C` times the family's weak
`ℓ¹` norm. Thus mixed domination controls the `(q, 1)`-summing constant without increasing
the multiplier. This is the lower bound on the best possible domination multiplier in
Pisier's factorization theorem.

The exponent `q` can be any finite exponent at least one, including one. Neither the
range nor the domain needs a completeness assumption, and the compact space need not
be Hausdorff. The finite-family statement includes empty families.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 74–79.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

namespace ContinuousLinearMap

variable {K 𝕜 E ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

private theorem sum_norm_rpow_le_of_mixed_bound (T : C(K, 𝕜) →L[𝕜] E)
    (μ : Measure K) [IsProbabilityMeasure μ] {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hT : ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂μ) ^ (1 / q) * ‖g‖ ^ (1 - 1 / q))
    (f : ι → C(K, 𝕜)) :
    ∑ i, ‖T (f i)‖ ^ q ≤ (C * weakLpNorm (𝕜 := 𝕜) 1 f) ^ q := by
  classical
  let W := weakLpNorm (𝕜 := 𝕜) 1 f
  have hW : 0 ≤ W := apply_nonneg _ _
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hfi (i : ι) : ‖f i‖ ≤ W :=
    (ContinuousMap.norm_le _ hW).2 fun t ↦
      (PiLp.norm_apply_le (WithLp.toLp 1 (fun j ↦ f j t)) i).trans
        (ContinuousMap.norm_toLp_apply_le_weakLpNorm 1 f t)
  have hint (i : ι) : Integrable (fun t ↦ ‖f i t‖) μ :=
    (integrable_const ‖f i‖).mono' (f i).continuous.norm.aestronglyMeasurable
      (.of_forall fun t ↦ by simpa only [norm_norm] using (f i).norm_coe_le_norm t)
  have hsum : ∑ i, ∫ t, ‖f i t‖ ∂μ ≤ W := by
    rw [← integral_finsetSum _ fun i _ ↦ hint i]
    calc
      _ ≤ ∫ _ : K, W ∂μ := integral_mono
        (integrable_finsetSum _ fun i _ ↦ hint i) (integrable_const _) fun t ↦ by
          simpa only [PiLp.norm_eq_of_L1, Real.norm_eq_abs, abs_norm] using
            ContinuousMap.norm_toLp_apply_le_weakLpNorm 1 f t
      _ = W := by simp
  have hpow (i : ι) : ‖T (f i)‖ ^ q ≤ C ^ q * (∫ t, ‖f i t‖ ∂μ) * W ^ (q - 1) := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (hT (f i)) hq0.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hq0.ne', Real.rpow_one] at h
    have he : (1 - 1 / q) * q = q - 1 := by field_simp
    rw [he] at h
    exact h.trans (by gcongr; exact hfi i)
  calc
    _ ≤ ∑ i, C ^ q * (∫ t, ‖f i t‖ ∂μ) * W ^ (q - 1) :=
      Finset.sum_le_sum fun i _ ↦ hpow i
    _ = C ^ q * (∑ i, ∫ t, ‖f i t‖ ∂μ) * W ^ (q - 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ C ^ q * W * W ^ (q - 1) := by gcongr
    _ = (C * W) ^ q := by
      rw [Real.mul_rpow hC hW, mul_assoc, mul_comm W,
        ← Real.rpow_add_one' hW (by linarith : q - 1 + 1 ≠ 0)]
      congr 2
      ring

/-- A mixed domination estimate on `C(K, 𝕜)` by a probability measure implies the
`(q, 1)`-summing inequality with the same constant. This is the finite-tuple form,
valid for every finite index type and every finite exponent `1 ≤ q`. -/
theorem norm_toLp_le_mul_weakLpNorm_one_of_mixed_bound (T : C(K, 𝕜) →L[𝕜] E)
    (μ : Measure K) [IsProbabilityMeasure μ] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal))
    (f : ι → C(K, 𝕜)) :
    ‖WithLp.toLp q (fun i ↦ T (f i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) 1 f := by
  have hq1 : 1 ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).2 (Fact.out : 1 ≤ q)
  have hq0 : 0 < q.toReal := zero_lt_one.trans_le hq1
  rw [PiLp.norm_eq_sum hq0, one_div, Real.rpow_inv_le_iff_of_pos
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hq0]
  exact sum_norm_rpow_le_of_mixed_bound T μ hq1 hC hT f

end ContinuousLinearMap
