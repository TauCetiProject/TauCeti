/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Product
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Cotype and mask inequalities from biorthogonal tests

For coordinates with biorthogonal tests, the optimal constants defined by ratios give
multiplicative bounds on every tuple. Biorthogonality recovers the coefficients when the
denominator vanishes. For double sums the products of the tests do the same for arrays.

Both inequalities compare the `Lˢ` seminorms of two coefficient sums with the same coefficients. A
finite family is a coefficient sum for the counting measure, whose coordinates are the indicators of
points, and a mask changes the coordinates `zᵢ z'ⱼ` of a double sum into `zᵢ z'ⱼ aᵢⱼ`. The
inequalities are also stated in this form, in which they interpolate.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ν : Measure 𝕜} {n : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)]
  {β : Fin n → (Fin n → 𝕜) → 𝕜}

/-- The fixed-length cotype inequality needs no separate finiteness hypothesis when the
coordinates have biorthogonal tests. A zero random norm then forces every coefficient to vanish. -/
theorem ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt {q : ℝ≥0∞}
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β s (Measure.pi fun _ ↦ ν))
    (x : Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s n * lawNorm ν s x := by
  rcases eq_or_ne (lawNorm ν s x) 0 with h0 | h0
  · rw [lawNorm_def] at h0
    have hx : ‖WithLp.toLp q x‖ = 0 :=
      PiLp.norm_eq_zero_iff.mpr (by simp [h.eq_zero_of_eLpNorm_sum_smul_eq_zero h0])
    simp [hx]
  · refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ?_)).1 (div_le_cotypeAt x)
    rw [lawNorm_def]
    exact (memLp_sum_smul_const h.memLp_left x).eLpNorm_ne_top

omit [MeasurableSpace 𝕜] in
/-- A finite family is the coefficient sum of the indicators of points for the counting measure. -/
private theorem eLpNorm_count_sum_ite_smul {q : ℝ≥0∞} [Fact (1 ≤ q)] (x : Fin n → E) :
    eLpNorm (fun j : Fin n ↦ ∑ i, (if j = i then (1 : 𝕜) else 0) • x i) q Measure.count =
      ENNReal.ofReal ‖WithLp.toLp q x‖ := by
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    eLpNorm_count_eq_enorm_toLp, ofReal_norm]

/-- The fixed-length cotype inequality as an estimate between two coefficient sums with the same
coefficients. The coordinates of the first are the indicators of points for the counting measure. -/
theorem eLpNorm_sum_ite_smul_le_cotypeAt_mul_of_biorthogonalAt {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β s (Measure.pi fun _ ↦ ν))
    (x : Fin n → E) :
    eLpNorm (fun j : Fin n ↦ ∑ i, (if j = i then (1 : 𝕜) else 0) • x i) q Measure.count ≤
      cotypeAt E ν q s n *
        eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ ↦ ν) := by
  rw [eLpNorm_count_sum_ite_smul, ← lawNorm_def]
  exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h x

omit [Fact (1 ≤ s)] in
/-- To bound the fixed-length cotype constant it suffices to compare the coefficient sums of
`eLpNorm_sum_ite_smul_le_cotypeAt_mul_of_biorthogonalAt`. -/
theorem cotypeAt_le_of_forall_eLpNorm_sum_ite_smul_le {q A : ℝ≥0∞} [Fact (1 ≤ q)]
    (hA : ∀ x : Fin n → E,
      eLpNorm (fun j : Fin n ↦ ∑ i, (if j = i then (1 : 𝕜) else 0) • x i) q Measure.count ≤
        A * eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ ↦ ν)) :
    cotypeAt E ν q s n ≤ A := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  rw [← eLpNorm_count_sum_ite_smul (𝕜 := 𝕜), lawNorm_def]
  exact hA x

/-- Biorthogonal tests for the coordinates suffice for the mask inequality, without symmetry
or a restriction on the moduli of the coordinates. -/
theorem doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt
    [SFinite (Measure.pi fun _ : Fin n ↦ ν)]
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β s (Measure.pi fun _ ↦ ν))
    {M : Mask} {a : Fin n × Fin n → 𝕜} (ha : M.Allowed a) (x : Fin n × Fin n → E) :
    doubleNorm ν s (a • x) ≤ maskConst E M ν s * doubleNorm ν s x := by
  rcases eq_or_ne (doubleNorm ν s x) 0 with h0 | h0
  · rw [doubleNorm_eq_eLpNorm_sum] at h0
    simp [(h.prod h).eq_zero_of_eLpNorm_sum_smul_eq_zero h0]
  · refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ?_)).1 (div_le_maskConst x ha)
    rw [doubleNorm_eq_eLpNorm_sum]
    exact (memLp_sum_smul_const (h.prod h).memLp_left x).eLpNorm_ne_top

/-- The mask inequality as an estimate between two coefficient sums with the same coefficients. The
mask multiplies the coordinates. -/
theorem eLpNorm_sum_mul_smul_le_maskConst_mul_of_biorthogonalAt
    [SFinite (Measure.pi fun _ : Fin n ↦ ν)]
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β s (Measure.pi fun _ ↦ ν))
    {M : Mask} {a : Fin n × Fin n → 𝕜} (ha : M.Allowed a) (x : Fin n × Fin n → E) :
    eLpNorm (fun z : (Fin n → 𝕜) × (Fin n → 𝕜) ↦ ∑ k, (z.1 k.1 * z.2 k.2 * a k) • x k) s
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) ≤
      maskConst E M ν s *
        eLpNorm (fun z : (Fin n → 𝕜) × (Fin n → 𝕜) ↦ ∑ k, (z.1 k.1 * z.2 k.2) • x k) s
          ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  rw [← doubleNorm_smul_eq_eLpNorm_sum, ← doubleNorm_eq_eLpNorm_sum]
  exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt h ha x

end TauCeti.TypeCotype
