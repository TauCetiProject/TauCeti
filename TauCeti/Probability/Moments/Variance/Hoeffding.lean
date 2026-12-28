/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Hoeffding's formula for the variance

For a probability measure `μ` on `ℝ` with finite second moment, with distribution function
`F(s) = μ (-∞, s]` and tail `1 - F(t) = μ (t, ∞)`,
`Var μ = 2 ∫∫_{s < t} F(s) (1 - F(t)) ds dt`.
This is the diagonal case of Hoeffding's covariance identity
`Cov(X, Y) = ∫∫ (P(X ≤ s, Y ≤ t) - P(X ≤ s) P(Y ≤ t)) ds dt` (`TauCeti.hoeffding_covariance`).
It is proved here directly in `[0, ∞]`, as an iterated lower integral over the half-plane
`s < t`: this is the form in which pointwise bounds on `F` and `1 - F` apply, and it needs no
integrability bookkeeping on the plane.

The formula expresses the variance through integrals in Lebesgue measure of the distribution
function, so that pointwise bounds on `F` and `1 - F` in terms of a density turn into bounds on the
variance. It is the route to the bound `(sup g)² Var ≤ 1` for log-concave densities `g` on `ℝ`.

The proof writes `Var μ = (1/2) ∫∫ (x - y)² dμ(x) dμ(y)` and, for `x < y`,
`(y - x)² / 2 = ∫∫_{x ≤ s < t < y} ds dt`, then exchanges the order of integration.

## Main results

* `ProbabilityTheory.evariance_id_eq_two_mul_lintegral`: Hoeffding's formula, in `[0, ∞]`.

## References

* W. Hoeffding, *Masstabinvariante Korrelationstheorie*, Schriften des Mathematischen Instituts
  und des Instituts für Angewandte Mathematik der Universität Berlin 5 (1940), 181–233.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- **Fubini over a half-plane.** Integrating over `{s < t}` in either order gives the same
result. -/
theorem lintegral_lintegral_Ioi_eq_lintegral_lintegral_Iio (μ ν : Measure ℝ) [SFinite μ]
    [SFinite ν] {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    ∫⁻ s, ∫⁻ t in Ioi s, f s t ∂ν ∂μ = ∫⁻ t, ∫⁻ s in Iio t, f s t ∂μ ∂ν := by
  set A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hA : Measurable (uncurry fun s t ↦ A.indicator (uncurry f) (s, t)) :=
    hf.indicator (measurableSet_lt measurable_fst measurable_snd)
  calc ∫⁻ s, ∫⁻ t in Ioi s, f s t ∂ν ∂μ = ∫⁻ s, ∫⁻ t, A.indicator (uncurry f) (s, t) ∂ν ∂μ := by
        refine lintegral_congr fun s ↦ ?_
        rw [← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr fun t ↦ by simp [A, indicator_apply]
    _ = ∫⁻ t, ∫⁻ s, A.indicator (uncurry f) (s, t) ∂μ ∂ν :=
        lintegral_lintegral_swap hA.aemeasurable
    _ = ∫⁻ t, ∫⁻ s in Iio t, f s t ∂μ ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator measurableSet_Iio]
        exact lintegral_congr fun s ↦ by simp [A, indicator_apply]

/-- Slicing a set `A ⊆ ℝ × ℝ` of pairs `(s, t)` with `s ∈ S`, `t ∈ S` and `t ∈ T s` along the
first coordinate. -/
private theorem lintegral_measure_preimage_mk_eq (μ ν : Measure ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) {T : ℝ → Set ℝ} {A : Set (ℝ × ℝ)}
    (hA : ∀ s t, (s, t) ∈ A ↔ s ∈ S ∧ t ∈ S ∧ t ∈ T s) :
    ∫⁻ s, ν (Prod.mk s ⁻¹' A) ∂μ = ∫⁻ s in S, ν (S ∩ T s) ∂μ := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ S
  · rw [indicator_of_mem hs]
    congr 1
    ext t
    simp [hA, hs]
  · rw [indicator_of_notMem hs, show Prod.mk s ⁻¹' A = ∅ by ext t; simp [hA, hs], measure_empty]

/-- For a measurable `S ⊆ ℝ`, `∫_S μ (S ∩ [t, ∞)) dμ(t) = ∫_S μ (S ∩ (-∞, t]) dμ(t)`: both are the
`μ ⊗ μ`-measure of `{(s, t) ∈ S × S | s ≤ t}`. -/
theorem setLIntegral_measure_inter_Ici_eq (μ : Measure ℝ) [SFinite μ] {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∫⁻ t in S, μ (S ∩ Ici t) ∂μ = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
  set A : Set (ℝ × ℝ) := {z | z.1 ∈ S ∧ z.2 ∈ S ∧ z.1 ≤ z.2}
  have hA : MeasurableSet A := (hS.preimage measurable_fst).inter
    ((hS.preimage measurable_snd).inter (measurableSet_le measurable_fst measurable_snd))
  have hswap : μ.prod μ (Prod.swap ⁻¹' A) = μ.prod μ A := by
    rw [← Measure.map_apply measurable_swap hA, Measure.prod_swap]
  rw [← lintegral_measure_preimage_mk_eq μ μ hS (T := Ici) (A := A) fun _ _ ↦ Iff.rfl,
    ← lintegral_measure_preimage_mk_eq μ μ hS (T := Iic) (A := Prod.swap ⁻¹' A) fun s t ↦ by
      simp only [A, mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq, mem_Iic]
      tauto,
    ← Measure.prod_apply hA, ← Measure.prod_apply (measurable_swap hA), hswap]

/-- **`∫ F dF ≥ F² / 2`.** For a measurable `S ⊆ ℝ`, `μ(S)² ≤ 2 ∫_S μ (S ∩ (-∞, t]) dμ(t)`, with
equality when `μ` has no atoms. -/
theorem measure_sq_le_two_mul_setLIntegral_measure_inter_Iic (μ : Measure ℝ) [SFinite μ]
    {S : Set ℝ} (hS : MeasurableSet S) :
    μ S ^ 2 ≤ 2 * ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
  set A : Set (ℝ × ℝ) := {z | z.1 ∈ S ∧ z.2 ∈ S ∧ z.1 ≤ z.2}
  have hA : MeasurableSet A := (hS.preimage measurable_fst).inter
    ((hS.preimage measurable_snd).inter (measurableSet_le measurable_fst measurable_snd))
  have hA' : μ.prod μ A = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
    rw [← setLIntegral_measure_inter_Ici_eq μ hS, Measure.prod_apply hA,
      lintegral_measure_preimage_mk_eq μ μ hS (T := Ici) fun _ _ ↦ Iff.rfl]
  have hB : μ.prod μ (Prod.swap ⁻¹' A) = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
    rw [← Measure.map_apply measurable_swap hA, Measure.prod_swap, hA']
  calc μ S ^ 2 = μ.prod μ (S ×ˢ S) := by rw [Measure.prod_prod, sq]
    _ ≤ μ.prod μ (A ∪ Prod.swap ⁻¹' A) := by
        refine measure_mono fun z hz ↦ ?_
        rcases le_total z.1 z.2 with h | h
        · exact Or.inl ⟨hz.1, hz.2, h⟩
        · exact Or.inr ⟨hz.2, hz.1, h⟩
    _ ≤ μ.prod μ A + μ.prod μ (Prod.swap ⁻¹' A) := measure_union_le _ _
    _ = 2 * ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by rw [hA', hB, two_mul]

end MeasureTheory

namespace ProbabilityTheory

variable {μ : Measure ℝ}

/-- The tail integral `∫_{t > s} μ (t, ∞) dt` is the mean of the positive part `(y - s)⁺`; this is
the layer-cake formula `MeasureTheory.lintegral_eq_lintegral_meas_lt` for `(y - s)⁺`. -/
theorem lintegral_Ioi_measure_Ioi (μ : Measure ℝ) [SFinite μ] (s : ℝ) :
    ∫⁻ t in Ioi s, μ (Ioi t) = ∫⁻ y, ENNReal.ofReal (y - s) ∂μ := by
  set A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hm : Measurable (uncurry fun t y : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) :=
    measurable_one.indicator (measurableSet_lt measurable_fst measurable_snd)
  calc ∫⁻ t in Ioi s, μ (Ioi t)
      = ∫⁻ t in Ioi s, ∫⁻ y, A.indicator 1 (t, y) ∂μ := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator_one measurableSet_Ioi]
        exact lintegral_congr fun y ↦ by simp [A, indicator_apply]
    _ = ∫⁻ y, (∫⁻ t in Ioi s, A.indicator 1 (t, y)) ∂μ :=
        lintegral_lintegral_swap (μ := volume.restrict (Ioi s)) (ν := μ) hm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (y - s) ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        have h : (fun t ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) = (Iio y).indicator 1 := by
          ext t
          simp [A, indicator_apply]
        rw [h, lintegral_indicator_one measurableSet_Iio,
          Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo]

/-- The area of the triangle `{x ≤ s < t < y}`, as `∫_{s ≥ x} (y - s)⁺ ds = ((y - x)⁺)² / 2`. -/
private theorem lintegral_Ici_ofReal_sub (x y : ℝ) :
    ∫⁻ s in Ici x, ENNReal.ofReal (y - s) = ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) := by
  rcases le_or_gt y x with hyx | hxy
  · rw [max_eq_right (by linarith), setLIntegral_congr_fun measurableSet_Ici
      (fun s hs ↦ by rw [ENNReal.ofReal_of_nonpos (by linarith [mem_Ici.1 hs])])]
    simp
  have hsplit : ∫⁻ s in Ici x, ENNReal.ofReal (y - s) =
      ∫⁻ s in Icc x y, ENNReal.ofReal (y - s) := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Icc x y
    · rw [indicator_of_mem hs, indicator_of_mem (mem_Ici.2 hs.1)]
    · rw [indicator_of_notMem hs]
      by_cases hs' : s ∈ Ici x
      · rw [indicator_of_mem hs', ENNReal.ofReal_of_nonpos]
        simp only [mem_Icc, not_and, not_le] at hs
        linarith [hs (mem_Ici.1 hs')]
      · rw [indicator_of_notMem hs']
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxy.le, max_eq_left (by linarith)]
  · congr 1
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s), integral_id]
    ring
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2
      (.of_forall fun s hs ↦ by simpa using hs.2)

/-- `∫∫ ((y - x)⁺)² / 2 dμ(y) dμ(x) = ∫ μ (-∞, s] ∫ (y - s)⁺ dμ(y) ds`. -/
private theorem lintegral_lintegral_ofReal_max_sq (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) ∂μ ∂μ =
      ∫⁻ s, μ (Iic s) * ∫⁻ y, ENNReal.ofReal (y - s) ∂μ := by
  set φ : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ y, ENNReal.ofReal (y - s) ∂μ
  set B : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hφ : Measurable φ :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 - p.1))
      (by fun_prop)
  have hB : Measurable (uncurry fun x s : ℝ ↦ B.indicator (fun p ↦ φ p.2) (x, s)) :=
    (hφ.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) ∂μ ∂μ
      = ∫⁻ x, ∫⁻ y, (∫⁻ s in Ici x, ENNReal.ofReal (y - s)) ∂μ ∂μ := by
        simp_rw [lintegral_Ici_ofReal_sub]
    _ = ∫⁻ x, (∫⁻ s in Ici x, φ s) ∂μ := by
        refine lintegral_congr fun x ↦ lintegral_lintegral_swap (μ := μ)
          (ν := volume.restrict (Ici x)) ?_
        exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 - p.2)).aemeasurable
    _ = ∫⁻ x, (∫⁻ s, B.indicator (fun p ↦ φ p.2) (x, s)) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_Ici]
        exact lintegral_congr fun s ↦ by simp [B, indicator_apply]
    _ = ∫⁻ s, ∫⁻ x, B.indicator (fun p ↦ φ p.2) (x, s) ∂μ :=
        lintegral_lintegral_swap (μ := μ) (ν := volume) hB.aemeasurable
    _ = ∫⁻ s, μ (Iic s) * φ s := by
        refine lintegral_congr fun s ↦ ?_
        rw [mul_comm, ← lintegral_indicator_const measurableSet_Iic]
        exact lintegral_congr fun x ↦ by simp [B, indicator_apply]

/-- **Hoeffding's formula for the variance.** For a probability measure `μ` on `ℝ` with finite
second moment, `Var μ = 2 ∫ F(s) ∫_{t > s} (1 - F(t)) dt ds`, where `F(s) = μ (-∞, s]` and
`1 - F(t) = μ (t, ∞)`. -/
theorem evariance_id_eq_two_mul_lintegral [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    evariance id μ = 2 * ∫⁻ s, μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t) := by
  -- The mean squared distance between two independent copies is twice the variance; split it
  -- according to the order of the two points, and compute each half by Fubini.
  have hprod : ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂μ.prod μ = 2 * evariance id μ := by
    have h := TauCeti.integral_norm_sub_sq_prod hμ
    simp only [id, Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] at h
    rw [← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ ↦ sq_nonneg _), h,
      ← ofReal_variance hμ, variance_eq_sub hμ]
    · simp only [id, Pi.pow_apply]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    · simpa [Real.norm_eq_abs, sq_abs] using hμ.integrable_norm_sub_sq_prod
  have hsplit (x y : ℝ) : ENNReal.ofReal ((x - y) ^ 2) =
      2 * ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) + 2 * ENNReal.ofReal (max (x - y) 0 ^ 2 / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rcases le_total x y with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hm' : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max (p.1 - p.2) 0 ^ 2 / 2) := by
    fun_prop
  rw [lintegral_prod _ (by fun_prop)] at hprod
  simp_rw [hsplit] at hprod
  rw [lintegral_congr fun x ↦ lintegral_add_left' (by fun_prop) _,
    lintegral_add_left' (by fun_prop),
    lintegral_congr fun x ↦ lintegral_const_mul _ (by fun_prop),
    lintegral_congr fun x ↦ lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_lintegral_swap (f := fun x y ↦ ENNReal.ofReal (max (x - y) 0 ^ 2 / 2))
      hm'.aemeasurable, lintegral_lintegral_ofReal_max_sq] at hprod
  simp only [← lintegral_Ioi_measure_Ioi μ] at hprod
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2' : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [← two_mul, ← mul_assoc, mul_comm (2 : ℝ≥0∞) 2, mul_assoc] at hprod
  exact ((ENNReal.mul_right_inj h2 h2').1 hprod).symm

end ProbabilityTheory
