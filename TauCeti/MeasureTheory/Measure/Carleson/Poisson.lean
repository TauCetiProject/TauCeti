/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Nontangential
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Measure.Carleson.Embedding
import TauCeti.MeasureTheory.Measure.Doubling.Haar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poisson test for Carleson measures

Let `ν` be a measure on `ℝⁿ × ℝ` and let `P_t` be the Euclidean Poisson kernel
(`TauCeti.euclideanPoissonKernel`). For `1 < p < ∞`, the Poisson integral
`f ↦ ∫ P_t(y - z) f(z) dz` is bounded from `Lᵖ(ℝⁿ)` to `Lᵖ(ν)` on the upper half-space exactly when
`ν` is a Carleson measure for Lebesgue measure.

If the Poisson integral is bounded, then `ν` is a Carleson measure, for every `p > 0`. It is enough
to test on indicators of balls: the Poisson integral of the indicator of `B(x, 2r)` is at least
`c₀ = ∫_{B(0, 1)} P_1 > 0` on the Carleson box over `B(x, r)`. The converse is Carleson's embedding,
since the supremum of the Poisson integral of `f` over a cone is at most a constant times the
maximal function of `f` at the vertex.

## Main results

In the namespace `MeasureTheory.Measure`:

* `ofReal_rpow_mul_carlesonNorm_le_of_forall_lintegral_euclideanPoissonKernel_ball_le`: the bound
  `c₀ᵖ ‖ν‖_C ≤ 2ⁿ C` for a real `p ≥ 0`, if `∫⁻ |∫_B P_t(y - z) dz|ᵖ dν(y, t) ≤ C |B|` for every
  ball `B` of positive radius.
* `isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le`: `ν` is a Carleson
  measure if, for some real `p > 0` and some `C < ∞`,
  `∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every `f ∈ Lᵖ(ℝⁿ)`.
* `setLIntegral_eNorm_integral_euclideanPoissonKernel_smul_rpow_le`: for `1 < p < ∞`, the integral
  of `‖∫ P_t(y - z) f(z) dz‖ᵖ` over `t > 0` for `ν` is at most a constant that depends on `n` and
  `p`, times `‖ν‖_C ∫⁻ ‖f‖ᵖ`.
* `isCarlesonMeasure_iff_exists_forall_memLp_setLIntegral_euclideanPoissonKernel_le`: the two
  directions together.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} {p : ℝ≥0} {C : ℝ≥0∞}

/-- **The Poisson test on balls.** Let `ν` be a measure on `ℝⁿ × ℝ`, let `p ≥ 0` be real and let
`C ∈ [0, ∞]`. If `∫⁻ |∫_{B(x, r)} P_t(y - z) dz|ᵖ dν(y, t) ≤ C |B(x, r)|` for all `x` and all
`r > 0`, then `c₀ᵖ ‖ν‖_C ≤ 2ⁿ C` for the Carleson norm of `ν` with respect to Lebesgue measure and
`c₀ = ∫_{B(0, 1)} P_1`. -/
theorem ofReal_rpow_mul_carlesonNorm_le_of_forall_lintegral_euclideanPoissonKernel_ball_le
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∫⁻ q, ‖∫ z in ball x r, euclideanPoissonKernel q.2 (q.1 - z)‖ₑ ^ (p : ℝ) ∂ν ≤
        C * volume (ball x r)) :
    ENNReal.ofReal (∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w) ^
      (p : ℝ) * ν.carlesonNorm volume ≤ 2 ^ n * C := by
  set c₀ := ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w
  simp_rw [carlesonNorm_def, ENNReal.mul_iSup]
  refine iSup₂_le fun x r => ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [carlesonBox_eq_empty_of_nonpos hr]
  have hlow {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : q ∈ carlesonBox x r) :
      c₀ ≤ ∫ z in ball x (2 * r), euclideanPoissonKernel q.2 (q.1 - z) := by
    obtain ⟨ht, hsub⟩ := mem_tent.1 (carlesonBox_subset_tent_ball x r hq)
    have hc₀ := setIntegral_ball_euclideanPoissonKernel_sub ht q.1 1
    rw [mul_one] at hc₀
    exact hc₀.symm.le.trans (setIntegral_mono_set
      ((integrable_euclideanPoissonKernel q.2).comp_sub_left q.1).integrableOn
      (ae_of_all _ fun z => euclideanPoissonKernel_nonneg ht.le _) hsub.eventuallySubset)
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal c₀ ^ (p : ℝ) * ν (carlesonBox x r)
      ≤ ∫⁻ q in carlesonBox x r,
          ‖∫ z in ball x (2 * r), euclideanPoissonKernel q.2 (q.1 - z)‖ₑ ^ (p : ℝ) ∂ν :=
        mul_measure_le_setLIntegral₀ (measurableSet_carlesonBox x r).nullMeasurableSet
          fun q hq => ENNReal.rpow_le_rpow
            ((ENNReal.ofReal_le_ofReal (hlow hq)).trans (Real.ofReal_le_eNorm _)) p.coe_nonneg
    _ ≤ C * volume (ball x (2 * r)) :=
        (setLIntegral_le_lintegral _ _).trans (h x (2 * r) (by positivity))
    _ = 2 ^ n * C * volume (ball x r) := by
        rw [addHaar_ball_two_mul, finrank_euclideanSpace_fin]
        ring

/-- **The Poisson test, sufficiency.** Let `ν` be a measure on `ℝⁿ × ℝ`, let `p > 0` be real and
let `C < ∞`. If `∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every real-valued
`f ∈ Lᵖ(ℝⁿ)`, then `ν` is a Carleson measure with respect to Lebesgue measure. -/
theorem isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le
    (hp : p ≠ 0) (hC : C ≠ ∞)
    (h : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p volume →
      ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ (p : ℝ) ∂ν ≤
        C * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ)) :
    ν.IsCarlesonMeasure volume := by
  have hball :=
    ofReal_rpow_mul_carlesonNorm_le_of_forall_lintegral_euclideanPoissonKernel_ball_le
      (ν := ν) (p := p) (C := C) fun x r _ => by
        have hmul (q : EuclideanSpace ℝ (Fin n) × ℝ) :
            ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * (ball x r).indicator (fun _ => (1 : ℝ)) z =
              ∫ z in ball x r, euclideanPoissonKernel q.2 (q.1 - z) := by
          simpa only [smul_eq_mul, mul_comm] using integral_indicator_one_smul (𝕜 := ℝ)
            (f := fun z => euclideanPoissonKernel q.2 (q.1 - z)) (μ := volume)
            (measurableSet_ball (x := x) (ε := r))
        have hvol := lintegral_enorm_rpow_indicator_one (E := ℝ) volume
          (measurableSet_ball (x := x) (ε := r)).nullMeasurableSet
          (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))
        rw [Pi.one_def] at hvol
        simpa only [hmul, hvol] using h ((ball x r).indicator fun _ => 1) (memLp_indicator_const p
          measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne))
  have hc₀ : 0 < ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w :=
    setIntegral_pos_of_ae_pos (measure_ball_pos volume 0 one_pos).ne'
      (integrable_euclideanPoissonKernel 1).integrableOn
      (ae_of_all _ fun w => euclideanPoissonKernel_pos one_pos w)
  rw [isCarlesonMeasure_iff]
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (by finiteness) hball) ?_
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc₀) ENNReal.ofReal_ne_top).ne'

/-- **The Poisson test, necessity.** Let `ν` be a measure on `ℝⁿ × ℝ`, let `1 < p < ∞` and let `f`
be any function on `ℝⁿ` with values in a real normed space. Then
`∫⁻_{t > 0} ‖∫ P_t(y - z) f(z) dz‖ᵖ dν(y, t) ≤ 2²ⁿ (2ⁿ⁺¹)ᵖ A ‖ν‖_C ∫⁻ ‖f‖ᵖ`, where `‖ν‖_C` is the
Carleson norm of `ν` with respect to Lebesgue measure and `A` is the constant
`TauCeti.maximalFunctionConst n p` of the maximal inequality on `Lᵖ(ℝⁿ)`. -/
theorem setLIntegral_eNorm_integral_euclideanPoissonKernel_smul_rpow_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → F) {p : ℝ} (hp : 1 < p) :
    ∫⁻ q in univ ×ˢ Ioi 0, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ^ p ∂ν ≤
      2 ^ (2 * n) * (2 ^ (n + 1)) ^ p * maximalFunctionConst n p * ν.carlesonNorm volume *
        ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp₀ : 0 < p := one_pos.trans hp
  by_cases hf : AEStronglyMeasurable f volume
  swap
  · simp [integral_euclideanPoissonKernel_smul_of_not_aestronglyMeasurable hf,
      ENNReal.zero_rpow_of_pos hp₀]
  have hD : IsDoubling (volume : Measure (EuclideanSpace ℝ (Fin n))) (2 ^ n) := by
    simpa only [finrank_euclideanSpace_fin] using
      isDoubling_two_pow_finrank (volume : Measure (EuclideanSpace ℝ (Fin n)))
  -- The supremum of `P_t * f` over the cone with vertex `x` is at most `2ⁿ⁺¹ M f(x)`.
  have hcone (x : EuclideanSpace ℝ (Fin n)) :
      ⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ^ p ≤
        (2 ^ (n + 1)) ^ p * maximalFunction volume f x ^ p := by
    have h := iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction f
      zero_le_one x
    rw [one_add_one_eq_two, ENNReal.ofReal_ofNat] at h
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
    exact iSup₂_le fun q hq => ENNReal.rpow_le_rpow ((le_iSup₂ (f := fun q _ =>
      ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ) q hq).trans h) hp₀.le
  have hmax := lintegral_rpow_maximalFunction_le volume hf.eNorm hp
  rw [finrank_euclideanSpace_fin] at hmax
  calc ∫⁻ q in univ ×ˢ Ioi 0, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ^ p ∂ν
      ≤ ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 * ν.carlesonNorm volume *
          ∫⁻ x, ⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ^ p :=
        hD.setLIntegral_le_carlesonNorm_mul_lintegral_biSup_coneAt ν _
    _ ≤ ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 * ν.carlesonNorm volume *
          ((2 ^ (n + 1)) ^ p * (maximalFunctionConst n p * ∫⁻ z, ‖f z‖ₑ ^ p)) := by
        gcongr
        refine (lintegral_mono hcone).trans ?_
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
    _ = 2 ^ (2 * n) * (2 ^ (n + 1)) ^ p * maximalFunctionConst n p * ν.carlesonNorm volume *
          ∫⁻ z, ‖f z‖ₑ ^ p := by
        push_cast
        ring

/-- **The Poisson test for Carleson measures.** Let `ν` be a measure on `ℝⁿ × ℝ` and let
`1 < p < ∞`. Then `ν` is a Carleson measure with respect to Lebesgue measure if and only if there
is a constant `C` with `∫⁻_{t > 0} |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every
real-valued `f ∈ Lᵖ(ℝⁿ)`. -/
theorem isCarlesonMeasure_iff_exists_forall_memLp_setLIntegral_euclideanPoissonKernel_le
    (hp : 1 < p) :
    ν.IsCarlesonMeasure volume ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p volume →
        ∫⁻ q in univ ×ˢ Ioi 0, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ (p : ℝ) ∂ν ≤
          C * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) := by
  refine ⟨fun hν => ?_, fun ⟨C, hC⟩ => ?_⟩
  · have hν' : ν.carlesonNorm volume ≠ ∞ := (isCarlesonMeasure_iff.1 hν).ne
    lift 2 ^ (2 * n) * (2 ^ (n + 1)) ^ (p : ℝ) * maximalFunctionConst n p *
      ν.carlesonNorm volume to ℝ≥0 using by finiteness with C hC
    exact ⟨C, fun f _ => hC ▸
      setLIntegral_eNorm_integral_euclideanPoissonKernel_smul_rpow_le ν f (mod_cast hp)⟩
  · exact isCarlesonMeasure_restrict_univ_prod_Ioi.1
      (isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le
        (one_pos.trans hp).ne' ENNReal.coe_ne_top hC)

end MeasureTheory.Measure
