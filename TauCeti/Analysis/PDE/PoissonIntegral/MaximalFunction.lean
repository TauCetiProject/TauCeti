/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth.MeanZero
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# The Poisson maximal function

The Poisson maximal function `P^* f x = ⨆ t > 0, ‖(P_t ⋆ f) x‖ₑ` on `ℝⁿ` is the smooth maximal
function `TauCeti.smoothMaximalFunction` of the Euclidean Poisson kernel
`TauCeti.euclideanPoissonKernel` at height `1`. In dimension `n ≥ 1` its integral is infinite for
every integrable function with nonzero mean and for the indicator function of every measurable set
of positive measure, in particular of a bounded interval of positive length on the line.

## Main results

* `TauCeti.smoothMaximalFunction_euclideanPoissonKernel`: the formula for `P^* f`.
* `TauCeti.lintegral_smoothMaximalFunction_euclideanPoissonKernel_eq_top`: `∫⁻ P^* f = ∞` if
  `∫ f ≠ 0`.
* `TauCeti.lintegral_smoothMaximalFunction_euclideanPoissonKernel_indicator_eq_top`: the case of the
  indicator function of a measurable set of positive measure.
* `TauCeti.lintegral_smoothMaximalFunction_euclideanPoissonKernel_indicator_Icc_eq_top`: the case of
  an interval `[a, b]`, `a < b`, on the line.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III, §1.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smooth maximal function of the Euclidean Poisson kernel at height `1` is the Poisson maximal
function `P^* f x = ⨆ t > 0, ‖∫ P_t(x - y) • f(y) dy‖ₑ`. -/
theorem smoothMaximalFunction_euclideanPoissonKernel (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothMaximalFunction volume (euclideanPoissonKernel 1) f x =
      ⨆ (t : ℝ) (_ : 0 < t), ‖∫ y, euclideanPoissonKernel t (x - y) • f y‖ₑ := by
  rw [smoothMaximalFunction_def]
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  simp only [convolution_lsmul_swap, finrank_euclideanSpace_fin, smul_eq_mul,
    ← euclideanPoissonKernel_eq_inv_pow_mul_inv_smul ht]

/-- In dimension `n ≥ 1`, the Poisson maximal function of a function with nonzero Bochner integral,
hence integrable, has infinite integral. -/
theorem lintegral_smoothMaximalFunction_euclideanPoissonKernel_eq_top [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf0 : ∫ x, f x ≠ 0) :
    ∫⁻ x, smoothMaximalFunction volume (euclideanPoissonKernel 1) f x = ∞ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using NeZero.pos n)
  have hc : Continuous (euclideanPoissonKernel 1 : EuclideanSpace ℝ (Fin n) → ℝ) := by fun_prop
  have hP : MemLp (euclideanPoissonKernel 1 : EuclideanSpace ℝ (Fin n) → ℝ) ∞ volume := by
    refine memLp_top_of_bound hc.aestronglyMeasurable
      (euclideanPoissonKernel 1 (0 : EuclideanSpace ℝ (Fin n))) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (euclideanPoissonKernel_nonneg zero_le_one x)]
    exact euclideanPoissonKernel_le_of_norm_le zero_le_one (by simp)
  exact hP.lintegral_smoothMaximalFunction_eq_top hc.continuousAt
    (euclideanPoissonKernel_pos one_pos 0).ne' hf0

/-- In dimension `n ≥ 1`, the Poisson maximal function of the indicator function of a measurable set
of positive measure has infinite integral. -/
theorem lintegral_smoothMaximalFunction_euclideanPoissonKernel_indicator_eq_top [NeZero n]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (h0 : volume S ≠ 0) :
    ∫⁻ x, smoothMaximalFunction volume (euclideanPoissonKernel 1)
      (S.indicator fun _ => (1 : ℝ)) x = ∞ := by
  -- The maximal function increases with the set, so a subset `T` of finite measure suffices.
  obtain ⟨T, hT, hTS, hT0, hT'⟩ := Measure.exists_subset_measure_lt_top hS (pos_iff_ne_zero.2 h0)
  refine top_le_iff.1 ((lintegral_smoothMaximalFunction_euclideanPoissonKernel_eq_top
    (f := T.indicator fun _ => (1 : ℝ)) ?_).ge.trans (lintegral_mono fun x => ?_))
  · rw [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos hT0.ne' hT'.ne).ne'
  have key {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) (t : ℝ) :
      ∫ y, euclideanPoissonKernel t (x - y) • U.indicator (fun _ => (1 : ℝ)) y =
        ∫ y in U, euclideanPoissonKernel t (x - y) := by
    rw [← integral_indicator hU]
    congr 1 with y
    by_cases hy : y ∈ U <;> simp [hy]
  simp only [smoothMaximalFunction_euclideanPoissonKernel, key hT, key hS]
  refine iSup₂_mono fun t ht => ?_
  have hnn (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ euclideanPoissonKernel t (x - y) :=
    euclideanPoissonKernel_nonneg ht.le _
  rw [Real.eNorm_of_nonneg (setIntegral_nonneg hT fun y _ => hnn y),
    Real.eNorm_of_nonneg (setIntegral_nonneg hS fun y _ => hnn y)]
  exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set
    ((integrable_euclideanPoissonKernel t).comp_sub_left x).integrableOn (ae_of_all _ hnn)
    hTS.eventuallySubset)

/-- On the line, the Poisson maximal function of the indicator function of an interval `[a, b]` with
`a < b` has infinite integral. -/
theorem lintegral_smoothMaximalFunction_euclideanPoissonKernel_indicator_Icc_eq_top {a b : ℝ}
    (hab : a < b) :
    ∫⁻ x, smoothMaximalFunction volume (euclideanPoissonKernel 1)
      ({y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc a b}.indicator fun _ => (1 : ℝ)) x = ∞ := by
  have hp := volume_preserving_euclideanSpace_proj (0 : Fin 1)
  have hvol : volume {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc a b} = ENNReal.ofReal (b - a) :=
    (hp.measure_preimage measurableSet_Icc.nullMeasurableSet).trans Real.volume_Icc
  exact lintegral_smoothMaximalFunction_euclideanPoissonKernel_indicator_eq_top
    (hp.measurable measurableSet_Icc) (by rw [hvol]; simpa using hab)

end TauCeti
