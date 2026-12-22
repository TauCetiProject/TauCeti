/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.EssentialSupremum
public import TauCeti.Probability.RandomSums.Norm.Realification
public import TauCeti.Probability.RandomSums.OptimalComparison.Upper
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Optimal supremum comparisons for circular coefficients

For a circular scalar probability law with essential supremum `M`, the largest universal
lower multiplier relative to real signs is `M`. A finite universal upper multiplier is
admissible exactly when it is at least `π * M / 2`. The lower multiplier is tested on one
coordinate; upper sharpness is already forced by finite complex supremum-norm spaces. The
statements include laws concentrated at zero and unbounded laws, for which there is no finite
universal upper multiplier.

These endpoint constants differ from the positive finite moment constants: the lower
multiplier uses the essential supremum rather than the mean modulus.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal NNReal Real

namespace MeasureTheory.Measure

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
  {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- At the essential-supremum endpoint, a circular law dominates real signs with multiplier
equal to the scalar essential supremum. No boundedness assumption on the law is needed. -/
theorem eLpNorm_mul_lawNorm_rademacherMeasure_top_le
    (hν : TauCeti.SymmetricLaw ℂ id ν) (x : ι → E) :
    eLpNorm id ∞ ν * rademacherMeasure.lawNorm ∞ x ≤ ν.lawNorm ∞ x := by
  let u := rademacherMeasure.map Complex.ofReal
  have hm : Measurable (Complex.ofReal : ℝ → ℂ) := by fun_prop
  have : IsProbabilityMeasure u :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hu : ∀ᵐ c ∂u, ‖c‖ = 1 := by
    apply (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)).2
    simpa only [Complex.norm_real] using isUnitLaw_rademacherMeasure.ae_norm_eq_one
  have heq : u.lawNorm ∞ x = rademacherMeasure.lawNorm ∞ x := by
    have hsum : Continuous (fun z : ι → ℂ ↦ ∑ i, z i • x i) := by fun_prop
    have hcast : Measurable (fun z : ι → ℝ ↦ fun i ↦ (z i : ℂ)) := by fun_prop
    simp only [lawNorm_def, u]
    rw [← Measure.pi_map_pi (fun _ : ι ↦ hm.aemeasurable),
      eLpNorm_map_measure hsum.aestronglyMeasurable hcast.aemeasurable]
    simp only [Function.comp_def, Complex.coe_smul]
  simpa only [heq] using eLpNorm_mul_lawNorm_top_le_of_symmetricLaw hν hu x

universe u

/-- The largest multiplier from real signs to a circular law in essential-supremum norm,
uniformly over complex normed spaces and finite tuples, is the scalar essential supremum.
The assertion also allows infinite lower multipliers. -/
theorem forall_mul_lawNorm_rademacherMeasure_top_le_iff
    (hν : TauCeti.SymmetricLaw ℂ id ν) (c : ℝ≥0∞) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      c * rademacherMeasure.lawNorm ∞ x ≤ ν.lawNorm ∞ x) ↔ c ≤ eLpNorm id ∞ ν := by
  constructor
  · intro h
    have ht := h (ULift.{u} ℂ) 1 (fun _ ↦ ULift.up (1 : ℂ))
    simpa only [lawNorm_of_subsingleton (0 : Fin 1), ← ofReal_norm, ULift.norm_up, norm_one,
      ENNReal.ofReal_one, mul_one,
      isUnitLaw_rademacherMeasure.eLpNorm_id ENNReal.top_ne_zero] using ht
  · intro hc E _ _ n x
    exact (mul_le_mul' hc le_rfl).trans (eLpNorm_mul_lawNorm_rademacherMeasure_top_le hν x)

/-- The least finite multiplier from a circular law to real signs in essential-supremum
norm, uniformly over complex normed spaces and finite tuples, is `π / 2` times the scalar
essential supremum. In particular an unbounded circular law has no such finite multiplier. -/
theorem forall_lawNorm_top_le_mul_rademacherMeasure_iff
    (hν : TauCeti.SymmetricLaw ℂ id ν) (K : ℝ≥0) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      ν.lawNorm ∞ x ≤ K * rademacherMeasure.lawNorm ∞ x) ↔
      ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν ≤ K := by
  constructor
  · intro h
    apply ν.pi_div_two_mul_eLpNorm_top_le_of_forall_lawNorm_le_mul_rademacherMeasure
      hν ENNReal.top_ne_zero
    intro m n x
    have hℂ := LinearIsometry.lawNorm_comp (ν := ν) (s := ∞)
      (F := ULift.{u} (Fin m → ℂ))
      (LinearIsometryEquiv.ulift ℂ (Fin m → ℂ)).symm.toLinearIsometry x
    have hℝ := LinearIsometry.lawNorm_comp (ν := rademacherMeasure) (s := ∞)
      (F := ULift.{u} (Fin m → ℂ))
      (LinearIsometryEquiv.ulift ℝ (Fin m → ℂ)).symm.toLinearIsometry x
    rw [← hℂ, ← hℝ]
    exact h (ULift.{u} (Fin m → ℂ)) n _
  · intro hK E _ _ n x
    rw [lawNorm_top_eq_mul_of_symmetricLaw hν isUnitLaw_phaseLaw x]
    calc
      _ ≤ eLpNorm id ∞ ν * (ENNReal.ofReal (π / 2) * rademacherMeasure.lawNorm ∞ x) := by
        gcongr
        exact lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure le_top x
      _ = (ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν) *
          rademacherMeasure.lawNorm ∞ x := by ring
      _ ≤ K * rademacherMeasure.lawNorm ∞ x := mul_le_mul' hK le_rfl

end MeasureTheory.Measure
