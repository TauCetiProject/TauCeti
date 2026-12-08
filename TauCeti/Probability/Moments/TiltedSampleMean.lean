/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The law of a sample mean under an exponential tilt

Let `P` be a measure on `ℝ` and `s` a real number with `exp (s * x)` integrable for `P`. The
exponentially tilted measure `P.tilted (s * ·)` has density `exp (s * x - K s)` with respect to
`P`, where `K = cgf id P` is the cumulant generating function. For a sample `x : ι → ℝ` indexed
by a finite type `ι` with `n` elements and with mean `TauCeti.finiteMean ℝ x`, the product of
these densities is `exp (n * (s * m - K s))`, a function of the sample mean `m` alone. So the law
of the sample mean under the product of `n` copies of `P` and its law under the product of `n`
copies of the tilted measure differ by the factor `exp (n * (K s - s * y))`.

This identity is the first step of the saddlepoint approximation to the density of a sample
mean: it moves the point `y` of interest to the mean of the tilted law, where the local central
limit theorem applies.

## Main results

* `MeasureTheory.Measure.map_sampleMean_eq_tilted`: the tilting identity for the laws.
* `MeasureTheory.Measure.ae_eq_mul_of_map_sampleMean_eq_withDensity`: the tilting identity for
  densities of the two laws with respect to any reference measure, almost everywhere.

## References

* T. A. Severini, *Elements of Distribution Theory*, Cambridge University Press, 2005, proof of
  Theorem 14.4, p. 449 (for the density of the sum).
-/

public section

open ProbabilityTheory Real TauCeti

open scoped ENNReal

namespace MeasureTheory.Measure

/-- **The tilting identity for a sample mean.** Let `exp (s * x)` be integrable for the measure
`P` on `ℝ`, and let `ι` be a finite index type. The law of the mean of a sample `x : ι → ℝ` under
the product of copies of `P` is the function `y ↦ exp (card ι * (K s - s * y))`, `K = cgf id P`,
times its law under the product of copies of the tilted measure `P.tilted (s * ·)`. -/
theorem map_sampleMean_eq_tilted (P : Measure ℝ) {s : ℝ}
    (hs : Integrable (fun x ↦ exp (s * x)) P) (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ P).map (finiteMean ℝ) =
      ((Measure.pi fun _ : ι ↦ P.tilted fun x ↦ s * x).map (finiteMean ℝ)).withDensity
        fun y ↦ ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y))) := by
  have hσ : SigmaFinite P := sigmaFinite_of_integrable_exp hs
  have hm : Measurable (finiteMean ℝ : (ι → ℝ) → ℝ) := continuous_finiteMean.measurable
  rcases eq_zero_or_neZero P with rfl | hP
  · -- For `P = 0` both products vanish, unless `ι` is empty, where the density is `1`.
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · have h0 : Measure.pi (fun _ : ι ↦ (0 : Measure ℝ)) = 0 :=
        measure_univ_eq_zero.1 (by simp [Measure.pi_univ])
      simp [h0]
  have hM : 0 < ∫ x, exp (s * x) ∂P := integral_exp_pos hs
  have hK : cgf id P s = log (∫ x, exp (s * x) ∂P) := by simp [cgf, mgf]
  -- The product of the densities of the tilted measure is a function `D` of the sample mean.
  let D : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (exp (Fintype.card ι * (s * y)) / (∫ x, exp (s * x) ∂P) ^ Fintype.card ι)
  have hD : Measurable D := by fun_prop
  have hpi : (Measure.pi fun _ : ι ↦ P.tilted fun x ↦ s * x) =
      (Measure.pi fun _ : ι ↦ P).withDensity (D ∘ finiteMean ℝ) := by
    simp only [Measure.tilted]
    rw [TauCeti.pi_withDensity _ fun _ ↦ by fun_prop]
    congr 1
    funext x
    rw [Function.comp_apply, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity,
      Finset.prod_div_distrib, Finset.prod_const, ← exp_sum, ← Finset.mul_sum,
      sum_eq_card_smul_finiteMean (R := ℝ)]
    simp [D, mul_left_comm]
  rw [hpi, map_withDensity_comp hm.aemeasurable hD.aemeasurable,
    ← withDensity_mul _ hD (by fun_prop)]
  -- The two densities multiply to `1`.
  conv_lhs => rw [← withDensity_one (μ := (Measure.pi fun _ : ι ↦ P).map (finiteMean ℝ))]
  congr 1
  funext y
  have hy : exp (Fintype.card ι * (s * y)) / (∫ x, exp (s * x) ∂P) ^ Fintype.card ι *
      exp (Fintype.card ι * (log (∫ x, exp (s * x) ∂P) - s * y)) = 1 := by
    rw [mul_sub, exp_sub, exp_natCast_mul _ (log _), exp_log hM]
    field_simp
  rw [Pi.one_apply, Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), hK, hy,
    ENNReal.ofReal_one]

/-- **The tilting identity for the density of a sample mean.** Let `exp (s * x)` be integrable
for the measure `P` on `ℝ`. If the law of the sample mean under the product of copies of `P` has
density `f` with respect to a measure `ν`, and its law under the product of copies of the tilted
measure `P.tilted (s * ·)` has density `fs`, then `f y = exp (card ι * (K s - s * y)) * fs y` for
`ν`-almost every `y`, with `K = cgf id P`. The reference measure `ν` need not be σ-finite,
because the law under the tilted measure is finite. -/
theorem ae_eq_mul_of_map_sampleMean_eq_withDensity (P : Measure ℝ) {s : ℝ}
    (hs : Integrable (fun x ↦ exp (s * x)) P) (ι : Type*) [Fintype ι] {ν : Measure ℝ}
    {f fs : ℝ → ℝ≥0∞} (hf : AEMeasurable f ν) (hfs : AEMeasurable fs ν)
    (h : (Measure.pi fun _ : ι ↦ P).map (finiteMean ℝ) = ν.withDensity f)
    (h' : (Measure.pi fun _ : ι ↦ P.tilted fun x ↦ s * x).map (finiteMean ℝ) =
      ν.withDensity fs) :
    f =ᵐ[ν] fun y ↦ ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y))) * fs y := by
  have hw : Measurable fun y : ℝ ↦
      ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y))) := by fun_prop
  have hw' : Measurable fun y : ℝ ↦
      ENNReal.ofReal (exp (-(Fintype.card ι * (cgf id P s - s * y)))) := by fun_prop
  have hc (y : ℝ) : ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y))) *
      ENNReal.ofReal (exp (-(Fintype.card ι * (cgf id P s - s * y)))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← exp_add, add_neg_cancel, exp_zero,
      ENNReal.ofReal_one]
  have hfin : ∫⁻ y, fs y ∂ν ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h']
    exact measure_ne_top _ _
  -- Divide the identity of the laws by the tilting factor; the right side becomes `fs`.
  have key := congrArg (fun μ : Measure ℝ ↦ μ.withDensity fun y ↦
    ENNReal.ofReal (exp (-(Fintype.card ι * (cgf id P s - s * y)))))
    (map_sampleMean_eq_tilted P hs ι)
  simp only [h, h'] at key
  rw [← withDensity_mul₀ hf hw'.aemeasurable, ← withDensity_mul₀ hfs hw.aemeasurable,
    ← withDensity_mul₀ (hfs.mul hw.aemeasurable) hw'.aemeasurable] at key
  simp only [mul_assoc, Pi.mul_def, hc, mul_one] at key
  filter_upwards [(withDensity_eq_iff hfs (hf.mul hw'.aemeasurable) hfin).1 key.symm] with y hy
  rw [hy, Pi.mul_apply, mul_comm, mul_assoc, mul_comm (ENNReal.ofReal _), hc, mul_one]

end MeasureTheory.Measure
