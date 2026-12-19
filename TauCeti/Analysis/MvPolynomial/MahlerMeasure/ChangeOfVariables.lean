/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Changes of variables in the Mahler measure in several variables

The logarithmic Mahler measure `m(P)` of `P ∈ ℂ[xᵢ : i ∈ σ]`, `σ` finite, is the mean of `log ‖P‖`
over the unit torus. It is unchanged under the substitutions of the variables that correspond to
measure-preserving maps of the torus. This file treats two of them: injective renamings of the
variables, which correspond to forgetting coordinates, and the substitutions `xᵢ ↦ xᵢ^{aᵢ}` with
every `aᵢ ≥ 1`, which correspond to multiplying the angles by positive integers.

Both hypotheses are needed. The renaming `x, y ↦ x` carries `1 + x + y` to `1 + 2x`, and `aᵢ = 0`
replaces a variable by `1`.

## Main results

* `MvPolynomial.logMahlerMeasure_eq_integral_unitAddTorus`: `m(P)` is the integral of `log ‖P‖` over
  the torus `(ℝ / ℤ)^σ`, where `P` is evaluated at the points `e^{2πi uᵢ}`.
* `MvPolynomial.logMahlerMeasure_rename`: `m` is unchanged under an injective renaming of the
  variables; in particular it does not depend on variables that do not occur.
* `MvPolynomial.logMahlerMeasure_aeval_X_pow`: `m` is unchanged under `xᵢ ↦ xᵢ^{aᵢ}`, `aᵢ ≥ 1`.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, p. 35 (powers of the variables).
-/

public section

open MeasureTheory

namespace MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Reducing the angles modulo `1` carries the uniform measure on `[0,1]^σ` to the Haar measure of
the torus `(ℝ / ℤ)^σ`. -/
private theorem measurePreserving_coe_unitAddTorus :
    MeasurePreserving (fun (t : σ → ℝ) i ↦ (t i : UnitAddCircle))
      (volume.restrict (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1)) volume := by
  rw [volume_pi, volume_pi, Measure.restrict_pi_pi]
  refine measurePreserving_pi _ _ fun _ ↦ ?_
  have h := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, restrict_Ioc_eq_restrict_Icc] at h

omit [Fintype σ] in
/-- The function `u ↦ log ‖P(e^{2πi u})‖` on the torus `(ℝ / ℤ)^σ` is measurable. -/
private theorem measurable_log_norm_eval_toCircle (P : MvPolynomial σ ℂ) :
    Measurable fun u : UnitAddTorus σ ↦ Real.log ‖eval (fun i ↦ ((u i).toCircle : ℂ)) P‖ := by
  have h : Measurable fun x : UnitAddCircle ↦ (x.toCircle : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  simp only [eval_eq]
  exact (Finset.measurable_fun_sum _ fun d _ ↦ (Finset.measurable_fun_prod _ fun i _ ↦
    (h.comp (measurable_pi_apply i)).pow_const (d i)).const_mul (P.coeff d)).norm.log

/-- The logarithmic Mahler measure `m(P)` is the integral of `log ‖P(e^{2πi u})‖` over the torus
`(ℝ / ℤ)^σ` with its Haar measure of total mass `1`. -/
theorem logMahlerMeasure_eq_integral_unitAddTorus (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P =
      ∫ u : UnitAddTorus σ, Real.log ‖eval (fun i ↦ ((u i).toCircle : ℂ)) P‖ := by
  rw [← measurePreserving_coe_unitAddTorus.map_eq,
    integral_map measurePreserving_coe_unitAddTorus.measurable.aemeasurable
      (measurable_log_norm_eval_toCircle P).aestronglyMeasurable, logMahlerMeasure_def]
  congr! 6 with t
  funext i
  rw [torusPoint_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- If `φ` is a measure-preserving map of tori, then the mean of `log ‖P‖` along `φ` is `m(P)`. -/
private theorem integral_log_norm_eval_toCircle_comp {φ : UnitAddTorus τ → UnitAddTorus σ}
    (hφ : MeasurePreserving φ) (P : MvPolynomial σ ℂ) :
    ∫ u, Real.log ‖eval (fun i ↦ ((φ u i).toCircle : ℂ)) P‖ = logMahlerMeasure P := by
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← hφ.map_eq,
    integral_map hφ.measurable.aemeasurable
      (measurable_log_norm_eval_toCircle P).aestronglyMeasurable]

/-- **Renaming variables**: an injective renaming of the variables does not change the logarithmic
Mahler measure. In particular, adjoining variables that do not occur in `P` does not change
`m(P)`. -/
theorem logMahlerMeasure_rename {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℂ) :
    logMahlerMeasure (rename f P) = logMahlerMeasure P := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hφ : MeasurePreserving (fun (u : UnitAddTorus τ) i ↦ u (f i)) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ (volume : Measure UnitAddCircle)) ⟨f, hf⟩
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← integral_log_norm_eval_toCircle_comp hφ P]
  simp only [eval_rename, Function.comp_def]

/-- **Powers of the variables** (Brunault–Zudilin, p. 35): the substitution `xᵢ ↦ xᵢ^{aᵢ}` with
every `aᵢ ≥ 1` does not change the logarithmic Mahler measure. -/
theorem logMahlerMeasure_aeval_X_pow {a : σ → ℕ} (ha : ∀ i, 0 < a i) (P : MvPolynomial σ ℂ) :
    logMahlerMeasure (aeval (fun i ↦ (X i : MvPolynomial σ ℂ) ^ a i) P) = logMahlerMeasure P := by
  have hφ : MeasurePreserving (fun (u : UnitAddTorus σ) i ↦ (a i : ℤ) • u i) :=
    measurePreserving_pi _ _ fun i ↦
      Measure.measurePreserving_zsmul volume (Int.natCast_ne_zero.mpr (ha i).ne')
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← integral_log_norm_eval_toCircle_comp hφ P]
  simp only [← coe_aeval_eq_eval, RingHom.coe_coe, comp_aeval_apply, map_pow, aeval_X,
    natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

end MvPolynomial
