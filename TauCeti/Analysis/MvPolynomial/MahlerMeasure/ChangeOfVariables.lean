/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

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
* `MvPolynomial.logMahlerMeasure_rename`, `MvPolynomial.mahlerMeasure_rename`: `m` and the Mahler
  measure `M` are unchanged under an injective renaming of the variables; in particular they do not
  depend on variables that do not occur.
* `MvPolynomial.logMahlerMeasure_aeval_X_pow`: `m` is unchanged under `xᵢ ↦ xᵢ^{aᵢ}`, `aᵢ ≥ 1`.
* `MvPolynomial.mahlerMeasure_polynomial_aeval_X`,
  `MvPolynomial.logMahlerMeasure_polynomial_aeval_X`: a one-variable polynomial `p`, read as the
  polynomial `p(xᵢ)` in the variable `xᵢ`, has the Mahler measure of Mathlib's
  `Polynomial.mahlerMeasure`.
* `MvPolynomial.mahlerMeasure_C_mul_X_add_C`, `MvPolynomial.logMahlerMeasure_C_mul_X_add_C`:
  `M(a xᵢ + b) = max ‖a‖ ‖b‖` and `m(a xᵢ + b) = log (max ‖a‖ ‖b‖)`.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, p. 35 (powers of the variables).
-/

public section

open MeasureTheory

namespace MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

omit [Fintype σ] in
/-- The function `u ↦ log ‖P(e^{2πi u})‖` on the torus `(ℝ / ℤ)^σ` is measurable. -/
private theorem measurable_log_norm_eval_toCircle [Countable σ] (P : MvPolynomial σ ℂ) :
    Measurable fun u : UnitAddTorus σ ↦ Real.log ‖eval (fun i ↦ ((u i).toCircle : ℂ)) P‖ :=
  Real.measurable_log.comp ((continuous_eval P).comp (continuous_pi fun i ↦
    continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
      (continuous_apply i)))).norm.measurable

/-- The logarithmic Mahler measure `m(P)` is the integral of `log ‖P(e^{2πi u})‖` over the torus
`(ℝ / ℤ)^σ` with its Haar measure of total mass `1`. -/
theorem logMahlerMeasure_eq_integral_unitAddTorus (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P =
      ∫ u : UnitAddTorus σ, Real.log ‖eval (fun i ↦ ((u i).toCircle : ℂ)) P‖ := by
  have h := TauCeti.UnitAddTorus.measurePreserving_coe_pi_Icc (d := σ)
  rw [← h.map_eq,
    integral_map h.measurable.aemeasurable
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
@[simp]
theorem logMahlerMeasure_rename {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℂ) :
    logMahlerMeasure (rename f P) = logMahlerMeasure P := by
  have hφ : MeasurePreserving (fun (u : UnitAddTorus τ) i ↦ u (f i)) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ (volume : Measure UnitAddCircle)) ⟨f, hf⟩
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← integral_log_norm_eval_toCircle_comp hφ P]
  simp only [eval_rename, Function.comp_def]

/-- The Mahler measure does not change when the variables of `P` are renamed by an injective
map. -/
@[simp]
theorem mahlerMeasure_rename {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℂ) :
    mahlerMeasure (rename f P) = mahlerMeasure P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rw [mahlerMeasure_of_ne_zero hP, mahlerMeasure_of_ne_zero ((map_ne_zero_iff _
    (rename_injective f hf)).2 hP), logMahlerMeasure_rename hf]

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

/-- A one-variable polynomial `p`, read as the polynomial `p(xᵢ)` in the single variable `xᵢ` of
`ℂ[xⱼ : j ∈ σ]`, has Mathlib's one-variable Mahler measure `M(p)`. -/
@[simp]
theorem mahlerMeasure_polynomial_aeval_X (i : σ) (p : Polynomial ℂ) :
    mahlerMeasure (Polynomial.aeval (X i : MvPolynomial σ ℂ) p) = p.mahlerMeasure := by
  -- `p(xᵢ)` is the renaming `() ↦ i` of `p` read in the variables `Unit`.
  have h : Polynomial.aeval (X i : MvPolynomial σ ℂ) = (rename fun _ : Unit ↦ i).comp
      ((uniqueAlgEquiv ℂ Unit).symm : Polynomial ℂ →ₐ[ℂ] MvPolynomial Unit ℂ) :=
    Polynomial.algHom_ext <| by
      simp [(AlgEquiv.symm_apply_eq _).2 (uniqueAlgEquiv_X (R := ℂ) ()).symm]
  rw [h, AlgHom.comp_apply, mahlerMeasure_rename (fun _ _ _ ↦ rfl),
    (logMahlerMeasure_eq_polynomial _).2, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

/-- A one-variable polynomial `p`, read as the polynomial `p(xᵢ)` in the single variable `xᵢ` of
`ℂ[xⱼ : j ∈ σ]`, has Mathlib's one-variable logarithmic Mahler measure `m(p)`. -/
@[simp]
theorem logMahlerMeasure_polynomial_aeval_X (i : σ) (p : Polynomial ℂ) :
    logMahlerMeasure (Polynomial.aeval (X i : MvPolynomial σ ℂ) p) = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_mahlerMeasure, mahlerMeasure_polynomial_aeval_X,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]

/-- The Mahler measure of a polynomial of degree at most one in a single variable `xᵢ`:
`M(a xᵢ + b) = max ‖a‖ ‖b‖`. -/
@[simp]
theorem mahlerMeasure_C_mul_X_add_C (i : σ) (a b : ℂ) :
    mahlerMeasure (C a * X i + C b : MvPolynomial σ ℂ) = max ‖a‖ ‖b‖ := by
  rw [show C a * X i + C b = Polynomial.aeval (X i : MvPolynomial σ ℂ)
    (Polynomial.C a * Polynomial.X + Polynomial.C b) by simp, mahlerMeasure_polynomial_aeval_X,
    Polynomial.mahlerMeasure_C_mul_X_add_C]

/-- The logarithmic Mahler measure of a polynomial of degree at most one in a single variable
`xᵢ`: `m(a xᵢ + b) = log (max ‖a‖ ‖b‖)`. -/
@[simp]
theorem logMahlerMeasure_C_mul_X_add_C (i : σ) (a b : ℂ) :
    logMahlerMeasure (C a * X i + C b : MvPolynomial σ ℂ) = Real.log (max ‖a‖ ‖b‖) := by
  rw [logMahlerMeasure_eq_log_mahlerMeasure, mahlerMeasure_C_mul_X_add_C]

end MvPolynomial
