/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Finite products of the multiplicative Haar measure `dt / t`

On `ι → ℝ` for a finite index type `ι`, the product measure `Measure.pi (fun _ : ι ↦ multHaar)`
is Lebesgue measure on the positive orthant `(0, ∞)^ι` weighted by the product density
`x ↦ ∏ i, (x i)⁻¹` (`TauCeti.pi_multHaar_eq_withDensity`). Consequently, lower integration over
`(0, ∞)^ι` against `volume` and against `Measure.pi (fun _ : ι ↦ multHaar)` convert into one
another by the Jacobian factor `∏ i, x i` (`TauCeti.lintegral_pi_multHaar_eq_setLIntegral`,
`TauCeti.setLIntegral_pi_Ioi_eq_lintegral_pi_multHaar`), and positive diagonal dilations
`x ↦ c • x` preserve the product measure (`TauCeti.measurePreserving_smul_pi_multHaar`).

## Main results

* `TauCeti.pi_multHaar_eq_withDensity`: `Measure.pi (fun _ ↦ multHaar)` as a density with respect
  to `volume` restricted to `(0, ∞)^ι`.
* `TauCeti.lintegral_pi_multHaar_eq_setLIntegral`: lower integral against
  `Measure.pi (fun _ ↦ multHaar)` as a lower integral over `(0, ∞)^ι` with weight `∏ i, (x i)⁻¹`.
* `TauCeti.setLIntegral_pi_Ioi_eq_lintegral_pi_multHaar`: lower integral over `(0, ∞)^ι` as a
  lower integral against `Measure.pi (fun _ ↦ multHaar)` with weight `∏ i, x i`.
* `TauCeti.measurePreserving_smul_pi_multHaar`: positive diagonal dilations `x ↦ c • x` preserve
  `Measure.pi (fun _ ↦ multHaar)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A finite product of copies of `dt / t` is Lebesgue measure on the positive orthant `(0, ∞)^ι`
weighted by the product density `x ↦ ∏ i, (x i)⁻¹`. -/
theorem pi_multHaar_eq_withDensity (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ multHaar) =
      (volume.restrict (Set.univ.pi fun _ : ι ↦ Ioi (0 : ℝ))).withDensity
        fun x ↦ ∏ i : ι, ENNReal.ofReal (x i)⁻¹ := by
  rw [volume_pi, Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi),
    ← pi_withDensity (fun _ : ι ↦ volume.restrict (Ioi (0 : ℝ)))
      (fun _ ↦ measurable_inv.ennreal_ofReal)]
  simp only [multHaar_def]

/-- Lower integration against `Measure.pi (fun _ : ι ↦ multHaar)` is lower integration over
`(0, ∞)^ι` weighted by `∏ i, (x i)⁻¹`, with no measurability hypothesis on `g`. -/
theorem lintegral_pi_multHaar_eq_setLIntegral {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, g x ∂Measure.pi (fun _ : ι ↦ multHaar) =
      ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)),
        (∏ i : ι, ENNReal.ofReal (x i)⁻¹) * g x := by
  have hm : Measurable (fun x : ι → ℝ ↦ ∏ i : ι, ENNReal.ofReal (x i)⁻¹) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_inv.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [pi_multHaar_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Lower integration over `(0, ∞)^ι` is integration against `Measure.pi (fun _ : ι ↦ multHaar)`
weighted by `∏ i, x i`, with no measurability hypothesis on `g`. -/
theorem setLIntegral_pi_Ioi_eq_lintegral_pi_multHaar {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)), g x =
      ∫⁻ x, (∏ i : ι, ENNReal.ofReal (x i)) * g x ∂Measure.pi fun _ : ι ↦ multHaar := by
  rw [lintegral_pi_multHaar_eq_setLIntegral]
  refine setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi) fun x hx ↦ ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ ↦ by
    have hi := hx i (mem_univ i)
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hi.le), inv_mul_cancel₀ hi.ne', ENNReal.ofReal_one],
    one_mul]

/-- Positive diagonal dilations `x ↦ c • x` (`0 < c`) preserve the product multiplicative Haar
measure `Measure.pi (fun _ : ι ↦ multHaar)`. -/
theorem measurePreserving_smul_pi_multHaar {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : ι → ℝ ↦ c • x)
      (Measure.pi fun _ : ι ↦ multHaar) (Measure.pi fun _ : ι ↦ multHaar) :=
  measurePreserving_pi _ _ fun _ ↦ ⟨measurable_const_mul c, map_multHaar_mul_left hc⟩

end TauCeti
