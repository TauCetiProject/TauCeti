/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Integrability with a power of the Japanese bracket

For any measure, integrability with weight `(1 + ‖x‖²)⁻ᵏ` implies local integrability and
persists when `k` increases. For additive Haar measure in finite dimension, a sufficiently
large `k` makes a locally integrable function of polynomial growth integrable with this weight.
For `log ‖x‖` it suffices that `2k` exceed the dimension.
On the line this gives the weight `(1 + x²)⁻¹` for the primitive of the principal value of `1/x`.
-/

public section

open Filter MeasureTheory Module

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {k l : ℕ}

namespace MeasureTheory.Integrable

/-- Integrability after division by a power of `1 + ‖x‖²` persists for larger powers. -/
theorem inv_one_add_norm_sq_pow_smul_of_le [OpensMeasurableSpace E]
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) (hkl : k ≤ l) :
    Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ l)⁻¹ • g x) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have h := hg.bdd_smul (φ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ m)⁻¹) 1 (by fun_prop)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply', smul_smul, pow_add, mul_inv_rev]

/-- A function integrable after division by a power of `1 + ‖x‖²` is locally integrable. -/
theorem locallyIntegrable_of_inv_one_add_norm_sq_pow_smul [OpensMeasurableSpace E]
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) :
    LocallyIntegrable g μ := by
  have h := hg.integrableOn.locallyIntegrableOn.continuousOn_smul_of_isOpen
    (g := fun x ↦ (1 + ‖x‖ ^ 2) ^ k) isOpen_univ (by fun_prop)
  exact (locallyIntegrableOn_univ.mp h).congr
    (.of_forall fun x ↦ smul_inv_smul₀ (by positivity : (1 + ‖x‖ ^ 2) ^ k ≠ 0) _)

end MeasureTheory.Integrable

/-- For additive Haar measure on a finite-dimensional space, the logarithm of the norm is
integrable against `(1 + ‖x‖²)^(-r/2)` for `r > dim E`.
The singularity at zero is locally integrable, and the logarithm grows more slowly at infinity
than any positive power of the norm. -/
theorem TauCeti.integrable_log_norm_mul_rpow_neg_one_add_norm_sq [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : (finrank ℝ E : ℝ) < r) :
    Integrable (fun x ↦ Real.log ‖x‖ * (1 + ‖x‖ ^ 2) ^ (-r / 2)) μ := by
  obtain ⟨p, hp, hpr⟩ := exists_between (sub_pos.mpr hr)
  have hloc := TauCeti.locallyIntegrable_log_norm (μ := μ)
  have hw : Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2)) :=
    (by fun_prop : Continuous (fun x : E ↦ 1 + ‖x‖ ^ 2)).rpow_const fun _ ↦ .inl (by positivity)
  have hint := TauCeti.integrable_norm_rpow_mul_rpow_neg_one_add_norm_sq μ hp.le
    (show (finrank ℝ E : ℝ) + p < r by linarith)
  exact (hloc.mul_continuous hw).integrable_of_isBigO_cocompact
    (((isLittleO_log_rpow_atTop hp).isBigO.comp_tendsto tendsto_norm_cocompact_atTop).mul
      (Asymptotics.isBigO_refl _ _)) (hint.integrableAtFilter _)
