/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# A quadratic bound for the relative entropy of eventwise close measures

The entropy integrand satisfies `klFun x ≤ (x - 1) ^ 2` on `[0, ∞)`, the pointwise step of the
bound of the relative entropy by the `χ²` divergence. Hence a finite measure `μ` and a
probability measure `ν` with `|μ A - ν A| ≤ δ ν A` for every measurable `A`, that is, with
density `dμ/dν` in `[1 - δ, 1 + δ]`, satisfy `klDiv μ ν ≤ δ ^ 2`.

## Main results

* `MeasureTheory.Measure.klDiv_le_ofReal_sq_of_abs_measureReal_sub_le`: `klDiv μ ν ≤ δ ^ 2` if
  `|μ A - ν A| ≤ δ ν A` for all measurable `A`.

The proofs are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Learning/Privacy/Basic.lean`.
-/

public section

open MeasureTheory InformationTheory TauCeti

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- If a finite measure `μ` and a probability measure `ν` satisfy `|μ A - ν A| ≤ δ ν A`
for every measurable set `A`, then
`klDiv μ ν ≤ δ²`: the density of `μ` with respect to `ν` lies in `[1 - δ, 1 + δ]`. -/
theorem klDiv_le_ofReal_sq_of_abs_measureReal_sub_le (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ δ * ν.real A) :
    klDiv μ ν ≤ ENNReal.ofReal (δ ^ 2) := by
  have hδ : 0 ≤ δ := by simpa using (abs_nonneg _).trans (h Set.univ MeasurableSet.univ)
  have hle : μ ≤ ENNReal.ofReal (1 + δ) • ν := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := μ),
      ← ofReal_measureReal (μ := ν), ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h A hA)).2])
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hup := Measure.rnDeriv_le_of_le_smul hle
  have hlow : ∀ᵐ x ∂ν, ENNReal.ofReal (1 - δ) ≤ μ.rnDeriv ν x :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      fun A hA _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' hac hA, setLIntegral_const,
          ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
          ← ENNReal.ofReal_mul' measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h A hA)).1])
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal (δ ^ 2) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hup, hlow] with x hx1 hx2
        refine ENNReal.ofReal_le_ofReal ?_
        have hne : μ.rnDeriv ν x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx1
        have hu : (μ.rnDeriv ν x).toReal ≤ 1 + δ :=
          ENNReal.toReal_le_of_le_ofReal (by linarith) hx1
        have hl : 1 - δ ≤ (μ.rnDeriv ν x).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hne).mp hx2
        refine (klFun_le_sq_sub_one ENNReal.toReal_nonneg).trans ?_
        nlinarith
    _ = ENNReal.ofReal (δ ^ 2) := by simp

end MeasureTheory.Measure
