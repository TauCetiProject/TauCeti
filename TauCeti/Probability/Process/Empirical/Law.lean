/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.Empirical.Measure
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Log.ERealExp
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The law of the empirical measure of independent observations

For a measure `μ`, usually a probability measure, `empiricalLaw μ n` is the law of the empirical
measure of `n + 1` independent observations with law `μ`. It is a measure on the space of
probability measures.

## Main definitions

* `TauCeti.Probability.empiricalLaw μ n`: the law of the empirical measure.

## Main results

* `ProbabilityTheory.iIndepFun.map_empiricalMeasure`: the empirical measure of the first `n + 1`
  terms of a sequence of independent random variables with common law `μ` has the law
  `empiricalLaw μ n`.
* `TauCeti.Probability.lintegral_exp_card_mul_lintegral_empiricalMeasureOfFintype`: for
  independent observations and `V` with values in `[0, ∞]`, the exponential moment of the sum of
  the values of `V` is a power of the exponential moment of `V`.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (1998),
  §6.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The law of the empirical measure of `n + 1` independent observations with law `μ`. -/
noncomputable def empiricalLaw (μ : Measure α) (n : ℕ) : Measure (ProbabilityMeasure α) :=
  (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype

theorem empiricalLaw_def (μ : Measure α) (n : ℕ) :
    empiricalLaw μ n = (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype :=
  (rfl)

instance isProbabilityMeasure_empiricalLaw [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (empiricalLaw μ n) :=
  (Measure.isProbabilityMeasure_map_iff
    measurable_empiricalMeasureOfFintype.aemeasurable).2 inferInstance

/-- For independent observations with law `μ` and a function `V` with values in `[0, ∞]`, the
exponential moment of the sum of the observed values, written as a multiple of the integral of `V`
against the empirical measure, is a power of the exponential moment of `V`. -/
theorem lintegral_exp_card_mul_lintegral_empiricalMeasureOfFintype [SigmaFinite μ] {V : α → ℝ≥0∞}
    (hV : AEMeasurable V μ) (κ : Type*) [Fintype κ] [Nonempty κ] :
    ∫⁻ x, EReal.exp (Fintype.card κ * ∫⁻ y, V y ∂(empiricalMeasureOfFintype x : Measure α) : ℝ≥0∞)
      ∂Measure.pi (fun _ : κ ↦ μ) = (∫⁻ y, EReal.exp (V y) ∂μ) ^ Fintype.card κ := by
  obtain ⟨g, hg, hVg⟩ := hV
  have hdirac : ∀ᵐ y ∂μ, V =ᵐ[Measure.dirac y] g :=
    Measure.ae_ae_of_ae_bind Measure.measurable_dirac.aemeasurable
      (by rw [Measure.bind_dirac]; exact hVg)
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ μ),
      V =ᵐ[(empiricalMeasureOfFintype x : Measure α)] g := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : κ ↦ μ) (i := i)).eventually hdirac] with x hx
    rw [empiricalMeasureOfFintype_toMeasure]
    exact ae_finsetSum_measure_iff.2 fun i _ ↦ Measure.ae_smul_measure (hx i) _
  calc ∫⁻ x, EReal.exp (Fintype.card κ *
          ∫⁻ y, V y ∂(empiricalMeasureOfFintype x : Measure α) : ℝ≥0∞) ∂Measure.pi (fun _ : κ ↦ μ)
      = ∫⁻ x, ∏ i, EReal.exp (g (x i)) ∂Measure.pi (fun _ : κ ↦ μ) := by
        refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
        dsimp only
        rw [lintegral_congr_ae hx, lintegral_empiricalMeasureOfFintype hg,
          ENNReal.mul_inv_cancel_left (by simp) (by simp), ← TauCeti.EReal.exp_sum]
        congr 1
        exact map_sum (⟨⟨(↑), EReal.coe_ennreal_zero⟩, EReal.coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal)
          (fun i ↦ g (x i)) Finset.univ
    _ = (∫⁻ y, EReal.exp (g y) ∂μ) ^ Fintype.card κ := by
        rw [lintegral_fintype_prod_eq_prod _ fun _ ↦
          hg.coe_ereal_ennreal.ereal_exp, Finset.prod_const, Finset.card_univ]
    _ = (∫⁻ y, EReal.exp (V y) ∂μ) ^ Fintype.card κ := by
        congr 1
        exact lintegral_congr_ae (hVg.symm.fun_comp fun v : ℝ≥0∞ ↦ EReal.exp v)

/-- The empirical measure of the first `n + 1` terms of a sequence of independent random variables
with common law `μ` has the law `empiricalLaw μ n`. -/
theorem _root_.ProbabilityTheory.iIndepFun.map_empiricalMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → α} (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hμ : ∀ i, P.map (X i) = μ) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) = empiricalLaw μ n := by
  have := h.isProbabilityMeasure
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (n + 1) ↦ hX i)).1
    (h.precomp Fin.val_injective)
  simp_rw [hμ] at hpi
  rw [empiricalLaw_def, ← hpi, AEMeasurable.map_map_of_aemeasurable
    measurable_empiricalMeasureOfFintype.aemeasurable (.of_eval fun i : Fin (n + 1) ↦ hX i)]
  simp_rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
  rfl

end TauCeti.Probability
