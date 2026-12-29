/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Process.Empirical.Measure
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Log.ERealExp
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The law of the empirical measure of independent observations

For a measure `μ`, `μ.empiricalLaw n` is the image of the product measure of `n + 1` copies of `μ`
under the map that sends a point of the product to the empirical measure of its coordinates. It is a
measure on the space of probability measures. If `μ` is a probability measure, it is the law of the
empirical measure of `n + 1` independent observations with law `μ`.

## Main definitions

* `MeasureTheory.Measure.empiricalLaw μ n`: the image of the product measure under the empirical
  measure.

## Main results

* `ProbabilityTheory.iIndepFun.hasLaw_empiricalMeasureOfFintype`: the empirical measure of `n + 1`
  independent random variables with common law `μ` has the law `μ.empiricalLaw n`.
* `ProbabilityTheory.iIndepFun.hasLaw_empiricalMeasure`: the same for the first `n + 1` terms of a
  sequence.
* `AEMeasurable.lintegral_exp_card_mul_lintegral_empiricalMeasureOfFintype`: under a product of
  copies of `μ`, the exponential moment of the sum of the values of `V` with values in `[0, ∞]` is a
  power of the exponential moment of `V` under `μ`.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (1998),
  §6.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The image of the product measure of `n + 1` copies of `μ` under the empirical measure of the
coordinates. For a probability measure `μ` this is the law of the empirical measure of `n + 1`
independent observations with law `μ`. -/
noncomputable def _root_.MeasureTheory.Measure.empiricalLaw (μ : Measure α) (n : ℕ) :
    Measure (ProbabilityMeasure α) :=
  (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype

theorem _root_.MeasureTheory.Measure.empiricalLaw_def (μ : Measure α) (n : ℕ) :
    μ.empiricalLaw n = (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype :=
  (rfl)

/-- The empirical measure of one observation is the Dirac measure at the observed value. -/
@[simp]
theorem _root_.MeasureTheory.Measure.empiricalLaw_zero (μ : Measure α) :
    μ.empiricalLaw 0 = μ.map diracProba := by
  have h : (empiricalMeasureOfFintype : (Fin 1 → α) → ProbabilityMeasure α) =
      diracProba ∘ MeasurableEquiv.funUnique (Fin 1) α := by
    funext x
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp [empiricalMeasureOfFintype_toMeasure, diracProba]
  have hd : Measurable (diracProba : α → ProbabilityMeasure α) :=
    Measure.measurable_dirac.subtype_mk
  rw [Measure.empiricalLaw_def]
  -- The index type `Fin (0 + 1)` is `Fin 1`.
  change (Measure.pi fun _ : Fin 1 ↦ μ).map empiricalMeasureOfFintype = _
  rw [h, ← Measure.map_map hd (MeasurableEquiv.measurable _)]
  exact congrArg (Measure.map diracProba) (measurePreserving_funUnique μ (Fin 1)).map_eq

instance isFiniteMeasure_empiricalLaw [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (μ.empiricalLaw n) := by
  rw [Measure.empiricalLaw_def]
  infer_instance

instance isProbabilityMeasure_empiricalLaw [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (μ.empiricalLaw n) :=
  (Measure.isProbabilityMeasure_map_iff
    measurable_empiricalMeasureOfFintype.aemeasurable).2 inferInstance

/-- Under a finite product of copies of `μ`, the exponential moment of the sum of the values of a
function `V` with values in `[0, ∞]` is a power of the exponential moment of `V` under `μ`. The sum
is written as a multiple of the integral of `V` against the empirical measure. -/
theorem _root_.AEMeasurable.lintegral_exp_card_mul_lintegral_empiricalMeasureOfFintype
    [SigmaFinite μ] {V : α → ℝ≥0∞} (hV : AEMeasurable V μ) (κ : Type*) [Fintype κ] [Nonempty κ] :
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

/-- The empirical measure of `n + 1` independent random variables with common law `μ` has the law
`μ.empiricalLaw n`. -/
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_empiricalMeasureOfFintype {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin (n + 1) → Ω → α} (h : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) :
    HasLaw (fun ω ↦ empiricalMeasureOfFintype fun i ↦ X i ω) (μ.empiricalLaw n) P :=
  (hasLaw_map measurable_empiricalMeasureOfFintype.aemeasurable).fun_comp (h.hasLaw_pi hX)

/-- The empirical measure of the first `n + 1` terms of a sequence of independent random variables
with common law `μ` has the law `μ.empiricalLaw n`. -/
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_empiricalMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α} (h : iIndepFun X P) (n : ℕ)
    (hX : ∀ i ≤ n, HasLaw (X i) μ P) :
    HasLaw (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) (μ.empiricalLaw n) P := by
  simp_rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
  exact (h.precomp Fin.val_injective).hasLaw_empiricalMeasureOfFintype fun i ↦
    hX i (Nat.lt_succ_iff.1 i.is_lt)

end TauCeti.Probability
