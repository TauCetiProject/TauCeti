/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply

/-!
# Predictable operator fields on finite martingale differences

Applying a predictable operator field to a finite Lᵖ difference sequence preserves local
centering and Lᵖ membership. Each fixed-vector evaluation must be strongly measurable at
the preceding level. Essential bounds may have exceptional sets depending on the vector
and may differ between the finitely many times. No operator-norm measurability is required.

The result applies at every exponent, including zero and infinity: local integrability
comes from the difference-sequence hypothesis rather than from the exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5 and 4.4.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ} {d : Fin n → Ω → E}

/-- Predictable operator fields with orbitwise essential bounds preserve finite Lᵖ
martingale difference sequences. The bound and its null sets may depend on the time,
and the null sets may also depend on the fixed input vector. -/
theorem LpDifferences.clm_apply_of_forall (hd : LpDifferences μ F p d)
    {A : Fin n → Ω → E →L[ℝ] Y}
    (hA : ∀ i x, StronglyMeasurable[F i.val] fun ω ↦ A i ω x)
    (hK : ∀ i, ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖A i ω x‖ ≤ K * ‖x‖) :
    LpDifferences μ F p (fun i ω ↦ A i ω (d i ω)) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hd' := lpDifferences_iff.mp hd
  rw [lpDifferences_iff]
  intro i
  obtain ⟨K, hKi⟩ := hK i
  have hAm (x : E) : AEStronglyMeasurable (fun ω ↦ A i ω x) μ :=
    ((hA i x).mono (F.le i.val)).aestronglyMeasurable
  have hsig : SigmaIntegrable (F i.val) (d i) μ :=
    sigmaIntegrable_def.mpr ⟨spanningSets (μ.trim (F.le i.val)),
      measurableSet_spanningSets _, iUnion_spanningSets _,
      fun k ↦ ((hd' i).2.2 _ (measurableSet_spanningSets _ k)
        (measure_spanningSets_trim_lt_top (F.le i.val) μ k)).1⟩
  have hc := (hd.isRelativeCondExp i).clm_apply_of_forall hsig (hA i)
  have had : AEStronglyMeasurable[F (i.val + 1)] (fun ω ↦ A i ω (d i ω)) μ := by
    obtain ⟨v, hv, hdv⟩ := (hd' i).1
    exact ⟨fun ω ↦ A i ω (v ω), hv.clm_apply_of_forall
      (fun x ↦ (hA i x).mono (F.mono i.val.le_succ)),
      hdv.mono fun ω hω ↦ congrArg (A i ω) hω⟩
  refine ⟨had, (hd' i).2.1.clm_apply_of_forall hAm hKi, fun s hs hμs ↦ ?_⟩
  have hi : IntegrableOn (fun ω ↦ A i ω (d i ω)) s μ :=
    memLp_one_iff_integrable.mp <| (memLp_one_iff_integrable.mpr
      ((hd' i).2.2 s hs hμs).1).clm_apply_of_forall
        (fun x ↦ (hAm x).restrict) (fun x ↦ ae_restrict_of_ae (hKi x))
  exact ⟨hi, by simpa only [Pi.zero_apply, map_zero, integral_zero] using
    (hc.setIntegral_eq_of_integrableOn hs hi).symm⟩

end TauCeti
