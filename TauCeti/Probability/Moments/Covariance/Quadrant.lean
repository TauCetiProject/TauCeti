/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Moments.Covariance.Hoeffding

/-!
# Independence under positive quadrant dependence

Two real random variables are positively quadrant dependent (PQD) when every closed lower
quadrant has at least as much mass under their joint law as under the product of their
marginal laws.

`MeasureTheory.Integrable.indepFun_of_pqd_of_covariance_eq_zero` shows that for such a pair
under a zero or probability measure, zero covariance implies independence if the variables
and their product are integrable. The marginal laws may have atoms.

## References

* The independence criterion for positively quadrant dependent variables with zero covariance
  and its proof via Hoeffding's identity and right continuity follow E. L. Lehmann,
  *Some concepts of dependence*, Ann. Math. Statist. 37 (1966), 1137–1153, Lemma 3.
* The covariance identity used here is `TauCeti.hoeffding_covariance`. See P. Embrechts,
  A. McNeil and D. Straumann, *Correlation and dependency in risk management: properties
  and pitfalls* (1998), equation (17), attributed there to Hoeffding (1940).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- Positively quadrant dependent real random variables under a zero or probability measure are
independent if both variables and their product are integrable and their covariance is zero. -/
theorem MeasureTheory.Integrable.indepFun_of_pqd_of_covariance_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hXY : Integrable (X * Y) P)
    (hpqd : ∀ x y : ℝ,
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y} ≤ P.real {ω | X ω ≤ x ∧ Y ω ≤ y})
    (hcov : cov[X, Y; P] = 0) :
    IndepFun X Y P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp [indepFun_iff_measure_inter_preimage_eq_mul]
  obtain ⟨hint, heq⟩ := TauCeti.hoeffding_covariance hX hY hXY
  have hae := (integral_eq_zero_iff_of_nonneg (fun p : ℝ × ℝ ↦ sub_nonneg.mpr (hpqd p.1 p.2))
    hint).mp (heq.symm.trans hcov)
  simp only [EventuallyEq, Pi.zero_apply, sub_eq_zero] at hae
  refine hX.aemeasurable.indepFun_of_measureReal_le_le_eq_mul hY.aemeasurable fun x y ↦ ?_
  -- Approach the corner from its open upper quadrant, avoiding the exceptional null set.
  have hpair := (((cdf (P.map X)).right_continuous x).prodMap
    ((cdf (P.map Y)).right_continuous y)).mono
      (Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self)
  have hlim := hpair.fst.tendsto.mul hpair.snd.tendsto
  have hne : (𝓝[Ioi x ×ˢ Ioi y] (x, y) ⊓ ae volume).NeBot :=
    (isOpen_Ioi.prod isOpen_Ioi).neBot_nhdsWithin_inf_ae (by simp [closure_prod_eq])
  simp only [Prod.map_fst, Prod.map_snd,
    P.cdf_map X hX.aemeasurable, P.cdf_map Y hY.aemeasurable,
    ← Iic_def, preimage_ofPred_eq] at hlim
  refine le_antisymm (ge_of_tendsto (hx := hne) (hlim.mono_left inf_le_left) ?_) (hpqd x y)
  filter_upwards [mem_inf_of_left self_mem_nhdsWithin, mem_inf_of_right hae] with p hp he
  rw [← he]
  exact measureReal_mono fun ω hω ↦ ⟨hω.1.trans hp.1.le, hω.2.trans hp.2.le⟩
