/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerMass

/-!
# Full support does not suffice for Gromov–Hausdorff convergence

Give a unit-spaced pair masses 1 − w and w, where 0 < w ≤ 1/2. Its Gromov–Prokhorov
distance to a point mass is exactly w. Along the geometric weights tending to zero, every
law still has full support and the underlying carriers stay a fixed positive GH distance apart.
-/

public section

open MeasureTheory Set TauCeti GromovHausdorff
open scoped ENNReal

namespace TauCeti.Examples.GromovProkhorov


/-- Two atoms, with the smaller component carrying weight w. -/
noncomputable def law {X : Type*} [MeasurableSpace X] (a b : X) (w : ℝ≥0∞) : Measure X :=
  (1 - w) • Measure.dirac a + w • Measure.dirac b

private theorem gp_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (a b : X) {w : ℝ≥0∞} (hw : 0 < w) (hw₁ : w ≤ 1) :
    gromovProkhorovEDist (law a b w) (Measure.dirac ()) ≤ w := by
  apply gromovProkhorovEDist_le_of_isMetricCoupling (isMetricCoupling_edist_add_edist a ())
  · intro A hA
    by_cases ha : a ∈ A
    · have hmem : () ∈ {y : Unit | ∃ x ∈ A, edist a x + edist () y < w} :=
        ⟨a, ha, by simpa using hw⟩
      simp only [law, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem hmem, Measure.dirac_apply_of_mem ha, mul_one]
      calc
        _ ≤ (1 - w) + w := by
          by_cases hb : b ∈ A <;> simp [Measure.dirac_apply' _ hA, hb]
        _ ≤ _ := by gcongr; exact tsub_le_self
    · simp [law, Measure.dirac_apply' _ hA, ha]
      by_cases hb : b ∈ A <;> simp [hb]
  · intro C hC
    by_cases hc : () ∈ C
    · have hmem : a ∈ {x : X | ∃ y ∈ C, edist a x + edist () y < w} :=
        ⟨(), hc, by simpa using hw⟩
      rw [Measure.dirac_apply_of_mem hc]
      refine (tsub_add_cancel_of_le hw₁).ge.trans ?_
      gcongr
      simp only [law, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem hmem, mul_one]
      exact le_self_add
    · simp [Measure.dirac_apply' _ hC, hc]


/-- The metric induced from the natural-number coordinates places the two points one unit apart. -/
local instance unitPairMetric : MetricSpace (Fin 2) :=
  MetricSpace.induced Fin.val Fin.val_injective inferInstance

/-- The GP distance equals the lighter atom’s mass for a unit-spaced pair. -/
theorem finite_gp_eq {w : ℝ≥0∞} (hw : 0 < w) (hs : w + w ≤ 1) :
    gromovProkhorovEDist (law (0 : Fin 2) 1 w) (Measure.dirac ()) = w := by
  have hw₁ : w ≤ 1 := le_self_add.trans hs
  have h : w ≤ 1 - w :=
    (ENNReal.le_sub_iff_add_le_left (hw₁.trans_lt ENNReal.one_lt_top).ne hw₁).mpr hs
  apply le_antisymm (gp_le _ _ hw hw₁)
  apply le_gromovProkhorovEDist_dirac_of_two_atoms _ (0 : Fin 2) 1
  · simpa [law] using h
  · simp [law]
  · convert hs using 1
    change edist (0 : ℕ) 1 = 1
    norm_num [edist_dist, Nat.dist_eq]

/-- Both points are in the support whenever both weights are positive. -/
theorem finite_law_support {w : ℝ≥0∞} (hw : 0 < w) (hw₁ : w < 1) :
    (law (0 : Fin 2) 1 w).support = univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  have hx : x ∈ U := mem_of_mem_nhds hU
  fin_cases x
  · change (0 : Fin 2) ∈ U at hx
    exact lt_of_lt_of_le (tsub_pos_of_lt hw₁) <| by
      simp only [law, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hx, mul_one]
      exact
        (le_self_add : 1 - w ≤ 1 - w + w * (Measure.dirac (1 : Fin 2)) U)
  · change (1 : Fin 2) ∈ U at hx
    exact lt_of_lt_of_le hw <| by
      simp only [law, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hx, mul_one]
      exact
        (le_add_self : w ≤ (1 - w) * (Measure.dirac (0 : Fin 2)) U + w)

/-- The two-point carrier stays a fixed positive GH distance from a singleton. -/
theorem finite_gh_pos : 0 < ghDist (Fin 2) Unit := by
  rw [ghDist, dist_pos, ne_eq, toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  rintro ⟨e⟩
  have h := e.injective (Subsingleton.elim (e 0) (e 1))
  exact Fin.zero_ne_one h

private theorem law_prob {X : Type*} [MeasurableSpace X] (a b : X) {w : ℝ≥0∞} (hw : w ≤ 1) :
    IsProbabilityMeasure (law a b w) :=
  ⟨by simp [law, tsub_add_cancel_of_le hw]⟩

/-- At every exponent, the law has full support and its GP distance is the geometric weight. -/
theorem geometric_example (n : ℕ) :
    let w := (2⁻¹ : ℝ≥0∞) ^ (n + 1)
    IsProbabilityMeasure (law (0 : Fin 2) 1 w) ∧ (law (0 : Fin 2) 1 w).support = univ ∧
      gromovProkhorovEDist (law (0 : Fin 2) 1 w) (Measure.dirac ()) = w := by
  dsimp only
  have hw : (0 : ℝ≥0∞) < 2⁻¹ ^ (n + 1) := pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
  have hb : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 2⁻¹ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' (by norm_num) _)
  have hc : (2⁻¹ : ℝ≥0∞) < 1 := by norm_num
  refine ⟨law_prob _ _ (hb.trans hc.le), finite_law_support hw (hb.trans_lt hc),
    finite_gp_eq hw ((add_le_add hb hb).trans ?_)⟩
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]

/-- The sequence converges in GP distance to the singleton law. -/
theorem geometric_gp_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ gromovProkhorovEDist
      (law (0 : Fin 2) 1 ((2⁻¹ : ℝ≥0∞) ^ (n + 1))) (Measure.dirac ()))
      Filter.atTop (nhds 0) := by
  simp_rw [(geometric_example _).2.2]
  exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
    (Filter.tendsto_add_atTop_nat 1)

end TauCeti.Examples.GromovProkhorov
