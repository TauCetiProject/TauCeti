/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Rotation averages on the circle

We read the circle `ℝ / ℤ` in the chart `[0, 1)`, with Lebesgue measure restricted to `[0, 1)`.
For `m : ℕ` the rotation average `TauCeti.rotationAverage m u` of a function `u : ℝ → E`
averages the `m` translates of `u` by the multiples of `1 / m`, reduced modulo one:
`t ↦ m⁻¹ • ∑_{j < m} u (fract (t + j / m))`. Jessen's theorem states that these averages
converge to the mean of `u`. This file proves the convergence in `Lᵖ` for finite `p`, which holds
along every sequence of orders tending to infinity. Almost everywhere convergence along
successively divisible orders, where the averages are conditional expectations onto the sets
invariant under the corresponding rotations, is not treated here.

The main results are:

* `TauCeti.measurePreserving_fract_add_restrict_Ico`: rotation of `[0, 1)` by any real `s`,
  `t ↦ fract (t + s)`, preserves Lebesgue measure on `[0, 1)`.
* `TauCeti.eLpNorm_rotationAverage_le`: every rotation average is a contraction on `Lᵖ` for
  `1 ≤ p ≤ ∞`, Banach-valued; `TauCeti.rotationAverage_const` shows the bound is attained by
  every constant function when `m ≠ 0`.
* `Function.Periodic.tendstoUniformly_rotationAverage`: for a continuous function of period
  one the rotation averages are Riemann sums and converge uniformly to its integral over a period.
* `MeasureTheory.MemLp.exists_periodic_continuous_eLpNorm_sub_le`: continuous functions of
  period one are dense in `Lᵖ([0, 1))` for finite `p`.
* `TauCeti.tendsto_eLpNorm_rotationAverage_sub_integral`: for `1 ≤ p < ∞` and every
  `u ∈ Lᵖ([0, 1); E)` the rotation averages converge to the mean of `u` in `Lᵖ` as the order
  tends to infinity, with no divisibility condition on the orders.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Example 3.3.6 (Jessen's theorem).
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rotation of the circle `ℝ / ℤ`, read in the chart `[0, 1)`, by any real `s` preserves
Lebesgue measure on `[0, 1)`. -/
theorem measurePreserving_fract_add_restrict_Ico (s : ℝ) :
    MeasurePreserving (fun t ↦ Int.fract (t + s)) (volume.restrict (Ico (0 : ℝ) 1))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
  have h := (measurePreserving_add_right volume s).restrict_preimage
    (measurableSet_Ioc (a := s) (b := s + 1))
  rw [preimage_add_const_Ioc, sub_self, add_sub_cancel_left,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  exact (measurePreserving_fract_restrict_Ioc s).comp h

/-- The **rotation average** of order `m` of `u : ℝ → E`, in the chart `[0, 1)` of the circle
`ℝ / ℤ`: the average of the `m` translates of `u` by the multiples of `1 / m`, reduced modulo one,
`t ↦ m⁻¹ • ∑_{j < m} u (fract (t + j / m))`. The empty average of order `0` is zero. -/
def rotationAverage (m : ℕ) (u : ℝ → E) (t : ℝ) : E :=
  (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, u (Int.fract (t + j / (m : ℝ)))

theorem rotationAverage_apply (m : ℕ) (u : ℝ → E) (t : ℝ) :
    rotationAverage m u t = (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, u (Int.fract (t + j / (m : ℝ))) :=
  (rfl)

theorem rotationAverage_def (m : ℕ) (u : ℝ → E) :
    rotationAverage m u =
      (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, fun t ↦ u (Int.fract (t + j / (m : ℝ))) := by
  ext t
  simp [rotationAverage_apply, Finset.sum_apply]

@[simp]
theorem rotationAverage_zero (u : ℝ → E) : rotationAverage 0 u = 0 := by
  ext t
  simp [rotationAverage_apply]

/-- A rotation average of nonzero order fixes the constant functions. -/
@[simp]
theorem rotationAverage_const {m : ℕ} (hm : m ≠ 0) (c : E) :
    rotationAverage m (fun _ ↦ c) = fun _ ↦ c := by
  ext t
  simp [rotationAverage_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hm]

theorem rotationAverage_add (m : ℕ) (u v : ℝ → E) :
    rotationAverage m (u + v) = rotationAverage m u + rotationAverage m v := by
  ext t
  simp [rotationAverage_apply, Finset.sum_add_distrib, smul_add]

theorem rotationAverage_sub (m : ℕ) (u v : ℝ → E) :
    rotationAverage m (u - v) = rotationAverage m u - rotationAverage m v := by
  ext t
  simp [rotationAverage_apply, Finset.sum_sub_distrib, smul_sub]

theorem rotationAverage_smul (m : ℕ) (c : ℝ) (u : ℝ → E) :
    rotationAverage m (c • u) = c • rotationAverage m u := by
  ext t
  simp [rotationAverage_apply, ← Finset.smul_sum, smul_comm c]

/-- For a function of period one the reduction modulo one in a rotation average can be dropped. -/
theorem _root_.Function.Periodic.rotationAverage_eq {g : ℝ → E} (hg : Periodic g 1) (m : ℕ)
    (t : ℝ) : rotationAverage m g t = (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, g (t + j / (m : ℝ)) := by
  have hfract (x : ℝ) : g (Int.fract x) = g x := by
    simpa [Int.self_sub_floor] using hg.sub_int_mul_eq (x := x) ⌊x⌋
  simp only [rotationAverage_apply, hfract]

/-- Rotation averages preserve `Lᵖ([0, 1))`. -/
theorem _root_.MeasureTheory.MemLp.rotationAverage {u : ℝ → E} {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict (Ico (0 : ℝ) 1))) (m : ℕ) :
    MemLp (TauCeti.rotationAverage m u) p (volume.restrict (Ico (0 : ℝ) 1)) := by
  rw [rotationAverage_def]
  exact (memLp_finsetSum' _ fun j _ ↦
    hu.comp_measurePreserving (measurePreserving_fract_add_restrict_Ico _)).const_smul _

/-- **Rotation averages are contractions** on `Lᵖ([0, 1); E)` for `1 ≤ p ≤ ∞`: each of the `m`
rotations preserves the `Lᵖ` norm. (The bound is trivial when `u` is not a.e. strongly
measurable, since then `eLpNorm u p = ∞`.) -/
theorem eLpNorm_rotationAverage_le {u : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) :
    eLpNorm (rotationAverage m u) p (volume.restrict (Ico (0 : ℝ) 1)) ≤
      eLpNorm u p (volume.restrict (Ico (0 : ℝ) 1)) := by
  by_cases hu : AEStronglyMeasurable u (volume.restrict (Ico (0 : ℝ) 1))
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hu]
    exact le_top
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [rotationAverage_def, eLpNorm_const_smul]
  calc ‖(m : ℝ)⁻¹‖ₑ * eLpNorm (∑ j ∈ Finset.range m, fun t ↦ u (Int.fract (t + j / (m : ℝ)))) p
          (volume.restrict (Ico (0 : ℝ) 1))
      ≤ ‖(m : ℝ)⁻¹‖ₑ * ∑ j ∈ Finset.range m,
          eLpNorm (fun t ↦ u (Int.fract (t + j / (m : ℝ)))) p (volume.restrict (Ico (0 : ℝ) 1)) :=
        mul_le_mul_right (eLpNorm_sum_le hp) _
    _ = ‖(m : ℝ)⁻¹‖ₑ * (m * eLpNorm u p (volume.restrict (Ico (0 : ℝ) 1))) := by
        simp_rw [← Function.comp_def u,
          eLpNorm_comp_measurePreserving hu (measurePreserving_fract_add_restrict_Ico _)]
        simp
    _ = eLpNorm u p (volume.restrict (Ico (0 : ℝ) 1)) := by
        rw [← mul_assoc, eNorm_inv (Nat.cast_ne_zero.2 hm), Real.eNorm_natCast,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m), one_mul]

/-- For a continuous function `g` of period one the rotation averages are Riemann sums of `g`
over a period, and they **converge uniformly** to the integral of `g` over `[0, 1)`. -/
theorem _root_.Function.Periodic.tendstoUniformly_rotationAverage [CompleteSpace E] {g : ℝ → E}
    (hg : Periodic g 1) (hc : Continuous g) :
    TendstoUniformly (fun m ↦ rotationAverage m g) (fun _ ↦ ∫ x in Ico (0 : ℝ) 1, g x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (hg.uniformContinuous_of_continuous one_ne_zero hc) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (N + 1)] with m hm t
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos N |>.trans_le hm
  have hmN : 1 / (m : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)
  have hmδ : 1 / (m : ℝ) < δ := hmN.trans_lt hN
  -- Cut a period starting at `t` into the `m` intervals between the nodes `a k = t + k / m`.
  set a : ℕ → ℝ := fun k ↦ t + k / (m : ℝ) with ha
  have hstep (k : ℕ) : a (k + 1) - a k = 1 / m := by
    simp only [ha, Nat.cast_add, Nat.cast_one]
    ring
  have hint : ∫ x in Ico (0 : ℝ) 1, g x = ∑ k ∈ Finset.range m, ∫ x in a k..a (k + 1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hc.intervalIntegrable _ _,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [ha, hm0.ne'] using (hg.intervalIntegral_add_eq t 0).symm
  have havg : rotationAverage m g t = ∑ k ∈ Finset.range m, ∫ _ in a k..a (k + 1), g (a k) := by
    rw [hg.rotationAverage_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, hstep, one_div]
  rw [dist_eq_norm, hint, havg, ← Finset.sum_sub_distrib]
  -- On each interval `g` stays within `ε / 2` of its value at the left node.
  calc ‖∑ k ∈ Finset.range m, ((∫ x in a k..a (k + 1), g x) - ∫ _ in a k..a (k + 1), g (a k))‖
      ≤ ∑ k ∈ Finset.range m, ε / 2 * |a (k + 1) - a k| := by
        refine norm_sum_le_of_le _ fun k _ ↦ ?_
        rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le (by linarith [hstep k, one_div_pos.2 hm0])] at hx
        rw [← dist_eq_norm]
        refine (hδg ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, hstep k, hmδ]
    _ = ε / 2 := by
        simp only [hstep, abs_of_pos (one_div_pos.2 hm0), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
    _ < ε := half_lt_self hε

/-- **Continuous functions of period one are dense in `Lᵖ([0, 1); E)`** for finite `p`. -/
theorem _root_.MeasureTheory.MemLp.exists_periodic_continuous_eLpNorm_sub_le {u : ℝ → E}
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hu : MemLp u p (volume.restrict (Ico (0 : ℝ) 1))) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ g : ℝ → E, Periodic g 1 ∧ Continuous g ∧
      eLpNorm (u - g) p (volume.restrict (Ico (0 : ℝ) 1)) ≤ ε := by
  -- Transport `u` to the circle through the chart `[0, 1)` and approximate it there.
  set e : UnitAddCircle → ℝ := fun x ↦ (AddCircle.equivIco 1 0 x : ℝ) with he_def
  have he : MeasurePreserving e volume (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable, by
      simpa using AddCircle.map_coe_equivIco_volume (T := 1) 0⟩
  obtain ⟨G, hG, -⟩ := (hu.comp_measurePreserving he).exists_boundedContinuous_eLpNorm_sub_le hp hε
  have hGc : Continuous fun t : ℝ ↦ G t := G.continuous.comp QuotientAddGroup.continuous_mk
  refine ⟨fun t ↦ G t, fun t ↦ by simp, hGc, ?_⟩
  rw [← eLpNorm_comp_measurePreserving (hu.aestronglyMeasurable.sub hGc.aestronglyMeasurable) he]
  convert hG using 2
  ext x
  simp [he_def, AddCircle.coe_equivIco]

/-- **Jessen's theorem in `Lᵖ`.** For `1 ≤ p < ∞` and `u ∈ Lᵖ([0, 1); E)` the rotation averages
of `u` converge in `Lᵖ([0, 1); E)` to the mean of `u` over `[0, 1)` as the order tends to
infinity. Composing with a sequence of orders tending to infinity gives the statement along that
sequence. -/
theorem tendsto_eLpNorm_rotationAverage_sub_integral [CompleteSpace E] {u : ℝ → E}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hu : MemLp u p (volume.restrict (Ico (0 : ℝ) 1))) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun t ↦ rotationAverage m u t - ∫ x in Ico (0 : ℝ) 1, u x) p
      (volume.restrict (Ico (0 : ℝ) 1))) atTop (𝓝 0) := by
  set ν := volume.restrict (Ico (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 3) (b := ε) (by simp) hε.ne'
  -- Approximate `u` within `η` by a continuous function `g` of period one.
  obtain ⟨g, hgp, hgc, hug⟩ :=
    hu.exists_periodic_continuous_eLpNorm_sub_le hp (ENNReal.coe_ne_zero.2 hη.ne')
  have hgm : AEStronglyMeasurable g ν := hgc.aestronglyMeasurable
  have hugL : MemLp (u - g) p ν := hug.trans_lt ENNReal.coe_lt_top
  have hgL : MemLp g p ν := by simpa using hu.sub hugL
  -- The constant term: the means of `u` and `g` differ by at most `‖u - g‖₁ ≤ ‖u - g‖ₚ`.
  have hmean : ‖(∫ x in Ico (0 : ℝ) 1, g x) - ∫ x in Ico (0 : ℝ) 1, u x‖ₑ ≤ η := by
    rw [← integral_sub (hgL.integrable hp1) (hu.integrable hp1)]
    calc ‖∫ x, (g - u) x ∂ν‖ₑ ≤ eLpNorm (g - u) 1 ν := by
          rw [eLpNorm_one_eq_lintegral_eNorm (hgm.sub hu.aestronglyMeasurable)]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ eLpNorm (g - u) p ν := eLpNorm_le_eLpNorm_of_exponent_le hp1
      _ ≤ η := by rwa [eLpNorm_sub_comm]
  -- The continuous term: uniform convergence of the rotation averages of `g`.
  filter_upwards [Metric.tendstoUniformly_iff.1 (hgp.tendstoUniformly_rotationAverage hgc) η hη]
    with m hm
  have hsplit : (fun t ↦ rotationAverage m u t - ∫ x in Ico (0 : ℝ) 1, u x) =
      rotationAverage m (u - g) + (fun t ↦ rotationAverage m g t - ∫ x in Ico (0 : ℝ) 1, g x) +
        fun _ ↦ (∫ x in Ico (0 : ℝ) 1, g x) - ∫ x in Ico (0 : ℝ) 1, u x := by
    ext t
    simp only [rotationAverage_sub, Pi.add_apply, Pi.sub_apply]
    abel
  have hcont : eLpNorm (fun t ↦ rotationAverage m g t - ∫ x in Ico (0 : ℝ) 1, g x) p ν ≤ η := by
    refine (eLpNorm_le_of_ae_bound
      ((hgL.rotationAverage m).aestronglyMeasurable.sub aestronglyMeasurable_const) (C := η)
      (ae_of_all _ fun t ↦ ?_)).trans (by simp)
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hm t).le
  have hconst : eLpNorm (fun _ ↦ (∫ x in Ico (0 : ℝ) 1, g x) - ∫ x in Ico (0 : ℝ) 1, u x) p ν ≤
      η := by
    refine (eLpNorm_le_of_ae_bound aestronglyMeasurable_const (ae_of_all _ fun _ ↦ le_rfl)).trans ?_
    simpa [ofReal_norm'] using hmean
  rw [hsplit]
  calc _ ≤ eLpNorm (rotationAverage m (u - g)) p ν +
        eLpNorm (fun t ↦ rotationAverage m g t - ∫ x in Ico (0 : ℝ) 1, g x) p ν +
        eLpNorm (fun _ ↦ (∫ x in Ico (0 : ℝ) 1, g x) - ∫ x in Ico (0 : ℝ) 1, u x) p ν :=
        (eLpNorm_add_le hp1).trans (add_le_add_left (eLpNorm_add_le hp1) _)
    _ ≤ η + η + η := by
        gcongr
        exact (eLpNorm_rotationAverage_le hp1 m).trans hug
    _ = η * 3 := by ring
    _ ≤ ε := hηε.le

end TauCeti
