/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.MeasureTheory.Function.Lp.UnitAddCircle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Rotation averages on the circle

We read the circle `ℝ / ℤ` in the chart `[0, 1)`, with Lebesgue measure restricted to `[0, 1)`.
For `m : ℕ` the rotation average `TauCeti.rotationAverage m u` of a function `u : ℝ → E`
averages the `m` translates of `u` by the multiples of `1 / m`, reduced modulo one:
`t ↦ m⁻¹ • ∑_{j < m} u (fract (t + j / m))`. On `[0, 1)` this is the Birkhoff average of `u` of
length `m` under the rotation `t ↦ fract (t + 1 / m)`
(`TauCeti.rotationAverage_eq_birkhoffAverage`), and every point of `[0, 1)` has period `m` under
this rotation (`TauCeti.isPeriodicPt_fract_add_inv`). Jessen's theorem states that these averages
converge to the mean of `u`. This file proves the convergence in `Lᵖ` for finite `p`, which holds
along every sequence of orders tending to infinity. Almost everywhere convergence along
successively divisible orders, where the averages are conditional expectations onto the sets
invariant under the corresponding rotations, is proved in
`TauCeti.Probability.Martingale.Convergence.Jessen`.

The main results are:

* `TauCeti.eLpNorm_rotationAverage_le`: every rotation average is a contraction on `Lᵖ` for
  `1 ≤ p ≤ ∞`, Banach-valued; `TauCeti.rotationAverage_const` shows the bound is attained by
  every constant function when `m ≠ 0`.
* `Function.Periodic.tendstoUniformly_rotationAverage`: for a continuous function of period
  one the rotation averages are Riemann sums and converge uniformly to its integral over a period.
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

/-- At a point of `[0, 1)`, the rotation average of order `m` is the Birkhoff average of length `m`
under the rotation `t ↦ fract (t + m⁻¹)`; in general it is that Birkhoff average at `fract t`. -/
theorem rotationAverage_eq_birkhoffAverage (m : ℕ) (u : ℝ → E) (t : ℝ) :
    rotationAverage m u t =
      birkhoffAverage ℝ (fun x : ℝ ↦ Int.fract (x + (m : ℝ)⁻¹)) u m (Int.fract t) := by
  simp only [rotationAverage_apply, birkhoffAverage, birkhoffSum, Int.iterate_fract_add_apply_fract,
    div_eq_mul_inv]

/-- Every point of `[0, 1)` has period `m` under the rotation `t ↦ fract (t + m⁻¹)` of the
circle. -/
theorem isPeriodicPt_fract_add_inv (m : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IsPeriodicPt (fun x : ℝ ↦ Int.fract (x + (m : ℝ)⁻¹)) m t := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact isPeriodicPt_zero _ _
  have h := Int.iterate_fract_add_apply_fract (m : ℝ)⁻¹ t m
  rwa [Int.fract_eq_self.2 ht, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm), Int.fract_add_one,
    Int.fract_eq_self.2 ht] at h

/-- The rotation average of order `0` is the empty average, zero. -/
@[simp]
theorem rotationAverage_zero_left (u : ℝ → E) : rotationAverage 0 u = 0 := by
  ext t
  simp [rotationAverage_apply]

@[simp]
theorem rotationAverage_zero_right (m : ℕ) : rotationAverage m (0 : ℝ → E) = 0 := by
  ext t
  simp [rotationAverage_apply]

/-- A rotation average of nonzero order fixes the constant functions. -/
@[simp]
theorem rotationAverage_const {m : ℕ} (hm : m ≠ 0) (c : E) :
    rotationAverage m (fun _ ↦ c) = fun _ ↦ c := by
  ext t
  rw [rotationAverage_eq_birkhoffAverage,
    birkhoffAverage_apply_of_comp_eq ℝ rfl (Nat.cast_ne_zero.2 hm)]

@[simp]
theorem rotationAverage_add (m : ℕ) (u v : ℝ → E) :
    rotationAverage m (u + v) = rotationAverage m u + rotationAverage m v := by
  ext t
  simp only [rotationAverage_eq_birkhoffAverage, birkhoffAverage_add_apply, Pi.add_apply]

@[simp]
theorem rotationAverage_neg (m : ℕ) (u : ℝ → E) :
    rotationAverage m (-u) = -rotationAverage m u := by
  ext t
  simp only [rotationAverage_eq_birkhoffAverage, birkhoffAverage_neg_apply, Pi.neg_apply]

@[simp]
theorem rotationAverage_sub (m : ℕ) (u v : ℝ → E) :
    rotationAverage m (u - v) = rotationAverage m u - rotationAverage m v := by
  ext t
  simp only [rotationAverage_eq_birkhoffAverage, birkhoffAverage_sub_apply, Pi.sub_apply]

@[simp]
theorem rotationAverage_smul (m : ℕ) (c : ℝ) (u : ℝ → E) :
    rotationAverage m (c • u) = c • rotationAverage m u := by
  ext t
  simp [rotationAverage_apply, ← Finset.smul_sum, smul_comm c]

/-- For a function of period one the reduction modulo one in a rotation average can be dropped. -/
theorem _root_.Function.Periodic.rotationAverage_eq {g : ℝ → E} (hg : Periodic g 1) (m : ℕ)
    (t : ℝ) : rotationAverage m g t = (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, g (t + j / (m : ℝ)) := by
  simp only [rotationAverage_apply, hg.apply_fract]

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
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
    ((measurePreserving_fract_add_restrict_Ico (m : ℝ)⁻¹).eLpNorm_birkhoffAverage_le hp u m)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [rotationAverage_eq_birkhoffAverage, Int.fract_eq_self.2 ht]

/-- For a continuous function `g` of period one the rotation averages are Riemann sums of `g`
over a period, and they **converge uniformly** to the integral of `g` over `[0, 1)`. -/
theorem _root_.Function.Periodic.tendstoUniformly_rotationAverage [CompleteSpace E] {g : ℝ → E}
    (hg : Periodic g 1) (hc : Continuous g) :
    TendstoUniformly (fun m ↦ rotationAverage m g) (fun _ ↦ ∫ x in Ico (0 : ℝ) 1, g x) atTop := by
  have hl : Continuous hg.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2 hc
  -- The translates `θ ↦ g (θ + s)` of `g`, as continuous functions on the circle.
  let F : C(ℝ, C(UnitAddCircle, E)) := ContinuousMap.curry
    ⟨fun p : ℝ × UnitAddCircle ↦ hg.lift (p.2 + p.1),
      hl.comp (continuous_snd.add (QuotientAddGroup.continuous_mk.comp continuous_fst))⟩
  have hF (s t : ℝ) : F s t = g (t + s) := by simp [F, ← QuotientAddGroup.mk_add, hg.lift_coe]
  -- The rotation averages are the left Riemann sums of `F` over the uniform grids of `[0, 1]`.
  have h := (F.continuous.continuousOn (s := Icc 0 1)).tendsto_sum_tagged_sub_smul
    (l := atTop) (n := fun k ↦ k + 1) (τ := fun k i ↦ i / (k + 1 : ℝ))
    (ξ := fun k i ↦ i / (k + 1 : ℝ)) (δ := fun k ↦ 1 / (k + 1 : ℝ))
    (fun k i _ j _ hij ↦ div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))
    (fun k ↦ by simp) (fun k ↦ by push_cast; exact div_self (Nat.cast_add_one_ne_zero k))
    (fun k i _ ↦ ⟨le_rfl, by gcongr; simp⟩) (fun k i _ ↦ by rw [← sub_div]; simp)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, F (j / m)) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, F s)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 (h.congr fun k ↦ ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_div]
    push_cast
    rw [add_sub_cancel_left, one_div]
  -- Convergence in `C(UnitAddCircle, E)` is uniform convergence; read it back on `ℝ`.
  convert (ContinuousMap.tendsto_iff_tendstoUniformly.1 h').comp ((↑) : ℝ → UnitAddCircle)
    using 1
  · ext m t
    simp [hg.rotationAverage_eq, hF]
  · ext t
    rw [comp_apply, intervalIntegral.integral_of_le zero_le_one,
      ContinuousMap.integral_apply F.continuous.integrableOn_Ioc]
    simp only [hF]
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_left,
      add_zero, hg.intervalIntegral_add_eq t 0, zero_add, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one]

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
  have hugL : MemLp (u - g) p ν :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1)).2 (hug.trans_lt ENNReal.coe_lt_top)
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
