/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.W1p
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the capped surface

The Floer operator along the input-exchange family capped at `0` is realized on the Sobolev space
`W^{1,p}_0(ℂ ∖ {1}, V)` of the metric `ρ |dw|²` on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), for its cylindrical weight
`ρ = TauCeti.Floer.cappedCylindricalWeight`, the closure of the orthonormal jets of the compactly
supported test sections (`TauCeti.ConformalSobolev.W1p`). The gluing theorems at the input end of
the capped surface describe the solutions `w_R + ξ` near a pre-glued map `w_R` through elements `ξ`
of this space. To apply them to an actual solution `w`, the difference `w - w_R`, which is not
compactly supported in `ℂ ∖ {1}`, must be shown to be such an element. This file proves that every
map that is `C²` on `ℂ ∖ {1}` with an `Lᵖ` orthonormal jet is one, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion` does for the pair of pants.

* **The truncation cutoffs.** The capped surface has two ends, the input end at `1` and the output
  end at `∞`; the capped puncture `0` is an interior point. The cutoff
  `χ_T = TauCeti.Floer.cappedTruncationCutoff T` is the product of the truncation factors
  `1 - β(±s_q - T)` of the pair of pants at the ends `q = 1` and `q = ∞`
  (`TauCeti.Floer.truncationCutoffFactor`, `TauCeti.Floer.cappedTruncationCutoff_eq_mul`), and
  `0` at the puncture `1` (`TauCeti.Floer.cappedTruncationCutoff_eq_zero_of_eq_one`). Within
  distance `2` of the origin the factor of the end at `∞` is `1` for `T ≥ 0`, so `χ_T` is smooth
  across `0`; near the puncture `1` the coordinate of the end at `1` tends to `∞`, so `χ_T`
  vanishes there. So for `T ≥ 0` the cutoff is smooth on the plane
  (`TauCeti.Floer.contDiff_cappedTruncationCutoff`), compactly supported
  (`TauCeti.Floer.hasCompactSupport_cappedTruncationCutoff`) inside the capped surface
  (`TauCeti.Floer.tsupport_cappedTruncationCutoff_subset`), and `1` near every point below the
  height `T` on both ends (`TauCeti.Floer.cappedTruncationCutoff_eventuallyEq_one`).
* **Bounded gradient in the metric.** Near a point beyond the height `T > 0` of the end at `1` or
  at `∞`, the coordinate of the end at `0` is at most `0`, so `χ_T` agrees with the truncation
  cutoff of the pair of pants `TauCeti.Floer.truncationCutoff T`, and the point lies off the disc
  `|w| < 1/2`, on which alone the two cylindrical weights differ
  (`TauCeti.Floer.cappedCylindricalWeight_eq_cylindricalWeight`). Elsewhere `χ_T` is `1` nearby.
  So the gradient bound of the truncation cutoffs of the pair of pants
  (`TauCeti.Floer.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_truncationCutoff_le`)
  carries over: `ρ^(-1/2) ‖dχ_T‖ ≤ B` on `ℂ ∖ {1}` for every `T > 0` (`TauCeti.Floer.`
  `exists_forall_inv_sqrt_cappedCylindricalWeight_mul_norm_fderiv_cappedTruncationCutoff_le`).
* **Membership.** The cutoffs `χ_{n+1}` therefore exhaust `ℂ ∖ {1}` with bounded gradient in the
  metric, and for `1 ≤ p < ∞` every map `ξ` that is `C²` on `ℂ ∖ {1}`, with orthonormal jet in
  `Lᵖ(ℂ ∖ {1}, ρ ds dt)`, has the class of that jet in `W^{1,p}_0(ℂ ∖ {1}, V)`
  (`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_cappedDomain`, from
  `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).

## Main definitions

* `TauCeti.Floer.cappedTruncationCutoff`: the cutoff truncating the capped surface at a height on
  both of its ends.

## Main results

* `TauCeti.Floer.`
  `exists_forall_inv_sqrt_cappedCylindricalWeight_mul_norm_fderiv_cappedTruncationCutoff_le`:
  the truncation cutoffs of the capped surface have gradients bounded uniformly in its
  cylindrical metric.
* `TauCeti.Floer.toLp_orthonormalJet_mem_W1p_cappedDomain`: a `C²` map on the capped surface with
  an `Lᵖ` orthonormal jet lies in `W^{1,p}_0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on Sobolev spaces on punctured Riemann surfaces
  with cylindrical ends, and Chapter 10, on the surjectivity of gluing.
-/

public section

open MeasureTheory Set Filter Topology TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Real

namespace TauCeti.Floer

/-- The cutoff truncating the capped surface `ℂ ∖ {1}` at height `T` on its two ends: the product
`(1 - β(s_1 - T)) (1 - β(-s_∞ - T))` of the truncation factors of the pair of pants at the input
end at `1` and at the output end at `∞`, and `0` at the puncture `1`. Unlike the truncation cutoff
of the pair of pants (`TauCeti.Floer.truncationCutoff`), it has no factor at the capped puncture
`0`, an interior point of the capped surface. -/
noncomputable def cappedTruncationCutoff (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  if Complex.equivRealProdCLM.symm z = 1 then 0
  else truncationCutoffFactor one T z * truncationCutoffFactor inf T z

/-- On the capped surface the cutoff is the product of the truncation factors of its two ends. -/
theorem cappedTruncationCutoff_eq_mul {T : ℝ} {z : ℝ × ℝ} (hz : z ∈ cappedDomain) :
    cappedTruncationCutoff T z = truncationCutoffFactor one T z * truncationCutoffFactor inf T z :=
  ite_eq_right (mem_cappedDomain.1 hz)

/-- The cutoff vanishes at the puncture `1`. -/
theorem cappedTruncationCutoff_eq_zero_of_eq_one {T : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = 1) : cappedTruncationCutoff T z = 0 := by
  simp [cappedTruncationCutoff, hz]

/-- Within distance `2` of the origin, the truncation factor of the output end at a height
`T ≥ 0` is `1`: there the longitudinal coordinate `-s` of that end is at most `0`. -/
private theorem truncationCutoffFactor_inf_eq_one_of_norm_le {T : ℝ} (hT : 0 ≤ T) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2) : truncationCutoffFactor inf T z = 1 := by
  refine truncationCutoffFactor_eq_one_of_le (le_trans ?_ hT)
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul]
  exact neg_re_endCoord_inf_le le_rfl (by simpa using hz)

/-- Near the origin, the truncation factor of the output end at a height `T ≥ 0` is `1`. -/
private theorem truncationCutoffFactor_inf_eventuallyEq_one_of_eq_zero {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z = 0) :
    truncationCutoffFactor inf T =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have h2 : ‖Complex.equivRealProdCLM.symm z‖ < 2 := by simp [hz]
  filter_upwards [Complex.equivRealProdCLM.symm.continuous.norm.continuousAt.eventually
    (gt_mem_nhds h2)] with z' hz'
  exact truncationCutoffFactor_inf_eq_one_of_norm_le hT hz'.le

/-- The truncation factor of the output end at a height `T ≥ 0` is smooth on the plane, across the
center `0` of that end. -/
private theorem contDiffAt_truncationCutoffFactor_inf {T : ℝ} (hT : 0 ≤ T) (z : ℝ × ℝ) {n : ℕ∞} :
    ContDiffAt ℝ n (truncationCutoffFactor inf T) z := by
  by_cases hz : Complex.equivRealProdCLM.symm z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (truncationCutoffFactor_inf_eventuallyEq_one_of_eq_zero hT hz)
  · exact contDiffAt_truncationCutoffFactor (by rwa [endCenter_inf])

/-- Near a point below the height `T` of the output end, its truncation factor is `1`, also at the
center `0` of that end, where its coordinate takes the value `0`. -/
private theorem truncationCutoffFactor_inf_eventuallyEq_one {T : ℝ} {z : ℝ × ℝ}
    (h : (positiveEndCoord inf z).1 < T) : truncationCutoffFactor inf T =ᶠ[𝓝 z] fun _ ↦ 1 := by
  by_cases hz : Complex.equivRealProdCLM.symm z = 0
  · have h0 : (positiveEndCoord inf z).1 = 0 := by simp [fst_positiveEndCoord, re_endCoord, hz]
    exact truncationCutoffFactor_inf_eventuallyEq_one_of_eq_zero (h0 ▸ h).le hz
  · exact truncationCutoffFactor_eventuallyEq_one (by rwa [endCenter_inf]) h

/-- Near the puncture `1`, the cutoff is `0`: there the coordinate of the input end exceeds
`T + 1`. -/
private theorem cappedTruncationCutoff_eventuallyEq_zero (T : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = 1) : cappedTruncationCutoff T =ᶠ[𝓝 z] 0 := by
  have hc : ∀ᶠ w in 𝓝 (Complex.equivRealProdCLM.symm z), w = 1 ∨ T + 1 ≤ (one.endCoord w).re := by
    have h := eventually_nhdsWithin_iff.1
      (one.tendsto_re_endCoord_nhdsNE.eventually_ge_atTop (T + 1))
    rw [endCenter_one] at h
    rw [hz]
    exact h.mono fun _ hw ↦ or_iff_not_imp_left.2 hw
  filter_upwards [Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually hc] with z' hz'
  rw [cappedTruncationCutoff]
  split_ifs with h1
  · rfl
  · rw [truncationCutoffFactor_eq_zero_of_le (by
      rw [fst_positiveEndCoord, endSign_one, one_mul]
      exact hz'.resolve_left h1), zero_mul]
    rfl

/-- The cutoff at a height `T ≥ 0` is smooth on the plane. -/
theorem contDiff_cappedTruncationCutoff {T : ℝ} (hT : 0 ≤ T) {n : ℕ∞} :
    ContDiff ℝ n (cappedTruncationCutoff T) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : Complex.equivRealProdCLM.symm z = 1
  · exact contDiffAt_const.congr_of_eventuallyEq (cappedTruncationCutoff_eventuallyEq_zero T hz)
  · refine ((contDiffAt_truncationCutoffFactor (R := T) (by rwa [endCenter_one])).mul
      (contDiffAt_truncationCutoffFactor_inf hT z)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz)] with z' hz'
    exact cappedTruncationCutoff_eq_mul hz'

/-- The cutoff at height `T` has compact support: it vanishes beyond the height `T + 1` of the
output end, off the disc `|w| ≤ 2 exp (2π (T + 1))`. -/
theorem hasCompactSupport_cappedTruncationCutoff (T : ℝ) :
    HasCompactSupport (cappedTruncationCutoff T) := by
  refine HasCompactSupport.intro (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall (0 : ℂ) (2 * Real.exp (2 * π * (T + 1))))) fun z hz ↦ ?_
  have hlt : 2 * Real.exp (2 * π * (T + 1)) < ‖Complex.equivRealProdCLM.symm z‖ := by
    simpa using hz
  have h0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hlt
    linarith [Real.exp_pos (2 * π * (T + 1))]
  rw [cappedTruncationCutoff]
  split_ifs
  · rfl
  · rw [truncationCutoffFactor_eq_zero_of_le ((lt_fst_positiveEndCoord_inf_iff h0).2 hlt).le,
      mul_zero]

/-- The support of the cutoff stays in the capped surface, away from the puncture `1`. -/
theorem tsupport_cappedTruncationCutoff_subset (T : ℝ) :
    tsupport (cappedTruncationCutoff T) ⊆ cappedDomain := fun _ hz ↦
  mem_cappedDomain.2 fun h1 ↦
    (notMem_tsupport_iff_eventuallyEq.2 (cappedTruncationCutoff_eventuallyEq_zero T h1)) hz

/-- The cutoff takes values in `[0, 1]`. -/
theorem cappedTruncationCutoff_mem_Icc (T : ℝ) (z : ℝ × ℝ) :
    cappedTruncationCutoff T z ∈ Icc 0 1 := by
  have h (q : Puncture) : truncationCutoffFactor q T z ∈ Icc (0 : ℝ) 1 := by
    rw [truncationCutoffFactor_apply]
    exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  rw [cappedTruncationCutoff]
  split_ifs
  · simp
  · exact ⟨mul_nonneg (h one).1 (h inf).1,
      (mul_le_mul (h one).2 (h inf).2 (h inf).1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Below the height `T` on both ends, the cutoff is `1` near the point. -/
theorem cappedTruncationCutoff_eventuallyEq_one {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ cappedDomain) (h1 : (positiveEndCoord one z).1 < T)
    (hinf : (positiveEndCoord inf z).1 < T) :
    cappedTruncationCutoff T =ᶠ[𝓝 z] fun _ ↦ 1 := by
  filter_upwards [isOpen_cappedDomain.mem_nhds hz,
    truncationCutoffFactor_eventuallyEq_one (by rw [endCenter_one]; exact mem_cappedDomain.1 hz) h1,
    truncationCutoffFactor_inf_eventuallyEq_one hinf] with z' hz' h1' hinf'
  rw [cappedTruncationCutoff_eq_mul hz', h1', hinf', mul_one]

/-- **The truncation cutoffs of the capped surface have bounded gradient in its cylindrical
metric.** There is a constant `B` such that for every height `T > 0` the derivative of the cutoff
`χ_T`, measured in the cylindrical metric `ρ |dw|²` of the capped surface, is at most `B` at every
point of the capped surface: `ρ^(-1/2) ‖dχ_T‖ ≤ B`. Near a point beyond the height `T` of the end
at `1` or at `∞` the cutoff is the truncation cutoff of the pair of pants, and the point lies off
the disc `|w| < 1/2`, where the two cylindrical weights agree. -/
theorem exists_forall_inv_sqrt_cappedCylindricalWeight_mul_norm_fderiv_cappedTruncationCutoff_le :
    ∃ B : ℝ, ∀ T : ℝ, 0 < T → ∀ z ∈ cappedDomain,
      (√(cappedCylindricalWeight z))⁻¹ * ‖fderiv ℝ (cappedTruncationCutoff T) z‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_truncationCutoff_le
  refine ⟨max B 0, fun T hT z hz ↦ ?_⟩
  by_cases h : (positiveEndCoord one z).1 < T ∧ (positiveEndCoord inf z).1 < T
  · -- Below the height `T` on both ends the cutoff is `1` near `z`.
    rw [(cappedTruncationCutoff_eventuallyEq_one hz h.1 h.2).fderiv_eq]
    simp only [fderiv_fun_const, norm_zero, mul_zero]
    exact le_max_right _ _
  -- Otherwise `z` lies beyond the height `T` of the end `q = 1` or `q = ∞`.
  obtain ⟨q, hq0, hq⟩ : ∃ q, q ≠ zero ∧ T ≤ (positiveEndCoord q z).1 := by
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    exacts [⟨one, by decide, h⟩, ⟨inf, by decide, h⟩]
  have hpos : 0 < (positiveEndCoord q z).1 := hT.trans_le hq
  have hzS := mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord hpos
  have hzS' := mem_thricePuncturedSphereReal_iff.1 hzS
  -- There the coordinate of the end at `0` is at most `0`, so the cutoff is that of the pair of
  -- pants near `z`.
  have h0 : (positiveEndCoord zero z).1 ≤ 0 := fst_positiveEndCoord_nonpos_of_ne hq0 hpos
  have heq : cappedTruncationCutoff T =ᶠ[𝓝 z] truncationCutoff T := by
    filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hzS,
      truncationCutoffFactor_eventuallyEq_one (ne_endCenter hzS' zero) (h0.trans_lt hT)]
      with z' hz' h0'
    rw [truncationCutoff_eq_prod hz', Puncture.prod_univ, h0', one_mul,
      cappedTruncationCutoff_eq_mul (thricePuncturedSphereReal_subset_cappedDomain hz')]
  -- And `z` lies off the disc `|w| < 1/2`, where the two cylindrical weights agree.
  have hw : 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm z‖ := by
    rw [fst_positiveEndCoord_zero] at h0
    simpa using (re_endCoord_le_iff (by decide) (ne_endCenter hzS' zero)).1 h0
  rw [heq.fderiv_eq, cappedCylindricalWeight_eq_cylindricalWeight hw]
  exact (hB T hT z hzS).trans (le_max_left _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the capped surface.** For
`1 ≤ p < ∞`, if a map `ξ` is `C²` on the capped surface `ℂ ∖ {1}` and its orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` for the cylindrical weight `ρ` of the capped surface lies in
`Lᵖ(ℂ ∖ {1}, ρ ds dt)`, then the class of that jet lies in `W^{1,p}_0(ℂ ∖ {1}, V)`, although `ξ`
need not be compactly supported in `ℂ ∖ {1}`. -/
theorem toLp_orthonormalJet_mem_W1p_cappedDomain (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 2 ξ cappedDomain)
    (hj : MemLp (orthonormalJet cappedCylindricalWeight ξ) p
      (areaMeasure cappedDomain cappedCylindricalWeight)) :
    hj.toLp (orthonormalJet cappedCylindricalWeight ξ) ∈
      W1p V cappedDomain cappedCylindricalWeight p := by
  obtain ⟨B, hB⟩ :=
    exists_forall_inv_sqrt_cappedCylindricalWeight_mul_norm_fderiv_cappedTruncationCutoff_le
  refine toLp_orthonormalJet_mem_W1p_of_exhaustion
    hasBoundedGeometry_cappedCylindricalWeight.isWeight hpt
    (χ := fun n : ℕ ↦ cappedTruncationCutoff (n + 1))
    (fun n ↦ contDiff_cappedTruncationCutoff (by positivity))
    (fun n ↦ hasCompactSupport_cappedTruncationCutoff _)
    (fun n ↦ tsupport_cappedTruncationCutoff_subset _)
    (fun n z ↦ cappedTruncationCutoff_mem_Icc _ z) (fun z hz ↦ ?_)
    (fun n z hz ↦ hB _ (by positivity) z hz) hξ hj
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (max (positiveEndCoord one z).1 (positiveEndCoord inf z).1)] with n hn
  exact cappedTruncationCutoff_eventuallyEq_one hz
    ((le_max_left _ _).trans_lt (hn.trans (lt_add_one _)))
    ((le_max_right _ _).trans_lt (hn.trans (lt_add_one _)))

end TauCeti.Floer
