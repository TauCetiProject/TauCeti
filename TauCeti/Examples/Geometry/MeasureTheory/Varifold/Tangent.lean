/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Checks for varifold tangents

Examples of `1`-varifolds on a finite-dimensional real inner product space `E` whose varifold
tangents are computed. For a unit vector `u`, the line `x + ℝu` and the half-line `x + (0, ∞) u`,
with a constant plane `P`, are the varifolds `Euclidean.lineVarifold x u P` and
`Euclidean.halfLineVarifold x u P`.

* *Crossing lines.* The only varifold tangent at `0` of the sum of two lines through `0` is the sum
  itself, and its density there is `2` (`isVarifoldTangent_crossing_iff`, `hasDensity_crossing`).
* *Triple junctions.* The only varifold tangent at `0` of the sum of three half-lines from `0` is
  the sum itself, and its density there is `3/2` (`isVarifoldTangent_tripleJunction_iff`,
  `hasDensity_tripleJunction`). The angles between the half-lines play no role here; they decide
  whether the junction is stationary.
* *A constant line field.* Lebesgue measure on a space of dimension at least two, with a constant
  line, has density `0` at every point, so its only varifold tangent there is `0`
  (`isVarifoldTangent_volume_iff`).
* *Existence without a first variation hypothesis, but no stationarity.* The vertical lift of a line
  has density `1` at `0` and is its own varifold tangent, but it is not stationary
  (`isVarifoldTangent_verticalLift_iff`, `hasDensity_weight_lineVarifold`,
  `not_isStationary_verticalLift`).
* *The first variation hypothesis is local.* Add to a line through `0` the vertical lift of a line
  that does not meet the unit ball. The sum has total first variation `0` in the unit ball and its
  only varifold tangent at `0` is the line, which is stationary, although the total first variation
  of the lift is not locally finite (`isVarifoldTangent_add_verticalLift_iff`,
  `firstVariationMass_add_verticalLift_ball`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §42.
-/

public section

open MeasureTheory Set TopologicalSpace Metric Euclidean Filter Module Topology
open scoped ENNReal Distributions InnerProductSpace

namespace TauCeti.Examples.VarifoldTangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u v w : E}
  {C : Measure ((⊤ : Opens E) × grassmannian ℝ E 1)}

/-! ### Lines and half-lines -/

/-- The only varifold tangent at `x` of a line through `x` with a constant plane is the line through
`0` with the same direction and plane. -/
theorem isVarifoldTangent_lineVarifold_iff (hu : u ≠ 0) (P : grassmannian ℝ E 1) (x : E) :
    IsVarifoldTangent (lineVarifold x u P) x C ↔ C = lineVarifold 0 u P := by
  have := isFiniteMeasureOnCompacts_lineVarifold (a := (0 : E)) hu P
  refine isVarifoldTangent_iff_eq_of_eventually_blowUp_eq ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [blowUp_lineVarifold_one_dim x u P x hr]

/-- A line through `0` has mass `2ρ` in the ball of radius `ρ`, so its density at `0` is `1`,
whatever its plane. -/
theorem hasDensity_weight_lineVarifold (hu : ‖u‖ = 1) (P : grassmannian ℝ E 1) :
    (weight (lineVarifold 0 u P)).HasDensity 1 0 1 := by
  refine Measure.hasDensity_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hpre : (fun t : ℝ ↦ (0 : E) + t • u) ⁻¹' ball 0 ρ = ball 0 ρ := by
    ext t
    simp [norm_smul, hu]
  rw [Measure.densityRatio_eq_measure_ball_div, weight_lineVarifold,
    Measure.map_apply (by fun_prop) measurableSet_ball, hpre, Real.volume_ball, unitBallVolume_one,
    pow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.div_self]
  · simpa using hρ
  · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top

/-- A half-line from `0` has mass `ρ` in the ball of radius `ρ`, so its density at `0` is `1/2`,
whatever its plane. -/
theorem hasDensity_weight_halfLineVarifold (hu : ‖u‖ = 1) (P : grassmannian ℝ E 1) :
    (weight (halfLineVarifold 0 u P)).HasDensity 1 0 (1 / 2) := by
  refine Measure.hasDensity_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hpre : (fun t : ℝ ↦ (0 : E) + t • u) ⁻¹' ball 0 ρ ∩ Ioi 0 = Ioo 0 ρ := by
    ext t
    simp only [zero_add, mem_inter_iff, mem_preimage, mem_ball_zero_iff, norm_smul, hu, mul_one,
      mem_Ioi, mem_Ioo, Real.norm_eq_abs]
    exact ⟨fun h ↦ ⟨h.2, (le_abs_self t).trans_lt h.1⟩, fun h ↦ ⟨by rw [abs_of_pos h.1]; exact h.2,
      h.1⟩⟩
  have hρ₀ : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  have hm : Measurable fun t : ℝ ↦ (0 : E) + t • u := by fun_prop
  rw [Measure.densityRatio_eq_measure_ball_div, weight_halfLineVarifold,
    Measure.map_apply hm measurableSet_ball, Measure.restrict_apply (hm measurableSet_ball), hpre,
    Real.volume_Ioo, sub_zero, unitBallVolume_one, pow_one]
  nth_rw 1 [← one_mul (ENNReal.ofReal ρ)]
  rw [ENNReal.mul_div_mul_right _ _ hρ₀ ENNReal.ofReal_ne_top]

/-! ### Crossing lines -/

/-- The sum of two lines through `0` with constant planes is its only varifold tangent at `0`. -/
theorem isVarifoldTangent_crossing_iff (hu : u ≠ 0) (hv : v ≠ 0) (P Q : grassmannian ℝ E 1) :
    IsVarifoldTangent (lineVarifold 0 u P + lineVarifold 0 v Q) 0 C ↔
      C = lineVarifold 0 u P + lineVarifold 0 v Q := by
  have := isFiniteMeasureOnCompacts_lineVarifold (a := (0 : E)) hu P
  have := isFiniteMeasureOnCompacts_lineVarifold (a := (0 : E)) hv Q
  refine isVarifoldTangent_iff_eq_of_eventually_blowUp_eq ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [blowUp_lineVarifold_one_dim _ _ _ _ hr]

/-- The sum of two lines through `0` has density `2` at `0`. -/
theorem hasDensity_crossing (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (P Q : grassmannian ℝ E 1) :
    (weight (lineVarifold 0 u P + lineVarifold 0 v Q)).HasDensity 1 0 2 := by
  rw [weight_add, ← one_add_one_eq_two]
  exact (hasDensity_weight_lineVarifold hu P).add_measure (hasDensity_weight_lineVarifold hv Q)

/-! ### Triple junctions -/

/-- The sum of three half-lines from `0` with constant planes is its only varifold tangent
at `0`. -/
theorem isVarifoldTangent_tripleJunction_iff {u : Fin 3 → E} (hu : ∀ i, u i ≠ 0)
    (P : Fin 3 → grassmannian ℝ E 1) :
    IsVarifoldTangent (∑ i, halfLineVarifold 0 (u i) (P i)) 0 C ↔
      C = ∑ i, halfLineVarifold 0 (u i) (P i) := by
  have hfin (i : Fin 3) := isFiniteMeasureOnCompacts_halfLineVarifold (a := (0 : E)) (hu i) (P i)
  have : IsFiniteMeasureOnCompacts (∑ i, halfLineVarifold 0 (u i) (P i)) := by
    rw [Fin.sum_univ_three]
    infer_instance
  refine isVarifoldTangent_iff_eq_of_eventually_blowUp_eq ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Fin.sum_univ_three, blowUp_halfLineVarifold_one_dim _ _ _ _ hr]

/-- The sum of three half-lines from `0` has density `3/2` at `0`. -/
theorem hasDensity_tripleJunction {u : Fin 3 → E} (hu : ∀ i, ‖u i‖ = 1)
    (P : Fin 3 → grassmannian ℝ E 1) :
    (weight (∑ i, halfLineVarifold 0 (u i) (P i))).HasDensity 1 0 (3 / 2) := by
  have h (i : Fin 3) := hasDensity_weight_halfLineVarifold (hu i) (P i)
  have hsum : (3 / 2 : ℝ≥0∞) = 1 / 2 + 1 / 2 + 1 / 2 := by
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    norm_num
  simp only [Fin.sum_univ_three, weight_add]
  rw [hsum]
  exact ((h 0).add_measure (h 1)).add_measure (h 2)

/-! ### Lebesgue measure with a constant line -/

/-- Lebesgue measure on a space of dimension at least two, with a constant line, has only the
varifold tangent `0`. -/
theorem isVarifoldTangent_volume_iff (hE : 1 < finrank ℝ E) (P : grassmannian ℝ E 1) (x : E) :
    IsVarifoldTangent (((volume : Measure E).comap ((↑) : (⊤ : Opens E) → E)).map fun y ↦ (y, P))
      x C ↔ C = 0 := by
  have hw : weight (((volume : Measure E).comap ((↑) : (⊤ : Opens E) → E)).map
      fun y ↦ (y, P)) = volume := by
    rw [weight_def, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (map_comap_subtypeVal (⊤ : Opens E).isOpen.measurableSet volume).trans (by simp)
  refine isVarifoldTangent_iff_eq_zero_of_hasDensity_zero (Measure.hasDensity_iff.2 ?_)
  rw [hw]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hE
  have hlim : Tendsto (fun ρ : ℝ ↦ unitBallVolume (finrank ℝ E) / 2 * ENNReal.ofReal ρ ^ (m + 1))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : unitBallVolume (finrank ℝ E) / 2 ≠ ∞ :=
      ENNReal.div_ne_top (unitBallVolume_ne_top _) two_ne_zero
    have := (((ENNReal.continuous_const_mul hc).comp
      ((ENNReal.continuous_pow (m + 1)).comp ENNReal.continuous_ofReal)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Function.comp_def] using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hρ₀ : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  rw [Measure.densityRatio_eq_measure_ball_div, volume_ball_eq_unitBallVolume_mul x hρ,
    unitBallVolume_one, pow_one, show finrank ℝ E = m + 1 + 1 by omega, pow_succ (n := m + 1),
    ← mul_assoc, ENNReal.mul_div_mul_right _ _ hρ₀ ENNReal.ofReal_ne_top,
    ENNReal.mul_div_right_comm]

/-! ### The vertical lift of a line -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normalization of a nonzero vector is a unit vector. -/
private theorem norm_inv_norm_smul (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The line spanned by a vector is the line spanned by its normalization. -/
private theorem spanLine_eq_spanLine_normalize (hw : w ≠ 0) :
    grassmannian.spanLine ℝ w hw = grassmannian.spanLine ℝ (‖w‖⁻¹ • w)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw)) hw) := by
  refine Subtype.ext ?_
  rw [grassmannian.coe_spanLine_of_norm_eq_one _ (norm_inv_norm_smul hw),
    grassmannian.coe_spanLine_eq_inv_norm_sq_smul]
  ext y
  simp [smul_smul, pow_two, mul_comm]

/-- The vertical lift of a line through `0` is its only varifold tangent at `0`. When
`w` is orthogonal to `u`, the lift does not have locally bounded first variation
(`Euclidean.not_exists_abs_firstVariation_verticalLift_le`). -/
theorem isVarifoldTangent_verticalLift_iff (hu : u ≠ 0) (hw : w ≠ 0) :
    IsVarifoldTangent (verticalLift 0 u w hw) 0 C ↔ C = verticalLift 0 u w hw := by
  rw [verticalLift_def]
  exact isVarifoldTangent_lineVarifold_iff hu _ 0

/-- The vertical lift of a line along an orthogonal vector is not stationary. -/
theorem not_isStationary_verticalLift (a : E) (hu : u ≠ 0) (hw : w ≠ 0) (huw : ⟪w, u⟫_ℝ = 0) :
    ¬IsStationary (verticalLift a u w hw) := fun h ↦ by
  rw [verticalLift_def, spanLine_eq_spanLine_normalize hw, ← verticalLift_def] at h
  exact not_exists_abs_firstVariation_verticalLift_le (a := a) hu
    (by rw [real_inner_smul_left, huw, mul_zero]) (norm_inv_norm_smul hw) one_pos
    ⟨0, fun X _ M _ ↦ by rw [isStationary_iff.1 h X, abs_zero, zero_mul]⟩

/-! ### The first variation hypothesis is local -/

/-- A line carrying its own direction is stationary. -/
theorem isStationary_lineVarifold (a : E) (hu : u ≠ 0) :
    IsStationary (lineVarifold a u (grassmannian.spanLine ℝ u hu)) := by
  refine isStationary_iff.2 fun X ↦ ?_
  have hX : ContDiff ℝ 1 fun t : ℝ ↦ ⟪u, X (a + t • u)⟫_ℝ :=
    contDiff_const.inner ℝ (X.contDiff.comp (by fun_prop))
  have hXc : HasCompactSupport fun t : ℝ ↦ ⟪u, X (a + t • u)⟫_ℝ :=
    (X.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbedding_add_smul_left a hu)).comp_left
      (g := fun y ↦ ⟪u, y⟫_ℝ) (inner_zero_right _)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ⟪u, X (a + t • u)⟫_ℝ)
      ⟪u, fderiv ℝ X (a + t • u) u⟫_ℝ t := by
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add a
    simpa using (hasDerivAt_const t u).inner ℝ
      ((X.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline)
  rw [firstVariation_lineVarifold_apply hu]
  have hdiv (t : ℝ) : tangentialDivergence X (a + t • u) (grassmannian.spanLine ℝ u hu) =
      (‖u‖ ^ 2)⁻¹ * ⟪u, fderiv ℝ X (a + t • u) u⟫_ℝ := by
    rw [spanLine_eq_spanLine_normalize hu,
      tangentialDivergence_spanLine X _ _ (norm_inv_norm_smul hu), map_smul,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, ← pow_two]
  simp only [hdiv]
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ?_
  have hderiv : (fun t : ℝ ↦ ⟪u, fderiv ℝ X (a + t • u) u⟫_ℝ) =
      deriv fun t : ℝ ↦ ⟪u, X (a + t • u)⟫_ℝ := funext fun t ↦ (hd t).deriv.symm
  refine integral_eq_zero_of_hasDerivAt_of_integrable hd ?_
    (hX.continuous.integrable_of_hasCompactSupport hXc)
  rw [hderiv]
  exact (hX.continuous_deriv le_rfl).integrable_of_hasCompactSupport hXc.deriv

variable {q : E}

/-- A line that does not meet the unit ball has no weight in it. -/
private theorem weight_verticalLift_ball (hq : ∀ t : ℝ, 1 ≤ ‖q + t • u‖) (hw : w ≠ 0) :
    weight (verticalLift q u w hw) (ball 0 1) = 0 := by
  have hpre : (fun t : ℝ ↦ q + t • u) ⁻¹' ball 0 1 = ∅ :=
    eq_empty_of_forall_notMem fun t ht ↦ (hq t).not_gt (mem_ball_zero_iff.1 ht)
  rw [verticalLift_def, weight_lineVarifold, Measure.map_apply (by fun_prop) measurableSet_ball,
    hpre, measure_empty]

/-- Adding the vertical lift of a line that does not meet the unit ball does not change the varifold
tangents at `0` of a line through `0`. -/
theorem isVarifoldTangent_add_verticalLift_iff (hu : u ≠ 0) (hw : w ≠ 0)
    (hq : ∀ t : ℝ, 1 ≤ ‖q + t • u‖) :
    IsVarifoldTangent (lineVarifold 0 u (grassmannian.spanLine ℝ u hu) + verticalLift q u w hw)
      0 C ↔ C = lineVarifold 0 u (grassmannian.spanLine ℝ u hu) := by
  have hball : ball (0 : E) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hzero : (verticalLift q u w hw).restrict
      (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball (0 : E) 1)) = 0 := by
    rw [Measure.restrict_eq_zero, ← weight_apply measurableSet_ball, weight_verticalLift_ball hq hw]
  rw [← isVarifoldTangent_restrict_iff hball, Measure.restrict_add, hzero, add_zero,
    isVarifoldTangent_restrict_iff hball, isVarifoldTangent_lineVarifold_iff hu]

/-- The sum of a line and the vertical lift of a line that does not meet the unit ball has total
first variation `0` in the unit ball. -/
theorem firstVariationMass_add_verticalLift_ball (hu : u ≠ 0) (hw : w ≠ 0)
    (hq : ∀ t : ℝ, 1 ≤ ‖q + t • u‖) :
    firstVariationMass (lineVarifold 0 u (grassmannian.spanLine ℝ u hu) +
      verticalLift q u w hw) (ball 0 1) = 0 := by
  have hlift : firstVariationMass (verticalLift q u w hw) (ball 0 1) = 0 :=
    nonpos_iff_eq_zero.1 <| firstVariationMass_le_iff.2 fun X hX _ ↦ by
      rw [firstVariation_eq_zero_of_weight_eq_zero hX (weight_verticalLift_ball hq hw),
        ENNReal.ofReal_zero]
  refine nonpos_iff_eq_zero.1 ((firstVariationMass_add_le _).trans_eq ?_)
  rw [(isStationary_lineVarifold 0 hu).firstVariationMass_eq_zero, hlift, add_zero]

end TauCeti.Examples.VarifoldTangent
