/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.Space
import TauCeti.Geometry.MeasureTheory.Varifold.StationaryExamples
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Checks for varifold tangents and tangent spaces

Examples of `1`-varifolds on a finite-dimensional real inner product space `E` whose varifold
tangents, and tangent spaces with multiplicity, are computed. For a unit vector `u`, the line
`x + ℝu` and the half-line `x + (0, ∞) u`, with a constant plane `P`, are the varifolds
`Euclidean.lineVarifold x u P` and `Euclidean.halfLineVarifold x u P`.

* *Crossing lines.* The only varifold tangent at `0` of the sum of two lines through `0` is the sum
  itself, and its density there is `2` (`isVarifoldTangent_crossing_iff`, `hasDensity_crossing`).
* *Triple junctions.* The only varifold tangent at `0` of the sum of three half-lines from `0` is
  the sum itself, and its density there is `3/2` (`isVarifoldTangent_tripleJunction_iff`,
  `hasDensity_tripleJunction`). The planes and the angles between the half-lines play no role
  here. When each half-line carries its own direction, the angles decide whether the junction is
  stationary.
* *A constant line field.* Lebesgue measure on a space of dimension at least two, with a constant
  line, has density `0` at every point, so its only varifold tangent there is `0`
  (`isVarifoldTangent_volume_iff`).
* *Existence without a first variation hypothesis, but no stationarity.* The vertical lift of a line
  through `0` along a vector orthogonal to it has density `1` at `0` and is its own varifold
  tangent, but it is not stationary (`isVarifoldTangent_verticalLift_iff`,
  `hasDensity_weight_lineVarifold`, `Euclidean.not_isStationary_verticalLift`).
* *The first variation hypothesis is local.* Add to a line through `0` the vertical lift, along an
  orthogonal vector, of a line that does not meet the unit ball. The sum has total first variation
  `0` in the unit ball and its only varifold tangent at `0` is the line, which is stationary,
  although the lift does not have locally bounded first variation
  (`isVarifoldTangent_add_verticalLift_iff`, `firstVariationMass_add_verticalLift_ball`,
  `Euclidean.isStationary_lineVarifold`,
  `Euclidean.not_exists_abs_firstVariation_verticalLift_le`).
* *Tangent spaces.* Two lines through `0` carrying different planes have no tangent space at `0`
  (`not_hasTangentSpace_crossing`), and Lebesgue measure with a constant line has none anywhere
  (`not_hasTangentSpace_volume`). The vertical lift of a line `ℝu` through `0` has no tangent space
  at `0` (`not_hasTangentSpace_verticalLift`), although its weight has the approximate tangent space
  `ℝu` there (`hasApproxTangentSpace_weight_verticalLift`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38 and §42.
-/

public section

open MeasureTheory Set TopologicalSpace Metric Euclidean Filter Module Topology
open scoped ENNReal NNReal InnerProductSpace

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

/-- A line through `0` has mass `2ρ` in the ball of radius `ρ`. -/
private theorem weight_lineVarifold_ball (hu : ‖u‖ = 1) (P : grassmannian ℝ E 1) (ρ : ℝ) :
    weight (lineVarifold 0 u P) (ball 0 ρ) = ENNReal.ofReal (2 * ρ) := by
  have hpre : (fun t : ℝ ↦ (0 : E) + t • u) ⁻¹' ball 0 ρ = ball 0 ρ := by
    ext t
    simp [norm_smul, hu]
  rw [weight_lineVarifold, Measure.map_apply (by fun_prop) measurableSet_ball, hpre,
    Real.volume_ball]

/-- A line through `0` has density `1` at `0`, whatever its plane. -/
theorem hasDensity_weight_lineVarifold (hu : ‖u‖ = 1) (P : grassmannian ℝ E 1) :
    (weight (lineVarifold 0 u P)).HasDensity 1 0 1 := by
  refine Measure.hasDensity_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  refine (Measure.densityRatio_eq_of_measure_ball_eq hρ ?_).symm
  rw [weight_lineVarifold_ball hu]
  simp [ENNReal.ofReal_mul]

/-- A half-line from `0` has mass `ρ` in the ball of radius `ρ`. -/
private theorem weight_halfLineVarifold_ball (hu : ‖u‖ = 1) (P : grassmannian ℝ E 1) (ρ : ℝ) :
    weight (halfLineVarifold 0 u P) (ball 0 ρ) = ENNReal.ofReal ρ := by
  have hpre : (fun t : ℝ ↦ (0 : E) + t • u) ⁻¹' ball 0 ρ ∩ Ioi 0 = Ioo 0 ρ := by
    ext t
    simp only [zero_add, mem_inter_iff, mem_preimage, mem_ball_zero_iff, norm_smul, hu, mul_one,
      mem_Ioi, mem_Ioo, Real.norm_eq_abs]
    exact ⟨fun h ↦ ⟨h.2, (le_abs_self t).trans_lt h.1⟩, fun h ↦ ⟨by rw [abs_of_pos h.1]; exact h.2,
      h.1⟩⟩
  have hm : Measurable fun t : ℝ ↦ (0 : E) + t • u := by fun_prop
  rw [weight_halfLineVarifold, Measure.map_apply hm measurableSet_ball,
    Measure.restrict_apply (hm measurableSet_ball), hpre, Real.volume_Ioo, sub_zero]

/-- A half-line from `0` has density `1/2` at `0`, whatever its plane. -/
theorem hasDensity_weight_halfLineVarifold (hu : ‖u‖ = 1) (P : grassmannian ℝ E 1) :
    (weight (halfLineVarifold 0 u P)).HasDensity 1 0 (1 / 2) := by
  refine Measure.hasDensity_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  refine (Measure.densityRatio_eq_of_measure_ball_eq hρ ?_).symm
  rw [weight_halfLineVarifold_ball hu]
  simp [ENNReal.inv_mul_cancel_left]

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
  refine (Measure.densityRatio_eq_of_measure_ball_eq hρ ?_).symm
  have hfin : finrank ℝ E = m + 1 + 1 := by omega
  calc volume (ball x ρ)
      = unitBallVolume (finrank ℝ E) * ENNReal.ofReal ρ ^ (m + 1 + 1) := by
        rw [volume_ball_eq_unitBallVolume_mul x hρ, hfin]
    _ = unitBallVolume (finrank ℝ E) / 2 * 2 * ENNReal.ofReal ρ ^ (m + 1 + 1) := by
        rw [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    _ = unitBallVolume (finrank ℝ E) / 2 * ENNReal.ofReal ρ ^ (m + 1) *
          (unitBallVolume 1 * ENNReal.ofReal ρ ^ 1) := by
        rw [unitBallVolume_one]
        ring

/-! ### The vertical lift of a line -/

/-- The vertical lift of a line through `0` is its only varifold tangent at `0`. When
`w` is orthogonal to `u`, the lift does not have locally bounded first variation
(`Euclidean.not_exists_abs_firstVariation_verticalLift_le`). -/
theorem isVarifoldTangent_verticalLift_iff (hu : u ≠ 0) (hw : w ≠ 0) :
    IsVarifoldTangent (verticalLift 0 u w hw) 0 C ↔ C = verticalLift 0 u w hw := by
  rw [verticalLift_def]
  exact isVarifoldTangent_lineVarifold_iff hu _ 0

/-! ### The first variation hypothesis is local -/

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

/-! ### Tangent spaces -/

section TangentSpace

variable {T : grassmannian ℝ E 1} {θ : ℝ≥0}

/-- A line varifold gives no mass to the pairs whose plane is not `T` only if its plane is `T`. -/
private theorem eq_of_lineVarifold_setOf_ne_eq_zero {a : E} {P : grassmannian ℝ E 1}
    (h : lineVarifold a u P {p | p.2 ≠ T} = 0) : P = T := by
  by_contra hPT
  have hpre : lineVarifoldParam a u P ⁻¹' {p | p.2 ≠ T} = univ := by
    ext t
    simp [hPT]
  have hm : MeasurableSet {p : (⊤ : Opens E) × grassmannian ℝ E 1 | p.2 ≠ T} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet.compl
  rw [lineVarifold_apply a u P hm, hpre, Real.volume_univ] at h
  exact ENNReal.top_ne_zero h

/-- The varifold `θ v(T, 1)` gives no mass to the pairs whose plane is not `T`. -/
private theorem smul_rectifiableVarifold_range_setOf_ne :
    (θ • rectifiableVarifold 1 ⊤ ((T : E →L[ℝ] E).range : Set E) 1) {p | p.2 ≠ T} = 0 := by
  rw [_root_.smul_apply, ae_iff.1 (ae_snd_eq_rectifiableVarifold_range T), smul_zero]

/-- **Crossing lines have no tangent space at the crossing.** The sum of two lines through `0`
carrying different planes is its own varifold tangent at `0`, and it is not of the form
`θ v(T, 1)`. -/
theorem not_hasTangentSpace_crossing (hu : u ≠ 0) (hv : v ≠ 0) {P Q : grassmannian ℝ E 1}
    (hPQ : P ≠ Q) : ¬ HasTangentSpace (lineVarifold 0 u P + lineVarifold 0 v Q) 0 T θ := by
  intro h
  have hC := h.isVarifoldTangent_iff.1 ((isVarifoldTangent_crossing_iff hu hv P Q).2 rfl)
  have h0 := smul_rectifiableVarifold_range_setOf_ne (T := T) (θ := θ)
  rw [← hC, add_apply, add_eq_zero] at h0
  exact hPQ ((eq_of_lineVarifold_setOf_ne_eq_zero h0.1).trans
    (eq_of_lineVarifold_setOf_ne_eq_zero h0.2).symm)

/-- **Lebesgue measure with a constant line has no tangent space**, on a space of dimension at least
two: its only varifold tangent is `0`. -/
theorem not_hasTangentSpace_volume (hE : 1 < finrank ℝ E) (P : grassmannian ℝ E 1) (x : E) :
    ¬ HasTangentSpace
      (((volume : Measure E).comap ((↑) : (⊤ : Opens E) → E)).map fun y ↦ (y, P)) x T θ :=
  fun h ↦ smul_rectifiableVarifold_range_ne_zero h.ne_zero
    (h.isVarifoldTangent_iff.1 ((isVarifoldTangent_volume_iff hE P x).2 rfl)).symm

/-- The weight of the vertical lift of a line `ℝu` through `0`, for a unit vector `u`, has
approximate tangent space `ℝu` with multiplicity `1` at `0`. -/
theorem hasApproxTangentSpace_weight_verticalLift (hu : ‖u‖ = 1) (hw : w ≠ 0) :
    (weight (verticalLift 0 u w hw)).HasApproxTangentSpace 0 (ℝ ∙ u) 1 := by
  have h := (ℝ ∙ u).toAffineSubspace.hasApproxTangentSpace_smul_euclideanHausdorffMeasure_restrict
    (x := 0) (by simp) one_ne_zero
  rw [one_smul, Submodule.toAffineSubspace_direction, Submodule.coe_toAffineSubspace,
    finrank_span_singleton (norm_ne_zero_iff.1 (hu.symm ▸ one_ne_zero)),
    Submodule.span_singleton_eq_range] at h
  rw [verticalLift_def, weight_lineVarifold_eq_restrict hu]
  simpa using h

/-- **A tangent space of the varifold is more than one of its weight.** The vertical lift of a line
`ℝu` through `0` along a vector `w ≠ 0` orthogonal to `u` has no tangent space at `0`, although its
weight has an approximate tangent space there (`hasApproxTangentSpace_weight_verticalLift`). -/
theorem not_hasTangentSpace_verticalLift (hu : u ≠ 0) (hw : w ≠ 0) (huw : ⟪u, w⟫_ℝ = 0) :
    ¬ HasTangentSpace (verticalLift 0 u w hw) 0 T θ := by
  intro h
  have hC := h.isVarifoldTangent_iff.1 ((isVarifoldTangent_verticalLift_iff hu hw).2 rfl)
  -- The planes of the lift are `ℝw`, so `T = ℝw`.
  have hT : grassmannian.spanLine ℝ w hw = T := by
    have h0 := smul_rectifiableVarifold_range_setOf_ne (T := T) (θ := θ)
    rw [← hC, verticalLift_def] at h0
    exact eq_of_lineVarifold_setOf_ne_eq_zero h0
  subst hT
  -- The weight of `θ v(ℝw, 1)` does not charge the complement of `ℝw`, which contains `t u` for
  -- every `t > 0`.
  have hS : IsClosed (((grassmannian.spanLine ℝ w hw : E →L[ℝ] E).range : Set E)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hzero := congrArg (fun V ↦ weight V
    ((grassmannian.spanLine ℝ w hw : E →L[ℝ] E).range : Set E)ᶜ) hC
  simp only [ENNReal.smul_def, weight_smul, weight_rectifiableVarifold_range, Opens.coe_top,
    inter_univ, _root_.smul_apply, Measure.restrict_apply hS.measurableSet.compl,
    compl_inter_self, measure_empty, smul_zero] at hzero
  rw [verticalLift_def, weight_lineVarifold, Measure.map_apply (by fun_prop)
    hS.measurableSet.compl] at hzero
  refine (measure_mono_null (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ?_) hzero).not_gt
    (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)))
  intro htw
  simp only [zero_add, grassmannian.range_coe_spanLine, SetLike.mem_coe,
    Submodule.mem_span_singleton] at htw
  obtain ⟨c, hc⟩ := htw
  have : t * ⟪u, u⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← hc, real_inner_smul_left, real_inner_comm, huw, mul_zero]
  exact hu (inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ne_of_gt ht)))

end TangentSpace

end TauCeti.Examples.VarifoldTangent
