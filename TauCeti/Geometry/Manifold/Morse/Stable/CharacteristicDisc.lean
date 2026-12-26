/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame

/-!
# The unstable manifold just below its critical point is the cell of a Morse chart

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, and `φ` a Morse chart at a critical point `x` of index `λ` in which `X` is linear. In the
normalized chart `ψ` of `φ` (`TauCeti.MorseChart.normalizedChart`),
`f = f x - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`. When the target of `ψ` contains the closed disc of
radius `√ε` in the plane `yᵢ = 0`, `i ≥ λ`, the part of the unstable manifold `W^u(x)` above the
level `f x - ε` is this disc
(`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_eq_image_morseCellMap`). It is the image of the
unit disc of `ℝ^λ` under `OpenPartialHomeomorph.morseCellMap`, the characteristic map of the cell
that is attached to the sublevel `{f ≤ f x - ε}` on crossing the level of `x`. So the cell read off
the Morse lemma and the unstable manifold of the flow agree near `x`, which is how the unstable
manifolds, and their compactifications, are seen to generate the homology of the sublevels.

The disc lies on `W^u(x)` because the backward flow contracts it linearly to `x`. Conversely, the
backward orbit of a point `y` of `W^u(x)` reaches the disc. Forward in time the flow is then the
dilation `v ↦ e^t v` for as long as the orbit stays in the disc. An orbit leaving the disc does so
on the level `f x - ε`, and `f` decreases strictly along it, so when `f x - ε ≤ f y` the orbit is
still in the disc at `y`.

## Main results

* `TauCeti.MorseChart.apply_eq_sub_norm_normalizedChart_sq`: on the plane `yᵢ = 0`, `i ≥ λ`, the
  function is `f x - ‖ψ y‖²`.
* `TauCeti.IsAdaptedPseudoGradient.mem_unstableSet_of_normalizedChart`: the points of the disc lie
  on the unstable manifold.
* `TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_eq_image_morseCellMap`: the part of the
  unstable manifold above the level `f x - ε` is the cell of the normalized chart.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}

namespace MorseChart

variable (φ : MorseChart E f x)

/-- The normalized coordinates from the Morse index on vanish exactly when the coordinates of
positive weight do. -/
theorem forall_normalizedCoord_eq_zero_iff {v : E} :
    (∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedCoord v j = 0) ↔
      ∀ i, ¬φ.weight i < 0 → φ.coord v i = 0 := by
  have hw (j) : ¬φ.weight (Tuple.sort φ.weight j) < 0 ↔
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val := by
    rw [φ.weight_sort_apply]
    split_ifs with h
    · exact iff_of_false (by norm_num) (by omega)
    · exact iff_of_true (by norm_num) (by omega)
  rw [← (Tuple.sort φ.weight).forall_congr_right (q := fun i ↦ ¬φ.weight i < 0 → φ.coord v i = 0)]
  simp only [hw, normalizedCoord_apply, mul_eq_zero, inv_eq_zero,
    Real.sqrt_ne_zero'.2 (zero_lt_two' ℝ), false_or]

/-- Where the normalized coordinates from the Morse index on vanish, `f = f x - ‖ψ y‖²`. -/
theorem apply_eq_sub_norm_normalizedChart_sq {y : M} (hy : y ∈ φ.toChart.source)
    (h : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedChart y j = 0) :
    f y = f x - ‖φ.normalizedChart y‖ ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart hy, EuclideanSpace.real_norm_sq_eq, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hj
  · ring
  · rw [h j (not_lt.1 hj)]
    ring

/-- **On the negative plane the linear flow is the dilation by `e^t`.** -/
theorem coord_symm_linearFlow_eq_exp_smul {v : E}
    (hv : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedCoord v j = 0) (t : ℝ) :
    φ.coord.symm (φ.linearFlow t (φ.coord v)) = Real.exp t • v := by
  rw [← φ.negativeExtend_negativeCoord (φ.forall_normalizedCoord_eq_zero_iff.1 hv),
    φ.linearFlow_coord_negativeExtend, map_smul, LinearEquiv.symm_apply_apply]

/-- Points with proportional coordinates in the chart have proportional normalized coordinates. -/
theorem normalizedChart_eq_smul {y z : M} {r : ℝ} (h : φ.toChart y = r • φ.toChart z) :
    φ.normalizedChart y = r • φ.normalizedChart z := by
  rw [φ.normalizedChart_apply, h, map_smul, φ.normalizedChart_apply]

/-- If the target of the normalized chart contains the closed disc of radius `√ε` of the negative
plane, the target of the chart contains the vectors of the negative plane of normalized norm at
most `√ε`. -/
theorem mem_target_of_norm_normalizedCoord_le {ε : ℝ}
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E),
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → y j = 0} ⊆ φ.normalizedChart.target) {v : E}
    (hv : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedCoord v j = 0)
    (hvε : ‖φ.normalizedCoord v‖ ≤ √ε) : v ∈ φ.toChart.target := by
  simpa using hdisc ⟨mem_closedBall_zero_iff.2 hvε, hv⟩

end MorseChart

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {ε : ℝ} (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E),
    manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → y j = 0} ⊆ φ.normalizedChart.target)
include hφ hdisc

/-- **On the negative disc of a Morse chart the flow is the dilation by `e^t`.** Let `y` be a point
of the chart whose normalized coordinates from the Morse index on vanish. As long as the dilated
coordinates `e^s ψ(y)`, for the times `s` up to `t`, have norm at most `√ε`, the orbit of `y` stays
in the chart, and `φ (Φ_t y) = e^t φ(y)`. -/
theorem flow_mem_source_and_toChart_flow_eq_exp_smul {y : M} (hy : y ∈ φ.toChart.source)
    (hy0 : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedChart y j = 0) {t : ℝ}
    (hyε : ‖φ.normalizedChart y‖ ≤ √ε) (ht : Real.exp t * ‖φ.normalizedChart y‖ ≤ √ε) :
    hX.flow t y ∈ φ.toChart.source ∧ φ.toChart (hX.flow t y) = Real.exp t • φ.toChart y := by
  simp only [φ.normalizedChart_apply] at hy0 hyε ht
  have hmem (s : ℝ) (hs : s ∈ uIcc 0 t) :
      φ.coord.symm (φ.linearFlow s (φ.coord (φ.toChart y))) ∈ φ.toChart.target := by
    rw [φ.coord_symm_linearFlow_eq_exp_smul hy0]
    refine φ.mem_target_of_norm_normalizedCoord_le hdisc (fun j hj ↦ ?_) ?_
    · rw [map_smul, PiLp.smul_apply, hy0 j hj, smul_zero]
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hs
        exact (by gcongr; exact hs.2 : _ ≤ Real.exp t * _).trans ht
      · rw [uIcc_of_ge h] at hs
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hs.2)).trans hyε
  have hflow := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ hmem
  have hend := hmem t right_mem_uIcc
  rw [φ.coord_symm_linearFlow_eq_exp_smul hy0] at hflow hend
  rw [LinearEquiv.symm_apply_apply, φ.toChart.left_inv hy] at hflow
  rw [hflow]
  exact ⟨φ.toChart.map_target hend, φ.toChart.right_inv hend⟩

/-- **The negative disc of a Morse chart lies on the unstable manifold.** A point of the chart
whose normalized coordinates have norm at most `√ε` and vanish from the Morse index on lies on
`W^u(x)`: its backward flow is the dilation by `e^t`, `t ≤ 0`, which tends to the centre. -/
theorem mem_unstableSet_of_normalizedChart {y : M} (hy : y ∈ φ.toChart.source)
    (hy0 : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedChart y j = 0)
    (hyε : ‖φ.normalizedChart y‖ ≤ √ε) : y ∈ hX.flow.unstableSet x := by
  rw [Flow.mem_unstableSet]
  have hflow : ∀ᶠ t in atBot, φ.toChart.symm (Real.exp t • φ.toChart y) = hX.flow t y := by
    filter_upwards [eventually_le_atBot 0] with t ht
    obtain ⟨h₁, h₂⟩ := hX.flow_mem_source_and_toChart_flow_eq_exp_smul φ hφ hdisc hy hy0 hyε
      ((mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht)).trans hyε)
    rw [← h₂, φ.toChart.left_inv h₁]
  refine Tendsto.congr' hflow ?_
  have hexp : Tendsto (fun t : ℝ ↦ φ.coord (Real.exp t • φ.toChart y)) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.smul_const (φ.coord (φ.toChart y))
  exact (φ.tendsto_toChart_symm_coord_symm_nhds_zero.comp hexp).congr fun t ↦ by simp

/-- **An orbit in the negative disc stays in it down to the level `f x - ε`.** Let `z` be a point of
the disc, whose normalized coordinates have norm at most `√ε` and vanish from the Morse index on.
If `f x - ε ≤ f (Φ_T z)`, the dilation by `e^T` keeps `z` in the disc: otherwise the orbit crosses
the boundary of the disc, on the level `f x - ε`, before the time `T`. -/
theorem exp_mul_norm_normalizedChart_le (hε : 0 < ε) {z : M} (hz : z ∈ φ.toChart.source)
    (hz0 : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedChart z j = 0)
    (hzε : ‖φ.normalizedChart z‖ ≤ √ε) {T : ℝ} (hT : f x - ε ≤ f (hX.flow T z)) :
    Real.exp T * ‖φ.normalizedChart z‖ ≤ √ε := by
  by_contra! hlt
  have hpos : 0 < ‖φ.normalizedChart z‖ :=
    pos_of_mul_pos_right ((Real.sqrt_nonneg ε).trans_lt hlt) (Real.exp_pos T).le
  -- The orbit reaches the boundary of the disc at the time `s < T`.
  set s := Real.log (√ε / ‖φ.normalizedChart z‖)
  have hs : Real.exp s * ‖φ.normalizedChart z‖ = √ε := by
    rw [Real.exp_log (div_pos (Real.sqrt_pos.2 hε) hpos), div_mul_cancel₀ _ hpos.ne']
  have hsT : s < T := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_right (hs.trans_lt hlt) hpos.le)
  obtain ⟨h₁, h₂⟩ := hX.flow_mem_source_and_toChart_flow_eq_exp_smul φ hφ hdisc hz hz0 hzε hs.le
  have hψ := φ.normalizedChart_eq_smul h₂
  have hfs : f (hX.flow s z) = f x - ε := by
    rw [φ.apply_eq_sub_norm_normalizedChart_sq h₁ fun j hj ↦ by
        rw [hψ, PiLp.smul_apply, hz0 j hj, smul_zero],
      hψ, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, hs, Real.sq_sqrt hε.le]
  have hzc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z ≠ 0 := fun h ↦ by
    rw [hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h
      (hX.mem_unstableSet_of_normalizedChart φ hφ hdisc hz hz0 hzε),
      φ.normalizedChart_apply_self, norm_zero] at hpos
    exact hpos.false
  exact (hT.trans_lt ((hX.strictAnti_flow_of_mfderiv_ne_zero hzc hsT).trans_eq hfs)).false

/-- **Above the level `f x - ε`, the unstable manifold stays in the negative disc.** A point `y` of
`W^u(x)` with `f x - ε ≤ f y` lies in the Morse chart, and its normalized coordinates have norm at
most `√ε` and vanish from the Morse index on. -/
theorem mem_source_and_norm_normalizedChart_le_of_mem_unstableSet (hf : IsMorse 𝓘(ℝ, E) f)
    (hε : 0 < ε) {y : M} (hy : y ∈ hX.flow.unstableSet x) (hfy : f x - ε ≤ f y) :
    y ∈ φ.toChart.source ∧ ‖φ.normalizedChart y‖ ≤ √ε ∧
      ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedChart y j = 0 := by
  -- Go back along the orbit of `y`, to a point `z` of the disc.
  have hlim : Tendsto (fun T ↦ ‖φ.normalizedChart (hX.flow (-T) y)‖) atTop (𝓝 0) := by
    have h : ContinuousAt φ.normalizedChart x :=
      φ.normalizedChart.toOpenPartialHomeomorph.continuousAt
        (φ.normalizedChart_source.symm ▸ φ.mem_source)
    have h' := (h.tendsto.comp ((Flow.mem_unstableSet.1 hy).comp tendsto_neg_atTop_atBot)).norm
    rwa [φ.normalizedChart_apply_self, norm_zero] at h'
  obtain ⟨T, (hT : T ∈ hX.linearBackwardTimes φ y), hTε⟩ :=
    ((hX.eventually_mem_linearBackwardTimes hφ hf hy).and
      (hlim.eventually_le_const (Real.sqrt_pos.2 hε))).exists
  set z := hX.flow (-T) y
  have hz : z ∈ φ.toChart.source := ((hX.mem_linearBackwardTimes φ).1 hT).1
  have hz0 (j) (hj : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val) : φ.normalizedChart z j = 0 := by
    rw [φ.normalizedChart_apply]
    exact φ.forall_normalizedCoord_eq_zero_iff.2
      (fun i hi ↦ hX.coord_toChart_flow_neg_eq_zero_of_not_weight_neg hφ hf hy hT hi) j hj
  have hTy : hX.flow T z = y := by rw [← hX.flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hle := hX.exp_mul_norm_normalizedChart_le φ hφ hdisc hε hz hz0 hTε (hTy.symm ▸ hfy)
  obtain ⟨h₁, h₂⟩ := hX.flow_mem_source_and_toChart_flow_eq_exp_smul φ hφ hdisc hz hz0 hTε hle
  have hψy := φ.normalizedChart_eq_smul h₂
  rw [hTy] at h₁ hψy
  refine ⟨h₁, ?_, fun j hj ↦ by rw [hψy, PiLp.smul_apply, hz0 j hj, smul_zero]⟩
  rwa [hψy, norm_smul, Real.norm_of_nonneg (Real.exp_pos T).le]

/-- **The unstable manifold just below its critical point is the cell of the Morse chart.** Let the
pseudo-gradient `X` be linear in the Morse chart `φ` at `x`, and let the target of the normalized
chart `ψ` of `φ` contain the closed disc of radius `√ε` of the plane where the coordinates from the
Morse index on vanish. Then the part of `W^u(x)` above the level `f x - ε` is the image of the unit
disc under the parametrization `w ↦ ψ⁻¹(√ε (w, 0))` of the cell of `ψ`. -/
theorem unstableSet_inter_eq_image_morseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hε : 0 < ε) :
    hX.flow.unstableSet x ∩ {y | f x - ε ≤ f y} =
      φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap
        (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)) ε '' closedBall 0 1 := by
  rw [OpenPartialHomeomorph.morseCellMap_image_closedBall
    (ψ := φ.normalizedChart.toOpenPartialHomeomorph) hdisc _ hε]
  ext y
  refine ⟨fun ⟨hy, hfy⟩ ↦ ?_, fun ⟨hy, hyε, hy0⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ :=
      hX.mem_source_and_norm_normalizedChart_le_of_mem_unstableSet φ hφ hdisc hf hε hy hfy
    exact ⟨φ.normalizedChart_source.symm ▸ h₁, (Real.le_sqrt (norm_nonneg _) hε.le).1 h₂, h₃⟩
  · replace hy : y ∈ φ.toChart.source := φ.normalizedChart_source ▸ hy
    refine ⟨hX.mem_unstableSet_of_normalizedChart φ hφ hdisc hy hy0 (Real.le_sqrt_of_sq_le hyε), ?_⟩
    have h : f y = f x - ‖φ.normalizedChart y‖ ^ 2 := φ.apply_eq_sub_norm_normalizedChart_sq hy hy0
    exact (sub_le_sub_left hyε (f x)).trans_eq h.symm

end IsAdaptedPseudoGradient

end TauCeti
