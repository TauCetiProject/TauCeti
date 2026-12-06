/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Gradient
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.Flow.Complete

/-!
# The space of trajectories of `cos θ` on the Klein bottle is the connected double cover

On the Klein bottle `K = (ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` (`TauCeti.KleinBottle`), write
`[t, θ]` for the point `[t, e^{iθ}]` (`TauCeti.KleinBottle.mkAngle`). The height
`[t, θ] ↦ cos θ` (`TauCeti.KleinBottle.height`) is Morse–Bott, with the maximum circle
`C₁ = {θ = 0}`, whose negative normal line is the Möbius line, and the minimum circle
`C₀ = {θ = π}`. Equip `K` with the product metric `h(θ) dθ² + dt²`
(`TauCeti.KleinBottle.productRiemannianMetric`) for a `C^n` profile `h > 0`, even and
`2π`-periodic, with `n ≥ 1`. This file identifies the space `𝓜(C₁, C₀)` of unparametrized negative
gradient trajectories from `C₁` to `C₀` with the circle `ℝ / 2ℤ`, and both of its endpoint maps
with the connected double cover `ℝ / 2ℤ → ℝ / ℤ` of the critical circles.

**The flow.** `K` is compact, so the negative gradient of the height generates a global flow
(`TauCeti.KleinBottle.heightFlow`). Its flow lines are the images under the angular cover
`(θ, t) ↦ [t, θ]` of the integral curves of `(sin θ / h θ) ∂_θ` on the plane
(`TauCeti.KleinBottle.heightFlow_angleCover`), described in
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Gradient`.

**The connecting set.** The points on trajectories from `C₁` to `C₀` form the set
`Wᵘ(C₁) ∩ Wˢ(C₀)` (`TauCeti.KleinBottle.connectingSet`). It is exactly the complement of the two
critical circles, the set where the height lies strictly between `-1` and `1`
(`TauCeti.KleinBottle.connectingSet_eq`): off the critical circles every trajectory runs from `C₁`
to `C₀`, while on them the flow is stationary and a point cannot lie on both circles.

**The trajectory space.** Along each such trajectory the angle `θ` increases strictly in `(0, π)`,
so the height decreases strictly (`TauCeti.KleinBottle.strictAnti_height_heightFlow`) and crosses
the level `0` exactly once. That level is the circle `ℝ / 2ℤ`, embedded by
`TauCeti.KleinBottle.levelSlice`, `[s] ↦ [s, π / 2]`. Since the quotient of an invariant set by
time translation is homeomorphic to any level slice (`Flow.orbitQuotientHomeomorphLevelSlice`),
`𝓜(C₁, C₀)` is homeomorphic to `ℝ / 2ℤ` (`TauCeti.KleinBottle.trajectoryHomeomorph`), the
trajectory through `[s, π / 2]` corresponding to `[s]`. In particular it is connected
(`TauCeti.KleinBottle.connectedSpace_quotient_orbitRelOn_connectingSet`).

**The endpoint maps.** The trajectory corresponding to `[s] ∈ ℝ / 2ℤ` runs from the point `[s]` of
`C₁ ≅ ℝ / ℤ` to the point `[s]` of `C₀ ≅ ℝ / ℤ`, the critical circles being parametrized by
`TauCeti.KleinBottle.criticalCircle`
(`TauCeti.KleinBottle.tendsto_heightFlow_atBot_of_trajectoryHomeomorph_eq`,
`TauCeti.KleinBottle.tendsto_heightFlow_atTop_of_trajectoryHomeomorph_eq`). So both endpoint maps
are the same covering `ℝ / 2ℤ → ℝ / ℤ`, `[s] ↦ [s]`, of degree two: over each point `[s]` of a
critical circle lie the two trajectories `[s]` and `[s + 1]`.

The identification is a homeomorphism; the signs of the two sheets over a base arc, which make the
trajectory correspondence `C_*(C₁; o(ν⁻)) → C_*(C₀)` vanish, are discussed in
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Trajectory` but not formalized.

## Main definitions

* `TauCeti.KleinBottle.heightFlow`: the negative gradient flow of the height for the product
  metric.
* `TauCeti.KleinBottle.connectingSet`: the points on trajectories from `C₁` to `C₀`.
* `TauCeti.KleinBottle.trajectoryHomeomorph`: the homeomorphism from `𝓜(C₁, C₀)` to `ℝ / 2ℤ`.

## Main results

* `TauCeti.KleinBottle.connectingSet_eq`: the connecting set is the complement of the critical
  circles.
* `TauCeti.KleinBottle.connectingSet_inter_eq_range_levelSlice`: its level slice is `ℝ / 2ℤ`.
* `TauCeti.KleinBottle.trajectoryHomeomorph_symm_apply`: the trajectory corresponding to a point
  of `ℝ / 2ℤ`.
* `TauCeti.KleinBottle.tendsto_heightFlow_atBot_of_trajectoryHomeomorph_eq`,
  `TauCeti.KleinBottle.tendsto_heightFlow_atTop_of_trajectoryHomeomorph_eq`: both endpoint maps
  are the double cover `ℝ / 2ℤ → ℝ / ℤ`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology and its orientation local systems).
* A. Banyaga and D. Hurtubise, *Lectures on Morse homology*, Kluwer Texts in the Mathematical
  Sciences 29, Springer, 2004, Chapter 6 (trajectory spaces between critical submanifolds).
-/

public section

noncomputable section

open Real Set Filter Topology Function Bundle
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) (hpos : ∀ θ, 0 < h θ) (heven : h.Even)
  (hhp : Periodic h (2 * π)) (hn : 1 ≤ n)

/-! ### The negative gradient flow -/

include hn in
/-- For a `C^n` product metric with `n ≥ 1`, the negative gradient of the height is a `C¹` vector
field on the Klein bottle. -/
private theorem contMDiff_neg_mgradient_height_productRiemannianBundle :
    letI := productRiemannianBundle hh hpos heven hhp
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ).prod (𝓡 1)).tangent 1
      (fun y ↦ (⟨y, (-mgradient (𝓘(ℝ).prod (𝓡 1)) height) y⟩ :
        TangentBundle (𝓘(ℝ).prod (𝓡 1)) KleinBottle)) := by
  let := productRiemannianBundle hh hpos heven hhp
  have : IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓡 1)) 1 (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun y : KleinBottle ↦ TangentSpace (𝓘(ℝ).prod (𝓡 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := n) (by exact_mod_cast hn)
  exact contMDiff_neg_mgradient_one (contMDiff_height.of_le (by simp))

/-- **The negative gradient flow** of the height `[t, θ] ↦ cos θ` on the Klein bottle, for the
product metric `h(θ) dθ² + dt²` of a `C^n` profile with `n ≥ 1`. It is defined for all times since
the Klein bottle is compact. -/
def heightFlow : Flow ℝ KleinBottle :=
  letI := productRiemannianBundle hh hpos heven hhp
  globalFlow _ (contMDiff_neg_mgradient_height_productRiemannianBundle hh hpos heven hhp hn)
    (isCompleteVectorField_of_compactSpace
      (contMDiff_neg_mgradient_height_productRiemannianBundle hh hpos heven hhp hn))

/-- The flow lines of `TauCeti.KleinBottle.heightFlow` are negative gradient trajectories of the
height. -/
theorem isMIntegralCurve_heightFlow (x : KleinBottle) :
    letI := productRiemannianBundle hh hpos heven hhp
    IsMIntegralCurve (fun σ ↦ heightFlow hh hpos heven hhp hn σ x)
      (-mgradient (𝓘(ℝ).prod (𝓡 1)) height) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact isMIntegralCurve_globalFlow _ _ x

/-- **Flow lines are read off the plane.** If `γ` is an integral curve of `(sin θ / h θ) ∂_θ` on
the plane of angular coordinates, the flow moves `[γ 0]` along `σ ↦ [γ σ]`. -/
theorem heightFlow_angleCover {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (σ : ℝ) :
    heightFlow hh hpos heven hhp hn σ (angleCover (γ 0)) = angleCover (γ σ) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact globalFlow_eq_of_isMIntegralCurve _ _
    (isMIntegralCurve_angleCover_comp_of_hasDerivAt_shearedTorusField hh hpos heven hhp hγ) σ

/-! ### The connecting set -/

/-- The points of the Klein bottle on negative gradient trajectories of the height from the
maximum circle `C₁ = {θ = 0}` to the minimum circle `C₀ = {θ = π}`: the intersection
`Wᵘ(C₁) ∩ Wˢ(C₀)` of the unstable set of `C₁` and the stable set of `C₀` for
`TauCeti.KleinBottle.heightFlow`. Its quotient by time translation is the space `𝓜(C₁, C₀)` of
unparametrized trajectories from `C₁` to `C₀`. -/
def connectingSet : Set KleinBottle :=
  (⋃ x ∈ range (criticalCircle 1 (.inl rfl)), (heightFlow hh hpos heven hhp hn).unstableSet x) ∩
    ⋃ y ∈ range (criticalCircle (-1) (.inr rfl)), (heightFlow hh hpos heven hhp hn).stableSet y

/-- The set of points on trajectories from `C₁` to `C₀` is invariant under the flow. -/
theorem isInvariant_connectingSet :
    IsInvariant (heightFlow hh hpos heven hhp hn) (connectingSet hh hpos heven hhp hn) :=
  Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ _ _

/-- An angle in `[0, π]` whose cosine lies strictly between `-1` and `1` lies in `(0, π)`. -/
private theorem mem_Ioo_of_cos_mem_Ioo {θ : ℝ} (hθ : θ ∈ Icc 0 π) (hcos : cos θ ∈ Ioo (-1) 1) :
    θ ∈ Ioo 0 π := by
  refine ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩
  · rintro rfl
    simp at hcos
  · rintro rfl
    simp at hcos

/-- **The connecting set is the complement of the critical circles.** A point of the Klein bottle
lies on a trajectory from `C₁` to `C₀` exactly when its height lies strictly between `-1` and
`1`. -/
theorem connectingSet_eq : connectingSet hh hpos heven hhp hn = height ⁻¹' Ioo (-1) 1 := by
  let := productRiemannianBundle hh hpos heven hhp
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := mem_iUnion₂.1 hx.1
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := mem_iUnion₂.1 hx.2
    rw [Flow.mem_unstableSet] at ha
    rw [Flow.mem_stableSet] at hb
    obtain ⟨t, θ, -, rfl⟩ := exists_mkAngle_eq x
    rw [mem_preimage, height_mkAngle]
    by_contra hcos
    -- On a critical circle the flow is stationary, so both limits are the point itself.
    have hsin : sin θ = 0 := by
      have hsq : cos θ ^ 2 = 1 := by
        rcases not_and_or.1 hcos with hc | hc <;> push Not at hc <;>
          nlinarith [neg_one_le_cos θ, cos_le_one θ]
      exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sin_sq_add_cos_sq θ])
    have hconst := eq_const_of_isMIntegralCurve_of_sin_eq_zero hh hpos heven hhp hn
      (isMIntegralCurve_heightFlow hh hpos heven hhp hn (mkAngle t θ)) (x := (θ, t)) hsin
      (by rw [Flow.map_zero_apply, angleCover_apply])
    rw [hconst] at ha hb
    have heq := (tendsto_nhds_unique tendsto_const_nhds ha).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hb)
    have := congrArg height heq
    norm_num [height_criticalCircle] at this
  · obtain ⟨t, hbot, htop, -⟩ := exists_tendsto_of_isMIntegralCurve_of_height_mem_Ioo hh hpos
      heven hhp hn (isMIntegralCurve_heightFlow hh hpos heven hhp hn x)
      (by rwa [Flow.map_zero_apply])
    exact ⟨mem_iUnion₂.2 ⟨_, mem_range_self _, Flow.mem_unstableSet.2 hbot⟩,
      mem_iUnion₂.2 ⟨_, mem_range_self _, Flow.mem_stableSet.2 htop⟩⟩

/-- Off the critical circles, the flow line through a point is the image of an integral curve of
`(sin θ / h θ) ∂_θ` on the plane whose angle stays in `(0, π)` and increases strictly; along it the
height is the cosine of the angle. -/
private theorem exists_strictMono_fst_of_height_mem_Ioo {x : KleinBottle}
    (hx : height x ∈ Ioo (-1) 1) :
    ∃ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) ∧
      (∀ σ, (γ σ).1 ∈ Ioo 0 π) ∧ StrictMono (fun σ ↦ (γ σ).1) ∧
      ∀ σ, height (heightFlow hh hpos heven hhp hn σ x) = cos (γ σ).1 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast hn)
  obtain ⟨t, θ, hθ, rfl⟩ := exists_mkAngle_eq x
  rw [height_mkAngle] at hx
  obtain ⟨γ, hγ0, hγ⟩ := exists_hasDerivAt_shearedTorusField hh1 hhp hpos continuous_const (θ, t)
  have hfst := fst_mem_Ioo_of_hasDerivAt_shearedTorusField hh1 hhp hpos hγ sin_zero sin_pi
    (by rw [hγ0]; exact mem_Ioo_of_cos_mem_Ioo hθ hx)
  refine ⟨γ, hγ, hfst, strictMono_of_hasDerivAt_pos
    (hasDerivAt_fst_of_hasDerivAt_shearedTorusField hγ)
    fun s ↦ div_pos (sin_pos_of_pos_of_lt_pi (hfst s).1 (hfst s).2) (hpos _), fun σ ↦ ?_⟩
  have hflow := heightFlow_angleCover hh hpos heven hhp hn hγ σ
  rw [hγ0, angleCover_apply] at hflow
  rw [hflow, angleCover_apply, height_mkAngle]

/-- **The height decreases strictly along the trajectories from `C₁` to `C₀`.** -/
theorem strictAnti_height_heightFlow {x : KleinBottle} (hx : height x ∈ Ioo (-1) 1) :
    StrictAnti fun σ ↦ height (heightFlow hh hpos heven hhp hn σ x) := by
  obtain ⟨γ, -, hfst, hmono, heq⟩ := exists_strictMono_fst_of_height_mem_Ioo hh hpos heven hhp hn hx
  intro a b hab
  simp only [heq]
  exact strictAntiOn_cos ⟨(hfst a).1.le, (hfst a).2.le⟩ ⟨(hfst b).1.le, (hfst b).2.le⟩ (hmono hab)

/-- **Every trajectory from `C₁` to `C₀` crosses the level `{height = 0}`.** -/
theorem exists_height_heightFlow_eq_zero {x : KleinBottle} (hx : height x ∈ Ioo (-1) 1) :
    ∃ σ, height (heightFlow hh hpos heven hhp hn σ x) = 0 := by
  obtain ⟨γ, hγ, hfst, -, heq⟩ := exists_strictMono_fst_of_height_mem_Ioo hh hpos heven hhp hn hx
  obtain ⟨τ, hτ⟩ := exists_fst_eq_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi
    (hh.of_le (by exact_mod_cast hn)) hhp hpos hγ (hfst 0)
    (θ := π / 2) ⟨by positivity, by linarith [pi_pos]⟩
  exact ⟨τ, by rw [heq, hτ, cos_pi_div_two]⟩

/-! ### The trajectory space -/

/-- **The level slice of the trajectories from `C₁` to `C₀` is the circle `ℝ / 2ℤ`.** The points on
trajectories from `C₁` to `C₀` at height `0` are the points `[s, π / 2]` of the image of
`TauCeti.KleinBottle.levelSlice`. -/
theorem connectingSet_inter_eq_range_levelSlice :
    connectingSet hh hpos heven hhp hn ∩ {x | height x = 0} = range levelSlice := by
  rw [connectingSet_eq, range_levelSlice]
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩
  rw [hx]
  norm_num

/-- Every point `[s, π / 2]` of the level slice lies on a trajectory from `C₁` to `C₀`. -/
theorem levelSlice_mem_connectingSet (s : AddCircle (2 : ℝ)) :
    levelSlice s ∈ connectingSet hh hpos heven hhp hn :=
  (connectingSet_inter_eq_range_levelSlice hh hpos heven hhp hn ▸ mem_range_self s).1

/-- **The space of trajectories from `C₁` to `C₀` is the circle `ℝ / 2ℤ`.** The quotient
`𝓜(C₁, C₀)` of the set of points on negative gradient trajectories of the height from the maximum
circle `C₁` to the minimum circle `C₀` by time translation is homeomorphic to `ℝ / 2ℤ`. The
trajectory through `[s, π / 2]` corresponds to `[s]`
(`TauCeti.KleinBottle.trajectoryHomeomorph_symm_apply`). -/
def trajectoryHomeomorph :
    Quotient ((heightFlow hh hpos heven hhp hn).orbitRelOn (connectingSet hh hpos heven hhp hn)) ≃ₜ
      AddCircle (2 : ℝ) :=
  (Flow.orbitQuotientHomeomorphLevelSlice (c := 0) (isInvariant_connectingSet hh hpos heven hhp hn)
      contMDiff_height.continuous.continuousOn
      (fun _ hx ↦ strictAnti_height_heightFlow hh hpos heven hhp hn
        ((connectingSet_eq hh hpos heven hhp hn).le hx))
      (fun _ hx ↦ exists_height_heightFlow_eq_zero hh hpos heven hhp hn
        ((connectingSet_eq hh hpos heven hhp hn).le hx))).trans
    ((Homeomorph.setCongr (connectingSet_inter_eq_range_levelSlice hh hpos heven hhp hn)).trans
      isClosedEmbedding_levelSlice.isEmbedding.toHomeomorph.symm)

/-- The point `[s]` of `ℝ / 2ℤ` corresponds to the trajectory through `[s, π / 2]`. -/
@[simp]
theorem trajectoryHomeomorph_symm_apply (s : AddCircle (2 : ℝ)) :
    (trajectoryHomeomorph hh hpos heven hhp hn).symm s =
      Quotient.mk _ ⟨levelSlice s, levelSlice_mem_connectingSet hh hpos heven hhp hn s⟩ := by
  rw [trajectoryHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  simp [Homeomorph.setCongr, Set.equivOfEq_symm_apply]

/-- A trajectory from `C₁` to `C₀` corresponds to `[s]` exactly when it passes through
`[s, π / 2]`. -/
theorem trajectoryHomeomorph_mk_eq_iff (x : connectingSet hh hpos heven hhp hn)
    (s : AddCircle (2 : ℝ)) :
    trajectoryHomeomorph hh hpos heven hhp hn (Quotient.mk _ x) = s ↔
      ∃ τ, heightFlow hh hpos heven hhp hn τ (levelSlice s) = x := by
  rw [← Homeomorph.eq_symm_apply, trajectoryHomeomorph_symm_apply, Quotient.eq,
    Flow.orbitRelOn_apply]

/-- **The space of trajectories from `C₁` to `C₀` is connected**, as a circle. -/
theorem connectedSpace_quotient_orbitRelOn_connectingSet :
    ConnectedSpace
      (Quotient ((heightFlow hh hpos heven hhp hn).orbitRelOn
        (connectingSet hh hpos heven hhp hn))) :=
  ((trajectoryHomeomorph hh hpos heven hhp hn).symm.surjective.comp
      (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (2 : ℝ)))).connectedSpace
    ((trajectoryHomeomorph hh hpos heven hhp hn).symm.continuous.comp continuous_quotient_mk')

/-! ### The endpoint maps -/

/-- **The source of the trajectory through `[s, π / 2]`** is the point `[s]` of the maximum circle
`C₁ ≅ ℝ / ℤ`. -/
theorem tendsto_heightFlow_levelSlice_atBot (s : ℝ) :
    Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ (levelSlice s)) atBot
      (𝓝 (criticalCircle 1 (.inl rfl) s)) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact (tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi hh hpos heven hhp hn
    (isMIntegralCurve_heightFlow hh hpos heven hhp hn _) (θ := π / 2)
    ⟨by positivity, by linarith [pi_pos]⟩
    (by rw [Flow.map_zero_apply, levelSlice_coe])).1

/-- **The target of the trajectory through `[s, π / 2]`** is the point `[s]` of the minimum circle
`C₀ ≅ ℝ / ℤ`. -/
theorem tendsto_heightFlow_levelSlice_atTop (s : ℝ) :
    Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ (levelSlice s)) atTop
      (𝓝 (criticalCircle (-1) (.inr rfl) s)) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact (tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi hh hpos heven hhp hn
    (isMIntegralCurve_heightFlow hh hpos heven hhp hn _) (θ := π / 2)
    ⟨by positivity, by linarith [pi_pos]⟩
    (by rw [Flow.map_zero_apply, levelSlice_coe])).2

/-- **The source map is the double cover.** A trajectory from `C₁` to `C₀` corresponding to the
point `[s]` of `ℝ / 2ℤ` starts at the point `[s]` of `C₁ ≅ ℝ / ℤ`. So the source map
`𝓜(C₁, C₀) → C₁` is the covering `ℝ / 2ℤ → ℝ / ℤ`, `[s] ↦ [s]`. -/
theorem tendsto_heightFlow_atBot_of_trajectoryHomeomorph_eq
    (x : connectingSet hh hpos heven hhp hn) {s : ℝ}
    (hs : trajectoryHomeomorph hh hpos heven hhp hn (Quotient.mk _ x) = s) :
    Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ x) atBot
      (𝓝 (criticalCircle 1 (.inl rfl) s)) := by
  obtain ⟨τ, hτ⟩ := (trajectoryHomeomorph_mk_eq_iff hh hpos heven hhp hn x s).1 hs
  simp only [← hτ, ← Flow.map_add]
  exact (tendsto_heightFlow_levelSlice_atBot hh hpos heven hhp hn s).comp
    (tendsto_atBot_add_const_right _ τ tendsto_id)

/-- **The target map is the double cover.** A trajectory from `C₁` to `C₀` corresponding to the
point `[s]` of `ℝ / 2ℤ` ends at the point `[s]` of `C₀ ≅ ℝ / ℤ`. So the target map
`𝓜(C₁, C₀) → C₀` is the same covering `ℝ / 2ℤ → ℝ / ℤ`, `[s] ↦ [s]`. -/
theorem tendsto_heightFlow_atTop_of_trajectoryHomeomorph_eq
    (x : connectingSet hh hpos heven hhp hn) {s : ℝ}
    (hs : trajectoryHomeomorph hh hpos heven hhp hn (Quotient.mk _ x) = s) :
    Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ x) atTop
      (𝓝 (criticalCircle (-1) (.inr rfl) s)) := by
  obtain ⟨τ, hτ⟩ := (trajectoryHomeomorph_mk_eq_iff hh hpos heven hhp hn x s).1 hs
  simp only [← hτ, ← Flow.map_add]
  exact (tendsto_heightFlow_levelSlice_atTop hh hpos heven hhp hn s).comp
    (tendsto_atTop_add_const_right _ τ tendsto_id)

end KleinBottle

end TauCeti
