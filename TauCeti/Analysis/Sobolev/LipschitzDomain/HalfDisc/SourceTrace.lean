/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Pullback of the flat trace under a change of source coordinates

The flat trace commutes with the Sobolev pullback for a change of variables between half-discs
with dominated pushforward of the flat-segment measure. A lower bound for the absolute derivative
of the induced tangential map supplies that domination.

For the trace identity, the pullback on the interior Sobolev space and the pullback on the
boundary `Lᵖ` space are both bounded. On the restrictions of test functions the trace is the
pointwise boundary restriction, so the identity extends by density.

## Main declarations

* `TauCeti.map_euclideanHausdorffMeasure_restrict_halfDiscFlatSegment_le_smul_of_le_abs_deriv`:
  domination of the flat-segment pushforward by a lower bound on the tangential derivative.
* `TauCeti.W1p.halfDiscFlatTrace_compL_ae`: the flat trace of a Sobolev pullback is the pullback of
  the flat trace, for all finite `1 ≤ p < ∞`.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

local notation "Plane" => WithLp 2 (ℝ × ℝ)

/-- On an open interval, a nowhere zero derivative gives differentiability and injectivity. -/
private theorem differentiableOn_injOn_Ioo_of_deriv_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Ioo a b, deriv g t ≠ 0) :
    DifferentiableOn ℝ g (Ioo a b) ∧ InjOn g (Ioo a b) := by
  have hg : DifferentiableOn ℝ g (Ioo a b) := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (hderiv t ht)).differentiableWithinAt
  have hne {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) : g x ≠ g y := by
    intro heq
    have hsub : Icc x y ⊆ Ioo a b := fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    obtain ⟨t, ht, ht0⟩ := exists_deriv_eq_zero hxy (hg.continuousOn.mono hsub) heq
    exact hderiv t (hsub ⟨ht.1.le, ht.2.le⟩) ht0
  refine ⟨hg, fun x hx y hy hxy => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact (hne hx hy h hxy).elim
  · exact h
  · exact (hne hy hx h hxy.symm).elim

/-- Suppose `Φ (0,t) = (0,g t)` and `g t ∈ [-r,r]` for `-ρ < t < ρ`. If the absolute derivative
of `g` on this interval is bounded below by `c > 0`, the pushforward along `Φ` of the radius-`ρ`
flat-segment measure is at most `c⁻¹` times the radius-`r` flat-segment measure. -/
theorem map_euclideanHausdorffMeasure_restrict_halfDiscFlatSegment_le_smul_of_le_abs_deriv
    {ρ r c : ℝ} {Φ : Plane → Plane} {g : ℝ → ℝ}
    (hmaps : MapsTo g (Ioo (-ρ) ρ) (Icc (-r) r)) (hc : 0 < c)
    (hderiv : ∀ t ∈ Ioo (-ρ) ρ, c ≤ |deriv g t|)
    (hflat : ∀ t ∈ Ioo (-ρ) ρ, Φ (WithLp.toLp 2 ((0 : ℝ), t)) =
      WithLp.toLp 2 ((0 : ℝ), g t)) :
    ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)).map Φ ≤
      (ENNReal.ofReal c)⁻¹ • (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r) := by
  obtain ⟨hg, hinj⟩ := differentiableOn_injOn_Ioo_of_deriv_ne_zero fun t ht =>
    abs_pos.mp (hc.trans_le (hderiv t ht))
  set ι : ℝ → Plane := fun t => WithLp.toLp 2 ((0 : ℝ), t) with hι_def
  have hι : MeasurableEmbedding ι :=
    (WithLp.isometry_toLp_prodMk_left 2 (β := ℝ) (0 : ℝ)).isClosedEmbedding.measurableEmbedding
  have hdet : ∀ t ∈ Ioo (-ρ) ρ, c ≤ |(fderiv ℝ g t).det| := by
    intro t ht
    simpa only [← toSpanSingleton_deriv, ContinuousLinearMap.det_toSpanSingleton] using hderiv t ht
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure ℝ)
    isOpen_Ioo hg hinj hmaps hc hdet
  have hgm : AEMeasurable g ((volume : Measure ℝ).restrict (Ioo (-ρ) ρ)) :=
    hg.continuousOn.aemeasurable measurableSet_Ioo
  have heq : Φ ∘ ι =ᵐ[(volume : Measure ℝ).restrict (Ioo (-ρ) ρ)] ι ∘ g :=
    (ae_restrict_mem measurableSet_Ioo).mono hflat
  have hΦ : AEMeasurable Φ (((volume : Measure ℝ).restrict (Ioo (-ρ) ρ)).map ι) :=
    hι.aemeasurable_map_iff.2 ((hι.measurable.comp_aemeasurable hgm).congr heq.symm)
  have hρ : (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ) =
      ((volume : Measure ℝ).restrict (Ioo (-ρ) ρ)).map ι := by
    rw [restrict_Ioo_eq_restrict_Icc, hι_def,
      euclideanHausdorffMeasure_restrict_halfDiscFlatSegment]
  have hsource : ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)).map Φ =
      (((volume : Measure ℝ).restrict (Ioo (-ρ) ρ)).map g).map ι := by
    rw [hρ, hΦ.map_map_of_aemeasurable hι.measurable.aemeasurable, Measure.map_congr heq]
    exact (hι.measurable.aemeasurable.map_map_of_aemeasurable hgm).symm
  have htarget : (ENNReal.ofReal c)⁻¹ • (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r) =
      ((ENNReal.ofReal c)⁻¹ • (volume : Measure ℝ).restrict (Icc (-r) r)).map ι := by
    rw [euclideanHausdorffMeasure_restrict_halfDiscFlatSegment, Measure.map_smul _
      hι.measurable.aemeasurable, hι_def]
  rw [hsource, htarget]
  exact Measure.map_mono hmap hι.measurable

/-- Boundary measurability follows from continuity on the closed half-disc. The flat-segment
measure is zero for nonpositive radius. -/
private theorem aemeasurable_restrict_halfDiscFlatSegment_of_continuousOn
    {ρ : ℝ} {Φ : Plane → Plane}
    (hcont : ContinuousOn Φ (closure (halfDisc ρ : Set Plane))) :
    AEMeasurable Φ ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)) := by
  by_cases hρ : 0 < ρ
  · exact (hcont.mono (halfDiscFlatSegment_subset_closure hρ)).aemeasurable
      (measurableSet_halfDiscFlatSegment ρ)
  · have hempty : Ioo (-ρ) ρ = ∅ := Ioo_eq_empty_of_le (by linarith [le_of_not_gt hρ])
    rw [euclideanHausdorffMeasure_restrict_halfDiscFlatSegment, ← restrict_Ioo_eq_restrict_Icc,
      hempty, Measure.restrict_empty, Measure.map_zero]
    exact aemeasurable_zero_measure

/-- A map continuous on the closure of the source half-disc and with bounded interior Sobolev
pullback commutes with the flat trace for finite `1 ≤ p < ∞` if the pushforward of the source
flat-segment measure is dominated by a finite multiple of the target flat-segment measure. -/
theorem W1p.halfDiscFlatTrace_compL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ρ r c L : ℝ} (Φ : Plane → Plane) (hΦ : DifferentiableOn ℝ Φ (halfDisc ρ))
    (hinj : InjOn Φ (halfDisc ρ)) (hmaps : MapsTo Φ (halfDisc ρ) (halfDisc r))
    (hL : ∀ x ∈ (halfDisc ρ : Set Plane), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x ∈ (halfDisc ρ : Set Plane), c ≤ |(fderiv ℝ Φ x).det|)
    (hcont : ContinuousOn Φ (closure (halfDisc ρ : Set Plane)))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hσ : ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)).map Φ ≤
      C • (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r))
    (u : W1p volume (halfDisc r) p) :
    W1p.halfDiscFlatTrace hp ρ (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u) =ᵐ[
      (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)]
      fun x => W1p.halfDiscFlatTrace hp r u (Φ x) := by
  let σ (s : ℝ) := (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment s)
  let ν (s : ℝ) := ((μHE[finrank ℝ ℝ] : Measure Plane).restrict
    (frontier (halfDisc s : Set Plane))).restrict (halfDiscFlatSegment s)
  have hν (s : ℝ) : ν s = σ s := restrict_frontier_restrict_halfDiscFlatSegment s
  have hmap : (ν ρ).map Φ ≤ C • ν r := by
    rw [hν ρ, hν r]
    exact hσ
  have hm : AEMeasurable Φ (σ ρ) :=
    aemeasurable_restrict_halfDiscFlatSegment_of_continuousOn hcont
  have hmν : AEMeasurable Φ (ν ρ) := (hν ρ).symm ▸ hm
  let B : Lp ℝ p (ν r) →L[ℝ] Lp ℝ p (ν ρ) := Lp.compOfMapLeSmul ℝ hmν hC hmap
  have hB (v : Lp ℝ p (ν r)) : B v =ᵐ[σ ρ] fun x => v (Φ x) :=
    hν ρ ▸ Lp.coeFn_compOfMapLeSmul hmν hC hmap v
  let T := W1p.compL (mu := volume) Φ hp hΦ hinj hmaps hL hc hdet
  have hvol : QuasiMeasurePreserving Φ (volume.restrict (halfDisc ρ : Set Plane))
      (volume.restrict (halfDisc r : Set Plane)) :=
    .of_map_le_smul (hΦ.continuousOn.aemeasurable (halfDisc ρ).isOpen.measurableSet)
      (map_restrict_le_smul_restrict_of_differentiableOn volume
      (halfDisc ρ).isOpen hΦ hinj hmaps hc hdet)
  obtain ⟨_, hΩ⟩ := exists_isLipschitzDomainWith_halfDisc r
  have heq : W1p.halfDiscFlatTrace hp ρ (T u) = B (W1p.halfDiscFlatTrace hp r u) := by
    refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ (isBounded_halfDisc r)).induction_on
      u (isClosed_eq ((W1p.halfDiscFlatTrace hp ρ).continuous.comp T.continuous)
        (B.continuous.comp (W1p.halfDiscFlatTrace hp r).continuous)) fun φ => ?_
    let v : W1p volume (halfDisc r) p :=
      W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ p φ)
    have hv : W1p.value v =ᵐ[volume.restrict (halfDisc r : Set Plane)] φ :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
    have hvalue : W1p.value (T v) =ᵐ[volume.restrict (halfDisc ρ : Set Plane)] φ ∘ Φ :=
      (W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet v).trans (hvol.ae_eq_comp hv)
    have hsource := W1p.halfDiscFlatTrace_ae_eq_of_continuousOn hp
      (φ.continuous.comp_continuousOn hcont) hvalue
    have htarget := W1p.halfDiscFlatTrace_ae_eq_of_continuousOn hp φ.continuous.continuousOn hv
    have hcomp := (QuasiMeasurePreserving.of_map_le_smul hm hσ).ae_eq_comp htarget
    exact Lp.ext ((hsource.trans ((hB _).trans hcomp).symm).filter_mono
      (le_of_eq (congrArg ae (hν ρ))))
  exact (Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ p (ν ρ) => (v : Plane → ℝ)) heq)).trans
    (hB _)

end TauCeti
