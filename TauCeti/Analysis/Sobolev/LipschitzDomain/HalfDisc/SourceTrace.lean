/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Pullback of the flat trace under a change of source coordinates

The flat trace commutes with the Sobolev pullback for a change of variables between half-discs
with dominated pushforward of the flat-segment measure. A lower bound for the absolute derivative
of the induced tangential map supplies that domination.

For the trace identity, the pullback on the interior Sobolev space and the pullback on the
boundary `Lᵖ` space are both bounded. On the restrictions of test functions the trace is the
pointwise boundary restriction, so the identity extends by density.

## Main declarations

* `TauCeti.map_halfDiscFlatSegment_le_smul_of_tangential_deriv`: domination of the flat-segment
  pushforward by a lower bound on the tangential derivative.
* `TauCeti.W1p.halfDiscFlatTrace_compL_ae`: the flat trace of a Sobolev pullback is the pullback of
  the flat trace, for all finite `1 ≤ p < ∞`.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

local notation "Plane" => WithLp 2 (ℝ × ℝ)

/-- A differentiable injective tangential map with `c ≤ |g'|` pushes the flat-segment measure
forward to at most `c⁻¹` times the target flat-segment measure. The endpoints of the source
segment are null, so the hypotheses on the tangential map are only on the open interval. -/
theorem map_halfDiscFlatSegment_le_smul_of_tangential_deriv {ρ r c : ℝ}
    {Φ : Plane → Plane}
    (hΦ : AEMeasurable Φ ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ))) {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (Ioo (-ρ) ρ)) (hinj : InjOn g (Ioo (-ρ) ρ))
    (hmaps : MapsTo g (Ioo (-ρ) ρ) (Icc (-r) r)) (hc : 0 < c)
    (hderiv : ∀ t ∈ Ioo (-ρ) ρ, c ≤ |deriv g t|)
    (hflat : ∀ t ∈ Ioo (-ρ) ρ, Φ (WithLp.toLp 2 ((0 : ℝ), t)) =
      WithLp.toLp 2 ((0 : ℝ), g t)) :
    ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)).map Φ ≤
      (ENNReal.ofReal c)⁻¹ • (μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r) := by
  let ι : ℝ → Plane := fun t => WithLp.toLp 2 ((0 : ℝ), t)
  have hι : Measurable ι :=
    (WithLp.isometry_toLp_prodMk_left 2 (β := ℝ) (0 : ℝ)).continuous.measurable
  have hdet : ∀ t ∈ Ioo (-ρ) ρ, c ≤ |(fderiv ℝ g t).det| := by
    intro t ht
    have hEq : deriv g t = (fderiv ℝ g t).det := by
      rw [ContinuousLinearMap.det, LinearMap.det_ring]
      rfl
    rw [← hEq]
    exact hderiv t ht
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure ℝ)
    isOpen_Ioo hg hinj hmaps hc hdet
  have heq : Φ ∘ ι =ᵐ[(volume : Measure ℝ).restrict (Ioo (-ρ) ρ)] ι ∘ g :=
    (ae_restrict_mem measurableSet_Ioo).mono hflat
  have hΦ' : AEMeasurable Φ (((volume : Measure ℝ).restrict (Ioo (-ρ) ρ)).map ι) := by
    rw [restrict_Ioo_eq_restrict_Icc, ← euclideanHausdorffMeasure_restrict_halfDiscFlatSegment]
    exact hΦ
  rw [euclideanHausdorffMeasure_restrict_halfDiscFlatSegment,
    euclideanHausdorffMeasure_restrict_halfDiscFlatSegment, show
      (fun t : ℝ => WithLp.toLp 2 ((0 : ℝ), t)) = ι from rfl, ← restrict_Ioo_eq_restrict_Icc,
    hΦ'.map_map_of_aemeasurable hι.aemeasurable, Measure.map_congr heq,
    ← AEMeasurable.map_map_of_aemeasurable hι.aemeasurable
      (hg.continuousOn.aemeasurable measurableSet_Ioo), ← Measure.map_smul _ hι.aemeasurable]
  exact Measure.map_mono hmap hι

/-- The flat trace of a Sobolev pullback is the precomposition of the original flat trace with
the change of variables. Continuity up to the source boundary identifies the trace for smooth
inputs. Domination of flat-segment measure makes precomposition on traces well defined and
bounded for `1 ≤ p < ∞`. -/
theorem W1p.halfDiscFlatTrace_compL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ρ r c L : ℝ} (Φ : Plane → Plane) (hΦ : DifferentiableOn ℝ Φ (halfDisc ρ))
    (hinj : InjOn Φ (halfDisc ρ)) (hmaps : MapsTo Φ (halfDisc ρ) (halfDisc r))
    (hL : ∀ x ∈ (halfDisc ρ : Set Plane), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x ∈ (halfDisc ρ : Set Plane), c ≤ |(fderiv ℝ Φ x).det|)
    (hcont : ContinuousOn Φ (closure (halfDisc ρ : Set Plane)))
    (hm : AEMeasurable Φ ((μHE[1] : Measure Plane).restrict (halfDiscFlatSegment ρ)))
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
