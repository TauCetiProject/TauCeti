/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.AddHaar
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary vanishing on flat boundary pieces

On a finite-dimensional real inner product space, a Sobolev function `u ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`)
that vanishes almost everywhere on the negative half-ball `{z ∈ B(y, δ) | ⟪ν, z - y⟫ < 0}` and
agrees almost everywhere on the positive half-ball `{z ∈ B(y, δ) | 0 < ⟪ν, z - y⟫}` with a
function `f` continuous on `{z ∈ B(y, δ) | 0 ≤ ⟪ν, z - y⟫}` forces `f y = 0`. In particular, a
function in `W^{1,p}_0(Ω)` with a representative continuous on the positive side up to a flat
boundary piece vanishes on that boundary piece.

To include `p = ∞` and arbitrary additive Haar measures, the proof passes to `volume` and lowers
the exponent to `p = 1` on the ball `B(y, δ)`, multiplies by a smooth compactly supported cutoff
equal to `1` at `y`, extends by zero, and rotates into normal-tangential coordinates along
`e = ‖ν‖⁻¹ • ν`. Because the cut-off extension vanishes on `{x₁ < 0}`, its restriction to the
half-space `{0 < x₁}` extends by zero to a Sobolev function on the whole space, so its half-space
trace vanishes (`TauCeti.W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero`), while
continuity on `{0 ≤ x₁}` identifies that trace with `χ f` on `{x₁ = 0}`
(`TauCeti.W1p.halfSpaceTrace_apply_ae_of_continuousOn`).

## Main results

* `TauCeti.W1p.eq_zero_of_ae_eq_zero_of_inner_lt`: vanishing at `y` of a half-ball continuous
  representative of a Sobolev function that vanishes on the opposite half-ball.
* `TauCeti.W1p.eq_zero_of_mem_w1p0Submodule_of_inner_lt`: specialization to `u ∈ W^{1,p}_0(Ω)` at a
  flat boundary point where one side of a ball lies in `Ω` and the other in `Ωᶜ`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5 (traces and zero-extension
  characterization).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §9.3 and
  Proposition 9.18.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ContDiff ENNReal Gradient InnerProductSpace

section Helpers

private theorem ae_indicator_eq_of_restrict {E' F : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    [NormedAddCommGroup F] {G H : WithLp 2 (ℝ × E') → F}
    (hpos : G =ᵐ[volume.restrict (normalHalfSpace (E := E') 0)] H)
    (hneg : H =ᵐ[volume.restrict {x : WithLp 2 (ℝ × E') | x.fst < 0}] 0) :
    (normalHalfSpace (E := E') 0 : Set (WithLp 2 (ℝ × E'))).indicator G =ᵐ[volume] H := by
  have hpos_m := (normalHalfSpace (E := E') 0).isOpen.measurableSet
  have hneg_m := (isOpen_lt (by fun_prop) continuous_const :
    IsOpen {x : WithLp 2 (ℝ × E') | x.fst < 0}).measurableSet
  have hzero := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_setOf_fst_eq (E := E') volume 0)
  filter_upwards [(ae_restrict_iff' hpos_m).1 hpos, (ae_restrict_iff' hneg_m).1 hneg, hzero] with
    x h1 h2 h3
  rcases lt_trichotomy x.fst 0 with hlt | heq | hgt
  · rw [indicator_of_notMem ((mem_normalHalfSpace 0 x).not.2 (not_lt.2 hlt.le)), h2 hlt,
      Pi.zero_apply]
  · exact absurd heq h3
  · rw [indicator_of_mem ((mem_normalHalfSpace 0 x).2 hgt), h1 ((mem_normalHalfSpace 0 x).2 hgt)]

/-- A whole-space `W^{1,1}` function on `ℝ × E'` vanishing a.e. on `{x₁ < 0}` has zero
half-space trace on `{x₁ = 0}`. -/
private theorem halfSpaceTrace_restrictL_eq_zero_of_neg {E' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E'))) ⊤ 1)
    (hw_neg : W1p.value w =ᵐ[volume.restrict {x : WithLp 2 (ℝ × E') | x.fst < 0}] 0) :
    W1p.halfSpaceTrace ENNReal.one_ne_top 0 (W1p.restrictL le_top w) = 0 := by
  let Hneg : Opens (WithLp 2 (ℝ × E')) :=
    ⟨{x | x.fst < 0}, isOpen_lt (by fun_prop) continuous_const⟩
  have hgrad_neg : W1p.gradient w =ᵐ[volume.restrict {x : WithLp 2 (ℝ × E') | x.fst < 0}] 0 := by
    have hH : (Hneg : Set (WithLp 2 (ℝ × E'))) = {x | x.fst < 0} := Opens.coe_mk
    have hw_neg' : W1p.value w =ᵐ[volume.restrict Hneg] 0 := by rwa [hH]
    have hgrad := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero le_top hw_neg'
    rwa [hH] at hgrad
  have hpos_m := (normalHalfSpace (E := E') 0).isOpen.measurableSet
  have hind_v := coeFn_extendByZeroLpₗᵢ ℝ hpos_m.nullMeasurableSet (subset_univ _)
    (W1p.value (W1p.restrictL (U := normalHalfSpace 0) le_top w))
  have hind_g := coeFn_extendByZeroLpₗᵢ ℝ hpos_m.nullMeasurableSet (subset_univ _)
    (W1p.gradient (W1p.restrictL (U := normalHalfSpace 0) le_top w))
  simp only [Opens.coe_top, Measure.restrict_univ] at hind_v hind_g
  have hjet : Sobolev1JetLp.extendByZeroₗᵢ le_top
      (W1p.restrictL (U := normalHalfSpace 0) le_top w :
        Sobolev1JetLp volume (normalHalfSpace (E := E') 0) 1) =
      (w : Sobolev1JetLp volume ⊤ 1) := by
    refine Sobolev1JetLp.ext (Lp.ext ?_) (Lp.ext ?_)
    · rw [Sobolev1JetLp.value_extendByZeroₗᵢ, ← W1p.value_coe, ← W1p.value_coe]
      simp only [Opens.coe_top, Measure.restrict_univ]
      exact hind_v.trans (ae_indicator_eq_of_restrict (W1p.value_restrictL_ae le_top w) hw_neg)
    · rw [Sobolev1JetLp.gradient_extendByZeroₗᵢ, ← W1p.gradient_coe, ← W1p.gradient_coe]
      simp only [Opens.coe_top, Measure.restrict_univ]
      exact hind_g.trans
        (ae_indicator_eq_of_restrict (W1p.gradient_restrictL_ae le_top w) hgrad_neg)
  rw [← W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero ENNReal.one_ne_top 0
    (W1p.restrictL le_top w), hjet]
  exact w.property

/-- A whole-space `W^{1,1}` function on `ℝ × E'` vanishing a.e. on `{x₁ < 0}` and agreeing a.e.
on `{0 < x₁}` with a function continuous on `{0 ≤ x₁}` vanishes everywhere on `{x₁ = 0}`. -/
private theorem eq_zero_of_halfSpace_continuous {E' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E'))) ⊤ 1)
    (hw_neg : W1p.value w =ᵐ[volume.restrict {x : WithLp 2 (ℝ × E') | x.fst < 0}] 0)
    {h : WithLp 2 (ℝ × E') → ℝ} (hh : ContinuousOn h {x | 0 ≤ x.fst})
    (hwh : W1p.value (W1p.restrictL (U := normalHalfSpace 0) le_top w)
      =ᵐ[volume.restrict (normalHalfSpace (E := E') 0)] h) :
    ∀ z' : E', h (WithLp.toLp 2 (0, z')) = 0 := by
  have htrace_zero := halfSpaceTrace_restrictL_eq_zero_of_neg w hw_neg
  have htrace_ae := W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.one_ne_top 0 hh hwh
  let slice : E' → ℝ := fun z' => h (WithLp.toLp 2 (0, z'))
  have hslice_ae : slice =ᵐ[volume] 0 := by
    have hT0 : (W1p.halfSpaceTrace ENNReal.one_ne_top 0 (W1p.restrictL le_top w) : E' → ℝ)
        =ᵐ[volume] 0 :=
      htrace_zero ▸ Lp.coeFn_zero ℝ 1 (volume : Measure E')
    filter_upwards [htrace_ae, hT0] with z' h1 h2
    dsimp only [slice]
    rw [← h1, h2]
  have hslice_cont : Continuous slice := by
    have hfst : Continuous fun z' : E' => (WithLp.toLp 2 ((0 : ℝ), z')) := by fun_prop
    refine hh.comp_continuous hfst fun _ => ?_
    simp
  have hslice_eq : slice = 0 :=
    (Continuous.ae_eq_iff_eq volume hslice_cont continuous_const).1 hslice_ae
  exact congrFun hslice_eq

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Rigid change of coordinates sending `(t, z')` to `y + (t • e + z')`, so `x₁ = ⟪e, g x - y⟫`. -/
private def flatBoundaryEquiv (y e : E) (he : ‖e‖ = 1) :
    WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) ≃ᵃⁱ[ℝ] E :=
  (lineOrthogonalIsometry e he).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E y)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem flatBoundaryEquiv_apply (y e : E) (he : ‖e‖ = 1)
    (x : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ)) :
    flatBoundaryEquiv y e he x = y + lineOrthogonalIsometry e he x :=
  rfl

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem flatBoundaryEquiv_zero (y e : E) (he : ‖e‖ = 1) :
    flatBoundaryEquiv y e he 0 = y := by
  simp [flatBoundaryEquiv]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem inner_flatBoundaryEquiv_sub (y e : E) (he : ‖e‖ = 1)
    (x : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ)) :
    ⟪e, flatBoundaryEquiv y e he x - y⟫_ℝ = x.fst := by
  rw [flatBoundaryEquiv_apply, add_sub_cancel_left]
  calc
    ⟪e, lineOrthogonalIsometry e he x⟫_ℝ
        = ((lineOrthogonalIsometry e he).symm (lineOrthogonalIsometry e he x)).fst :=
          (lineOrthogonalIsometry_symm_fst e he _).symm
    _ = x.fst := by simp

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Multiplying `f` by a cutoff `χ` supported in `ball y δ` and extending by zero outside the ball
preserves continuity on `{z | 0 ≤ ⟪e, z - y⟫}`. -/
private theorem continuousOn_indicator_mul_cutoff {y e : E} {δ : ℝ} {χ f : E → ℝ}
    (hχ : Continuous χ) (hχts : tsupport χ ⊆ ball y δ)
    (hf : ContinuousOn f (ball y δ ∩ {z | 0 ≤ ⟪e, z - y⟫_ℝ})) :
    ContinuousOn ((ball y δ).indicator fun z => χ z * f z) {z | 0 ≤ ⟪e, z - y⟫_ℝ} := by
  refine continuousOn_of_locally_continuousOn fun z _ => ?_
  by_cases hzB : z ∈ ball y δ
  · refine ⟨ball y δ, isOpen_ball, hzB, ?_⟩
    rw [inter_comm]
    exact (hχ.continuousOn.mul hf).congr fun w hw => indicator_of_mem hw.1 _
  · have hzc : z ∈ (tsupport χ)ᶜ := fun h => hzB (hχts h)
    refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport _).isOpen_compl, hzc, ?_⟩
    refine (continuousOn_const (c := (0 : ℝ))).congr fun w hw => ?_
    have hχw : χ w = 0 := image_eq_zero_of_notMem_tsupport hw.2
    by_cases hwB : w ∈ ball y δ
    · simp [indicator_of_mem hwB, hχw]
    · simp [indicator_of_notMem hwB]

/-- Cut off `u₁ ∈ W^{1,1}(B(y, δ))` by `χ` and extend by zero to `⊤`. -/
private def flatBoundaryCutExt {y : E} {δ : ℝ}
    (u₁ : W1p volume ⟨ball y δ, isOpen_ball⟩ 1)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ} (hM0 : 0 ≤ M) (hχM : ∀ z, |χ z| ≤ M)
    (hgradM : ∀ z, ‖∇ χ z‖ ≤ M) (hχc : HasCompactSupport χ) (hχts : tsupport χ ⊆ ball y δ) :
    W1p volume (⊤ : Opens E) 1 :=
  let vB := W1p.contDiffSMul χ hχ hM0 (fun z _ => hχM z) (fun z _ => hgradM z) u₁
  let hvB := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.one_ne_top
    hχ hM0 (fun z _ => hχM z) (fun z _ => hgradM z) hχc hχts u₁
  (W1p0.extendByZeroL le_top ⟨vB, hvB⟩ : W1p volume ⊤ 1)

/-- Cut off `u₁ ∈ W^{1,1}(B(y, δ))` by `χ`, extend by zero, and pull back to `ℝ × (ℝ ∙ e)ᗮ`. -/
private def flatBoundaryPullback {y e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (u₁ : W1p volume ⟨ball y δ, isOpen_ball⟩ 1)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ} (hM0 : 0 ≤ M) (hχM : ∀ z, |χ z| ≤ M)
    (hgradM : ∀ z, ‖∇ χ z‖ ≤ M) (hχc : HasCompactSupport χ) (hχts : tsupport χ ⊆ ball y δ) :
    W1p volume (⊤ : Opens (WithLp 2 (ℝ × (ℝ ∙ e)ᗮ))) 1 :=
  W1p.compAffineIsometryEquivL (flatBoundaryEquiv y e he) (U := ⊤) (by simp)
    (flatBoundaryCutExt u₁ hχ hM0 hχM hgradM hχc hχts)

private theorem value_flatBoundaryPullback_ae {y e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (u₁ : W1p volume ⟨ball y δ, isOpen_ball⟩ 1)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ} (hM0 : 0 ≤ M) (hχM : ∀ z, |χ z| ≤ M)
    (hgradM : ∀ z, ‖∇ χ z‖ ≤ M) (hχc : HasCompactSupport χ) (hχts : tsupport χ ⊆ ball y δ) :
    ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × (ℝ ∙ e)ᗮ))),
      W1p.value (flatBoundaryPullback he u₁ hχ hM0 hχM hgradM hχc hχts) x =
        (ball y δ).indicator (fun z => χ z * W1p.value u₁ z) (flatBoundaryEquiv y e he x) := by
  let vB := W1p.contDiffSMul χ hχ hM0 (fun z _ => hχM z) (fun z _ => hgradM z) u₁
  let hvB := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.one_ne_top
    hχ hM0 (fun z _ => hχM z) (fun z _ => hgradM z) hχc hχts u₁
  let g := flatBoundaryEquiv y e he
  have hB_ae : ∀ᵐ z ∂(volume : Measure E), z ∈ ball y δ → W1p.value vB z = χ z * W1p.value u₁ z :=
    (ae_restrict_iff' isOpen_ball.measurableSet).1 (W1p.value_contDiffSMul_ae hχ hM0 _ _ u₁)
  have hval : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × (ℝ ∙ e)ᗮ))),
      W1p.value (flatBoundaryPullback he u₁ hχ hM0 hχM hgradM hχc hχts) x =
        W1p.value (flatBoundaryCutExt u₁ hχ hM0 hχM hgradM hχc hχts)
          (flatBoundaryEquiv y e he x) := by
    unfold flatBoundaryPullback
    have hcomp := W1p.value_compAffineIsometryEquivL_ae (flatBoundaryEquiv y e he) (U := ⊤)
      (by simp) (flatBoundaryCutExt u₁ hχ hM0 hχM hgradM hχc hχts)
    simpa only [Opens.coe_top, Measure.restrict_univ] using hcomp.mono fun x hx => hx
  have hw_ind := W1p0.value_extendByZeroL_top_ae
    (⟨vB, hvB⟩ : W1p0 volume ⟨ball y δ, isOpen_ball⟩ 1)
  filter_upwards [hval, g.measurePreserving.quasiMeasurePreserving.ae hw_ind,
    g.measurePreserving.quasiMeasurePreserving.ae hB_ae] with x h1 h2 h3
  rw [h1]
  dsimp only [flatBoundaryCutExt]
  rw [h2]
  by_cases hgB : g x ∈ ball y δ
  · rw [indicator_of_mem (by rwa [Opens.coe_mk]), h3 hgB, indicator_of_mem hgB]
  · rw [indicator_of_notMem (by rwa [Opens.coe_mk]), indicator_of_notMem hgB]

private theorem flatBoundaryPullback_neg_ae {y e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (u₁ : W1p volume ⟨ball y δ, isOpen_ball⟩ 1)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ} (hM0 : 0 ≤ M) (hχM : ∀ z, |χ z| ≤ M)
    (hgradM : ∀ z, ‖∇ χ z‖ ≤ M) (hχc : HasCompactSupport χ) (hχts : tsupport χ ⊆ ball y δ)
    (hu0 : W1p.value u₁ =ᵐ[volume.restrict (ball y δ ∩ {z | ⟪e, z - y⟫_ℝ < 0})] 0) :
    W1p.value (flatBoundaryPullback he u₁ hχ hM0 hχM hgradM hχc hχts)
      =ᵐ[volume.restrict {x : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) | x.fst < 0}] 0 := by
  let g := flatBoundaryEquiv y e he
  have hval := value_flatBoundaryPullback_ae he u₁ hχ hM0 hχM hgradM hχc hχts
  have hu0_ae : ∀ᵐ z ∂(volume : Measure E),
      z ∈ ball y δ ∩ {z | ⟪e, z - y⟫_ℝ < 0} → W1p.value u₁ z = 0 :=
    (ae_restrict_iff'
      (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)).measurableSet).1 hu0
  have ho : IsOpen {x : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) | x.fst < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ae_restrict_of_ae hval,
    ae_restrict_of_ae (g.measurePreserving.quasiMeasurePreserving.ae hu0_ae),
    ae_restrict_mem ho.measurableSet] with x h1 h2 hx
  rw [h1]
  by_cases hgB : g x ∈ ball y δ
  · have hinner : ⟪e, g x - y⟫_ℝ < 0 := by
      dsimp only [g]
      rw [inner_flatBoundaryEquiv_sub]
      exact hx
    rw [indicator_of_mem hgB, h2 ⟨hgB, hinner⟩, mul_zero, Pi.zero_apply]
  · rw [indicator_of_notMem hgB, Pi.zero_apply]

private theorem flatBoundaryPullback_pos_ae {y e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (u₁ : W1p volume ⟨ball y δ, isOpen_ball⟩ 1)
    {χ f : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ} (hM0 : 0 ≤ M) (hχM : ∀ z, |χ z| ≤ M)
    (hgradM : ∀ z, ‖∇ χ z‖ ≤ M) (hχc : HasCompactSupport χ) (hχts : tsupport χ ⊆ ball y δ)
    (huf : W1p.value u₁ =ᵐ[volume.restrict (ball y δ ∩ {z | 0 < ⟪e, z - y⟫_ℝ})] f) :
    W1p.value
        (W1p.restrictL (U := normalHalfSpace 0) le_top
          (flatBoundaryPullback he u₁ hχ hM0 hχM hgradM hχc hχts))
      =ᵐ[volume.restrict (normalHalfSpace (E := (ℝ ∙ e)ᗮ) 0)]
        ((ball y δ).indicator fun z => χ z * f z) ∘ flatBoundaryEquiv y e he := by
  let g := flatBoundaryEquiv y e he
  let w' := flatBoundaryPullback he u₁ hχ hM0 hχM hgradM hχc hχts
  have hval := value_flatBoundaryPullback_ae he u₁ hχ hM0 hχM hgradM hχc hχts
  have huf_ae : ∀ᵐ z ∂(volume : Measure E),
      z ∈ ball y δ ∩ {z | 0 < ⟪e, z - y⟫_ℝ} → W1p.value u₁ z = f z :=
    (ae_restrict_iff'
      (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).measurableSet).1 huf
  filter_upwards [W1p.value_restrictL_ae (le_top : normalHalfSpace 0 ≤ ⊤) w',
    ae_restrict_of_ae hval,
    ae_restrict_of_ae (g.measurePreserving.quasiMeasurePreserving.ae huf_ae),
    ae_restrict_mem (normalHalfSpace (E := (ℝ ∙ e)ᗮ) 0).isOpen.measurableSet] with
    x hres h1 h2 hx
  rw [hres, h1, Function.comp_apply]
  by_cases hgB : g x ∈ ball y δ
  · have hinner : 0 < ⟪e, g x - y⟫_ℝ := by
      dsimp only [g]
      rw [inner_flatBoundaryEquiv_sub]
      exact (mem_normalHalfSpace 0 x).1 hx
    rw [indicator_of_mem hgB, h2 ⟨hgB, hinner⟩]
    exact (indicator_of_mem hgB (fun z => χ z * f z)).symm
  · rw [indicator_of_notMem hgB]
    exact (indicator_of_notMem hgB (fun z => χ z * f z)).symm

/-- Specialization of `W1p.eq_zero_of_ae_eq_zero_of_inner_lt` to `volume`, unit normal `e`,
exponent `1`, and the ball `B(y, δ)`. -/
private theorem eq_zero_of_volume_one {y e : E} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (u₁ : W1p volume ⟨ball y δ, isOpen_ball⟩ 1) {f : E → ℝ}
    (hf : ContinuousOn f (ball y δ ∩ {z | 0 ≤ ⟪e, z - y⟫_ℝ}))
    (hu0 : W1p.value u₁ =ᵐ[volume.restrict (ball y δ ∩ {z | ⟪e, z - y⟫_ℝ < 0})] 0)
    (huf : W1p.value u₁ =ᵐ[volume.restrict (ball y δ ∩ {z | 0 < ⟪e, z - y⟫_ℝ})] f) :
    f y = 0 := by
  obtain ⟨χ, M, hχ, -, hχ_one, hχc, hχts, hM0, hχM, hgradM⟩ :=
    (isCompact_singleton (x := y)).exists_contDiff_cutoff_with_bounds isOpen_ball
      (singleton_subset_iff.2 (mem_ball_self hδ))
  let w' := flatBoundaryPullback he u₁ hχ hM0 hχM hgradM hχc hχts
  let g := flatBoundaryEquiv y e he
  let gFun : E → ℝ := (ball y δ).indicator fun z => χ z * f z
  have hw_neg := flatBoundaryPullback_neg_ae he u₁ hχ hM0 hχM hgradM hχc hχts hu0
  have hw_pos := flatBoundaryPullback_pos_ae he u₁ hχ hM0 hχM hgradM hχc hχts huf
  have hgFun : ContinuousOn (gFun ∘ g) {x : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) | 0 ≤ x.fst} := by
    refine (continuousOn_indicator_mul_cutoff hχ.continuous hχts hf).comp g.continuous.continuousOn
      fun x hx => ?_
    rw [mem_ofPred_eq, inner_flatBoundaryEquiv_sub]
    exact hx
  have h0 := eq_zero_of_halfSpace_continuous w' hw_neg hgFun hw_pos 0
  have hχy : χ y = 1 := interior_subset (hχ_one rfl)
  have hg0 : g (WithLp.toLp 2 (0, (0 : (ℝ ∙ e)ᗮ))) = y := by
    have hzero : (WithLp.toLp 2 (0, (0 : (ℝ ∙ e)ᗮ)) : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ)) = 0 := by
      rw [Prod.mk_zero_zero, WithLp.toLp_zero]
    dsimp only [g]
    rw [hzero, flatBoundaryEquiv_zero]
  dsimp only [Function.comp_apply, gFun] at h0
  rw [hg0, indicator_of_mem (mem_ball_self hδ), hχy, one_mul] at h0
  exact h0

end Helpers

section PublicAPI

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Boundary vanishing on a flat boundary piece.** Let `U ⊆ E` be open and `u ∈ W^{1,p}(U)`
(`1 ≤ p ≤ ∞`). If on a ball `B(y, δ) ⊆ U` around `y`, `u` vanishes almost everywhere on the
negative half-ball `{⟪ν, z - y⟫ < 0}` (`ν ≠ 0`) and agrees almost everywhere on the positive
half-ball `{0 < ⟪ν, z - y⟫}` with a function `f` continuous on `{0 ≤ ⟪ν, z - y⟫}`, then `f y = 0`.
-/
theorem W1p.eq_zero_of_ae_eq_zero_of_inner_lt {y ν : E} (hν : ν ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hBU : ball y δ ⊆ (U : Set E)) {u : W1p mu U p} {f : E → ℝ}
    (hf : ContinuousOn f (ball y δ ∩ {z | 0 ≤ ⟪ν, z - y⟫_ℝ}))
    (hu0 : W1p.value u =ᵐ[mu.restrict (ball y δ ∩ {z | ⟪ν, z - y⟫_ℝ < 0})] 0)
    (huf : W1p.value u =ᵐ[mu.restrict (ball y δ ∩ {z | 0 < ⟪ν, z - y⟫_ℝ})] f) :
    f y = 0 := by
  let e : E := ‖ν‖⁻¹ • ν
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hν)]
  have hsign (z : E) : ⟪e, z - y⟫_ℝ = ‖ν‖⁻¹ * ⟪ν, z - y⟫_ℝ := by
    simp [e, inner_smul_left]
  have hinv_pos : 0 < ‖ν‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hν)
  have hset_ge : {z | 0 ≤ ⟪e, z - y⟫_ℝ} = {z | 0 ≤ ⟪ν, z - y⟫_ℝ} := by
    ext z; simp [hsign, mul_nonneg_iff_of_pos_left hinv_pos]
  have hset_lt : {z | ⟪e, z - y⟫_ℝ < 0} = {z | ⟪ν, z - y⟫_ℝ < 0} := by
    ext z; simp [hsign, mul_neg_iff, hinv_pos, hinv_pos.not_gt]
  have hset_gt : {z | 0 < ⟪e, z - y⟫_ℝ} = {z | 0 < ⟪ν, z - y⟫_ℝ} := by
    ext z; simp [hsign, mul_pos_iff_of_pos_left hinv_pos]
  let B : Opens E := ⟨ball y δ, isOpen_ball⟩
  have hBU' : B ≤ U := by
    change (B : Set E) ⊆ (U : Set E)
    rw [Opens.coe_mk]
    exact hBU
  have : IsFiniteMeasure (volume.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  let u₁ : W1p volume B 1 :=
    W1p.ofExponentLE Fact.out (W1p.restrictL hBU' (W1p.addHaarEquivL mu volume u))
  have hac := (Measure.absolutelyContinuous_isAddHaarMeasure volume mu)
  have hval_u₁ : W1p.value u₁ =ᵐ[volume.restrict (B : Set E)] W1p.value u := by
    have h1 : W1p.value u₁ =ᵐ[volume.restrict B]
        W1p.value (W1p.restrictL hBU' (W1p.addHaarEquivL mu volume u)) := by
      rw [W1p.coeFn_value_ofExponentLE]
    have h2 := W1p.value_restrictL_ae hBU' (W1p.addHaarEquivL mu volume u)
    have h3 := ae_restrict_of_ae_restrict_of_subset hBU (W1p.value_addHaarEquivL_ae mu volume u)
    exact h1.trans (h2.trans h3)
  have hu0' : W1p.value u₁ =ᵐ[volume.restrict (ball y δ ∩ {z | ⟪e, z - y⟫_ℝ < 0})] 0 := by
    rw [hset_lt]
    exact Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hval_u₁)
      (hu0.filter_mono (hac.restrict _).ae_le)
  have huf' : W1p.value u₁ =ᵐ[volume.restrict (ball y δ ∩ {z | 0 < ⟪e, z - y⟫_ℝ})] f := by
    rw [hset_gt]
    exact Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hval_u₁)
      (huf.filter_mono (hac.restrict _).ae_le)
  exact eq_zero_of_volume_one he hδ u₁ (hset_ge ▸ hf) hu0' huf'

/-- **Converse boundary vanishing at a flat boundary point of `W^{1,p}_0(Ω)`.** Let
`u ∈ W^{1,p}_0(Ω)` (`1 ≤ p ≤ ∞`) agree almost everywhere on `Ω` with `f`. If at `y` there exist
`ν ≠ 0` and `δ > 0` such that the negative half-ball `{z ∈ B(y, δ) | ⟪ν, z - y⟫ < 0}` lies
outside `Ω`, the positive half-ball `{z ∈ B(y, δ) | 0 < ⟪ν, z - y⟫}` lies inside `Ω`, and `f`
is continuous on `{z ∈ B(y, δ) | 0 ≤ ⟪ν, z - y⟫}`, then `f y = 0`. -/
theorem W1p.eq_zero_of_mem_w1p0Submodule_of_inner_lt {Omega : Opens E} {u : W1p mu Omega p}
    (hu0 : u ∈ w1p0Submodule mu Omega p) {y ν : E} (hν : ν ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hneg : ball y δ ∩ {z | ⟪ν, z - y⟫_ℝ < 0} ⊆ (Omega : Set E)ᶜ)
    (hpos : ball y δ ∩ {z | 0 < ⟪ν, z - y⟫_ℝ} ⊆ (Omega : Set E))
    {f : E → ℝ} (hf : ContinuousOn f (ball y δ ∩ {z | 0 ≤ ⟪ν, z - y⟫_ℝ}))
    (huf : W1p.value u =ᵐ[mu.restrict Omega] f) : f y = 0 := by
  let w : W1p mu ⊤ p := (W1p0.extendByZeroL le_top ⟨u, hu0⟩ : W1p mu ⊤ p)
  have hw_ae := W1p0.value_extendByZeroL_top_ae (⟨u, hu0⟩ : W1p0 mu Omega p)
  have hw_neg : W1p.value w =ᵐ[mu.restrict (ball y δ ∩ {z | ⟪ν, z - y⟫_ℝ < 0})] 0 := by
    filter_upwards [ae_restrict_of_ae hw_ae,
      ae_restrict_mem
        (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)).measurableSet]
      with z hz hzm
    rw [hz, indicator_of_notMem (hneg hzm), Pi.zero_apply]
  have hw_pos : W1p.value w =ᵐ[mu.restrict (ball y δ ∩ {z | 0 < ⟪ν, z - y⟫_ℝ})] f := by
    filter_upwards [ae_restrict_of_ae hw_ae, ae_restrict_of_ae_restrict_of_subset hpos huf,
      ae_restrict_mem
        (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).measurableSet]
      with z hz hzf hzm
    rw [hz, indicator_of_mem (hpos hzm), hzf]
  exact W1p.eq_zero_of_ae_eq_zero_of_inner_lt hν hδ (subset_univ _) hf hw_neg hw_pos

end PublicAPI

end TauCeti
