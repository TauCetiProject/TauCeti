/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Homothety
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.NearOrbit
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Homothety
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Analysis.Sobolev.Conformal.Homothety.LowerBound
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The linearized operator along the pre-glued composition of two pairs of pants

Composing two pair-of-pants products glues a Floer pair of pants `u'`, whose output converges to an
orbit `x`, into the input `q` of a Floer pair of pants `u` converging to the same orbit. The gluing
theorem of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Gluing` corrects the
pre-glued composition `w_R = preglueComposition q x u u' R`, a map on the plumbed sphere
`ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, to a solution of the plumbed Floer equation. It takes as
a hypothesis right inverses of the linearized operators `D_{w_R} : W^{1,p}_0 → Lᵖ` of the
cylindrical metric of the plumbed sphere, bounded uniformly in `R`. This file constructs them from
right inverses of `D_u` and `D_{u'}` on the pair of pants, that is, when the two pieces are regular.
The gluing theorem then holds with regularity of the two pieces as its hypothesis.

**The construction.** The plumbed sphere carries two charts onto the pair of pants `S`: the
identity, and the inverse of the plumbing map `ψ`, which in real coordinates is a homothety
(`TauCeti.ThricePuncturedSphere.Puncture.inv_re_plumbingFactor_smul_add`). Cut off at the heights
between `3R/8` and `3R/2` of the end `q`, they are cut-off homotheties for the cylindrical metrics,
with constants independent of `R` (`TauCeti.Floer.isCutHomothety_endHeightCutoff_zero`,
`TauCeti.Floer.isCutHomothety_endHeightCutoff_one`), so the abstract linear gluing theorem
`TauCeti.ConformalSobolev.exists_rightInverse_of_isCutHomothety` applies once the coefficient fields
of the operators are compared:

* on the part of the neck covered by the cutoffs, all of `w_R`, `u` and `u' ∘ ψ⁻¹` are close in `C¹`
  to the orbit `x` when `R` is large, so their coefficient fields for the plumbed data are close
  (`TauCeti.SymplecticForm.exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le`);
* below the neck `w_R` is `u` and the plumbed data are those of `u`, beyond it `w_R` is `u' ∘ ψ⁻¹`
  and the plumbed data are the pull-back of those of `u'`, whose coefficient field is the rescaled
  one of `u'` (`TauCeti.SymplecticForm.floerConformalJetCoeff_eq_comp_of_homothety`);
* the slopes of the cutoffs are `O(1/R)` in the metric of the plumbed sphere.

**Rigid pieces.** The same comparison gives lower bounds: if `D_u` and `D_{u'}` are bounded below,
then so are the operators `D_{w_R}`, uniformly in `R`
(`TauCeti.ConformalSobolev.norm_le_mul_norm_jetOperator_of_isCutHomothety`). When both pieces are
regular and rigid, that is, `D_u` and `D_{u'}` are surjective with bounded right inverses and have
zero kernel, the operators `D_{w_R}` are thus uniformly invertible, and there is exactly one
solution near `w_R`, within a radius independent of `R`. This is the local form of the statement
that the solutions on plumbed spheres with long necks near a pair of rigid pairs of pants broken at
an orbit are counted by that pair.

The linear statements need the `C¹` convergence of the two pieces to the orbit without a rate, and
do not use that they solve the Floer equation. Nor is the essential boundedness of the
coefficients along two regular pieces a hypothesis: it follows from the right inverses
(`memLp_floerConformalJetCoeff_of_floerConformalW1pOperator_comp_eq_id`, in the namespace
`TauCeti.SymplecticForm`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`: if `D_u` and
  `D_{u'}` have right inverses, then for every large `R` the operator `D_{w_R}` has a right inverse,
  with norm bounded independently of `R`.
* `exists_eventually_forall_norm_le_mul_norm_floerConformalW1pOperator_preglueComposition`: if `D_u`
  and `D_{u'}` are bounded below, then so is `D_{w_R}` for every large `R`, with a constant
  independent of `R`.
* `exists_eventually_exists_floerOperator_eq_zero_preglueComposition_of_regular`: two regular Floer
  pairs of pants broken at an orbit glue, for every large `R`, to a classical solution of the
  plumbed Floer equation within `C' e^{-κ R}` of the pre-glued composition.
* `exists_pos_eventually_floerOperator_eq_zero_and_unique_preglueComposition_of_ker_eq_bot`: if the
  two regular pairs of pants are also rigid, there is exactly one such solution near the pre-glued
  composition, within a radius independent of `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit and the associativity
  of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on approximate right inverses along a pre-glued curve.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap Real Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q r : Puncture}

namespace Floer

/-- For a neck length `2R ≥ 2`, the pre-glued composition of `C¹` maps is differentiable at the
points of the end `q` at the heights between `0` and `2R`. -/
private theorem differentiableAt_preglueComposition_positiveEndChart (hq : q ≠ inf) {x : ℝ → V}
    (hxc : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u u' : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) {R : ℝ} (hR : 1 ≤ R) {ζ : ℝ × ℝ}
    (h₀ : 0 < ζ.1) (h₁ : ζ.1 < 2 * R) :
    DifferentiableAt ℝ (preglueComposition q x u u' R) (positiveEndChart q ζ) := by
  refine ((contDiffOn_preglueComposition hq hxc hxp hu hu' hR).contDiffAt
    ((isOpen_plumbedSphere q (2 * R)).mem_nhds ⟨mem_thricePuncturedSphereReal_iff.1
      (positiveEndChart_mem_thricePuncturedSphereReal h₀),
        q.ne_plumbingMap_one_of_re_endCoord_le ?_⟩)).differentiableAt one_ne_zero
  have hζ := fst_positiveEndCoord_positiveEndChart q ζ
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hζ
  exact hζ.trans_le h₁.le

/-- **The pre-glued composition is `C¹`-close to the orbit where both pieces are.** If at `ζ` the
maps `u ∘ φ'_q` and the translate by `2R` of `u' ∘ φ_∞` are within `η` of the loop `x`, together
with their derivatives, then the pre-glued composition read in the end chart of `q` is within
`2 η` of `x` there, and its derivative within `2 (B₀ + 1) η` of that of `x`, for a bound `B₀` on the
derivative of the cutoff of the pre-gluing. -/
private theorem norm_preglueComposition_comp_positiveEndChart_sub_le {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u u' : ℝ × ℝ → V} {R B₀ η : ℝ}
    (hR : 1 ≤ R) (hB₀ : ∀ s, |deriv pregluingCutoff s| ≤ B₀) {ζ : ℝ × ℝ}
    (hud : DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ)
    (hvd : DifferentiableAt ℝ (u' ∘ endChart inf) (ζ - (2 * R, 0)))
    (hue : ‖u (positiveEndChart q ζ) - x ζ.2‖ ≤ η)
    (hdue : ‖fderiv ℝ (u ∘ positiveEndChart q) ζ - (snd ℝ ℝ ℝ).smulRight (X ζ.2)‖ ≤ η)
    (hve : ‖u' (endChart inf (ζ - (2 * R, 0))) - x ζ.2‖ ≤ η)
    (hdve : ‖fderiv ℝ (u' ∘ endChart inf) (ζ - (2 * R, 0)) -
      (snd ℝ ℝ ℝ).smulRight (X ζ.2)‖ ≤ η) :
    ‖preglueComposition q x u u' R (positiveEndChart q ζ) - x ζ.2‖ ≤ 2 * η ∧
      ‖fderiv ℝ (preglueComposition q x u u' R ∘ positiveEndChart q) ζ -
        (snd ℝ ℝ ℝ).smulRight (X ζ.2)‖ ≤ 2 * (B₀ + 1) * η := by
  have hB : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  have hz' : ζ - (R, 0) + (R, 0) = ζ := sub_add_cancel _ _
  have hz'' : ζ - (R, 0) - (R, 0) = ζ - (2 * R, 0) := by
    rw [sub_sub, Prod.mk_add_mk, ← two_mul, add_zero]
  have hz₂ : (ζ - ((R, 0) : ℝ × ℝ)).2 = ζ.2 := by simp
  have hw := preglueComposition_comp_positiveEndChart (q := q) (u := u) (u' := u') hxp hR
  have h₀ := norm_preglue_sub_le (x := x) (u := u ∘ positiveEndChart q) (v := u' ∘ endChart inf)
    (R := R) (z := ζ - (R, 0))
  have h₁ := norm_fderiv_preglue_sub_le (x := x) (u := u ∘ positiveEndChart q)
    (v := u' ∘ endChart inf) (R := R) (z := ζ - (R, 0)) (hx _) (by rwa [hz']) (by rwa [hz''])
  rw [hz', hz'', hz₂] at h₀ h₁
  rw [← comp_apply (f := preglueComposition q x u u' R), hw, fderiv_comp_sub]
  refine ⟨h₀.trans ((add_le_add hue hve).trans_eq (two_mul η).symm), h₁.trans ?_⟩
  have h₅ := mul_le_mul (hB₀ (ζ - (R, 0)).1) hue (norm_nonneg _) hB
  have h₆ := mul_le_mul (hB₀ (-(ζ - (R, 0)).1)) hve (norm_nonneg _) hB
  simp only [comp_apply] at h₅ h₆ ⊢
  linarith

/-- **All three maps are `C¹`-close to the orbit on the neck.** Suppose that `u ∘ φ'_q` converges to
the loop `x` in `C¹` as `s → ∞`, and `u' ∘ φ_∞` as `s → -∞`. Then, read in the end chart of `q`, the
pre-glued composition, the map `u` and the map `u'` composed with the inverse plumbing map of neck
length `2R` are within `δ` of `x`, with their derivatives, at the heights between `N` and `2R - N`,
for some `N` which does not depend on `R`. -/
private theorem exists_forall_neck_close (hq : q ≠ inf) {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxc : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    {u u' : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (X t)) atTop (Icc 0 1))
    (hu'x : TendstoUniformlyOn (fun s t ↦ u' (endChart inf (s, t))) x atBot (Icc 0 1))
    (hdu'x : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (X t)) atBot (Icc 0 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ R, 1 ≤ R → ∀ ζ : ℝ × ℝ, ζ.2 ∈ Icc (0 : ℝ) 1 → N ≤ ζ.1 → ζ.1 ≤ 2 * R - N →
      ∀ f ∈ ({preglueComposition q x u u' R, u, fun z ↦ u' ((q.plumbingFactor (2 * R)).re⁻¹ • z +
        -((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter))} :
          Set (ℝ × ℝ → V)), DifferentiableAt ℝ f (positiveEndChart q ζ) ∧
        ‖f (positiveEndChart q ζ) - x ζ.2‖ < δ ∧
        ‖fderiv ℝ (f ∘ positiveEndChart q) ζ - (snd ℝ ℝ ℝ).smulRight (X ζ.2)‖ < δ := by
  obtain ⟨B₀, hB₀⟩ := exists_abs_deriv_pregluingCutoff_le
  have hB : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  set η := δ / (2 * B₀ + 4)
  have hη : 0 < η := by positivity
  have hηδ : (2 * B₀ + 4) * η = δ := by simp only [η]; field_simp
  have hη' : 0 ≤ B₀ * η := by positivity
  simp only [Metric.tendstoUniformlyOn_iff, dist_eq_norm, norm_sub_rev (x _),
    norm_sub_rev ((snd ℝ ℝ ℝ).smulRight _)] at hux hdux hu'x hdu'x
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((hux η hη).and (hdux η hη))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 ((hu'x η hη).and (hdu'x η hη))
  refine ⟨max 1 (max s₁ (-s₂)), fun R hR ζ hζ hN hN' ↦ ?_⟩
  have h₁ : 1 ≤ ζ.1 := (le_max_left _ _).trans hN
  have h₂ : s₁ ≤ ζ.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h₃ : ζ.1 - 2 * R ≤ -1 := by linarith [le_max_left 1 (max s₁ (-s₂))]
  have h₄ : ζ.1 - 2 * R ≤ s₂ := by
    linarith [(le_max_right s₁ (-s₂)).trans (le_max_right 1 (max s₁ (-s₂)))]
  -- The two pieces, read in the end chart of `q`.
  have hφ := (contDiff_positiveEndChart q 1).differentiable one_ne_zero
  have hud : DifferentiableAt ℝ u (positiveEndChart q ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hu (by linarith)).differentiableAt one_ne_zero
  have hζ' : ζ - (2 * R, 0) = (ζ.1 - 2 * R, ζ.2) := by ext <;> simp
  have hS : endChart inf (ζ - (2 * R, 0)) ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by rw [endSign_inf, hζ']; dsimp only; linarith)
  have hu'd : DifferentiableAt ℝ u' (endChart inf (ζ - (2 * R, 0))) :=
    (hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).differentiableAt one_ne_zero
  have hvd : DifferentiableAt ℝ (u' ∘ endChart inf) (ζ - (2 * R, 0)) :=
    hu'd.comp _ ((contDiff_endChart inf 1).differentiable one_ne_zero _)
  obtain ⟨hue, hdue⟩ := (hs₁ ζ.1 h₂).imp (· ζ.2 hζ) (· ζ.2 hζ)
  obtain ⟨hve, hdve⟩ := (hs₂ _ h₄).imp (· ζ.2 hζ) (· ζ.2 hζ)
  rw [← hζ'] at hve hdve
  rintro f (rfl | rfl | rfl)
  · have hw := norm_preglueComposition_comp_positiveEndChart_sub_le hx hxp hR hB₀
      (hud.comp _ (hφ _)) hvd hue.le hdue.le hve.le hdve.le
    exact ⟨differentiableAt_preglueComposition_positiveEndChart hq hxc hxp hu hu' hR (by linarith)
      (by linarith), hw.1.trans_lt (by linarith), hw.2.trans_lt (by linarith)⟩
  · exact ⟨hud, hue.trans_le (by linarith), hdue.trans_le (by linarith)⟩
  · have hg (y : ℝ × ℝ) := inv_re_plumbingFactor_smul_positiveEndChart_add hq (2 * R) y
    refine ⟨?_, ?_, ?_⟩
    · refine DifferentiableAt.comp (g := u') _ ?_ (by fun_prop)
      rw [hg]
      exact hu'd
    · dsimp only
      rw [hg]
      exact hve.trans_le (by linarith)
    · have : (fun z ↦ u' ((q.plumbingFactor (2 * R)).re⁻¹ • z + -((q.plumbingFactor (2 * R)).re⁻¹ •
          Complex.equivRealProdCLM q.endCenter))) ∘ positiveEndChart q =
            fun y ↦ (u' ∘ endChart inf) (y - (2 * R, 0)) := funext fun y ↦ by
        simp only [comp_apply, hg]
      rw [this, fderiv_comp_sub]
      exact hdve.trans_le (by linarith)

/-- **The profiles of the two cutoffs.** For `σ ≥ 0` and `δ > 0`, and for every large `R`, there are
`C²` functions `χ₁` and `χ₂` with values in `[-1, 1]` and slopes at most `D`, where `D σ ≤ min 1 δ`,
such that `χ₁` steps from `1` to `0` between the heights `3R/4` and `3R/2`, and `χ₂` from `0` to `1`
between `3R/8` and `3R/4`. -/
private theorem eventually_exists_profiles {σ δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∃ (χ₁ χ₂ : ℝ → ℝ) (D : ℝ), D * σ ≤ 1 ∧ D * σ ≤ δ ∧
      (∀ χ ∈ ({χ₁, χ₂} : Set (ℝ → ℝ)),
        ContDiff ℝ 2 χ ∧ (∀ s, |χ s| ≤ 1) ∧ ∀ s, |deriv χ s| ≤ D) ∧
      (∀ s < 3 * R / 4, χ₁ s = 1) ∧ (∀ s > 3 * R / 2, χ₁ s = 0) ∧
      (∀ s < 3 * R / 8, χ₂ s = 0) ∧ ∀ s ≥ 3 * R / 4, χ₂ s = 1 := by
  obtain ⟨K, hK⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (8 / 3 * K * σ),
    eventually_ge_atTop (8 / 3 * K * σ / δ)] with R hR hR₁ hRδ
  have hD : 2 / (3 * R / 4) * K * σ = 8 / 3 * K * σ / R := by field_simp; ring
  refine ⟨fun s ↦ 1 - slowCutoff (3 * R / 2) s, slowCutoff (3 * R / 4), 2 / (3 * R / 4) * K,
    ?_, ?_, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ slowCutoff_eq_zero (by positivity)
      (by linarith), fun s hs ↦ slowCutoff_eq_one (by positivity) hs⟩
  · rw [hD, div_le_one hR]
    exact hR₁
  · rw [hD, div_le_iff₀ hR, ← div_le_iff₀' hδ]
    exact hRδ
  · rintro χ (rfl | rfl)
    · refine ⟨contDiff_const.sub (contDiff_slowCutoff _), fun s ↦ ?_, fun s ↦ ?_⟩
      · simpa only [slowCutoff_apply] using abs_one_sub_neckCutoff_le_one _ _
      · simp only [deriv_const_sub, abs_neg]
        refine (abs_deriv_slowCutoff_le (by positivity) hK s).trans ?_
        gcongr ?_ * K
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · exact ⟨contDiff_slowCutoff _, abs_slowCutoff_le_one _,
        abs_deriv_slowCutoff_le (by positivity) hK⟩
  · simp only [slowCutoff_eq_zero (by positivity : 0 < 3 * R / 2) (by linarith : s ≤ 3 * R / 2 / 2),
      sub_zero]
  · simp only [slowCutoff_eq_one (by positivity : 0 ≤ 3 * R / 2) hs.le, sub_self]

/-- **The cutoffs of the linear gluing.** For `δ > 0` and every large `R`, there are cutoffs `β₁`
and `β₂` on the plumbed sphere of neck length `2R`, with `β₁` supported at the heights at most
`3R/2` of the end `q` and equal to `1` below `3R/4`, and `β₂` supported at the heights at least
`3R/8` and equal to `1` from `3R/4` on, such that the identity cut off by `β₁` and the inverse
plumbing map cut off by `β₂` are cut-off homotheties onto the pair of pants, with constants `1` and
`3`. Their derivatives are at most `δ` in the metric of the plumbed sphere and live at the heights
between `3R/8` and `3R/2`. -/
private theorem eventually_exists_cutoffs (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ R in atTop, ∃ β₁ β₂ : ℝ × ℝ → ℝ,
      IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        thricePuncturedSphereReal cylindricalWeight 1 0 β₁ 1 3 ∧
      IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        thricePuncturedSphereReal cylindricalWeight (q.plumbingFactor (2 * R)).re⁻¹
        (-((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter)) β₂ 1 3 ∧
      ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
        ((q.endCoord (Complex.equivRealProdCLM.symm z)).re < 3 * R / 4 → β₁ z = 1) ∧
        (3 * R / 4 ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re → β₂ z = 1) ∧
        (z ∈ tsupport β₁ → (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 3 * R / 2) ∧
        (z ∈ tsupport β₂ → 3 * R / 8 ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re) ∧
        ∀ β ∈ ({β₁, β₂} : Set (ℝ × ℝ → ℝ)),
          ‖fderiv ℝ β z‖ ≤ δ * √(movingEndsWeight
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z) ∧
          (fderiv ℝ β z ≠ 0 → 3 * R / 8 ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re ∧
            (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 3 * R / 2) := by
  filter_upwards [eventually_exists_profiles
    (σ := ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖) hδ, eventually_gt_atTop 0] with
    R ⟨χ₁, χ₂, D, hD₁, hDδ, hχ, h₁₁, h₁₀, h₂₀, h₂₁⟩ hR
  obtain ⟨hχ₁, ha₁, hd₁⟩ := hχ χ₁ (by simp)
  obtain ⟨hχ₂, ha₂, hd₂⟩ := hχ χ₂ (by simp)
  refine ⟨endHeightCutoff q χ₁ 0, endHeightCutoff q χ₂ 1,
    isCutHomothety_endHeightCutoff_zero hq hrq hr (by linarith) hχ₁ ha₁ h₁₀ hd₁ hD₁,
    isCutHomothety_endHeightCutoff_one hq hrq hr (by positivity) hχ₂ ha₂ h₂₀
      ((eventually_ge_atTop _).mono h₂₁) hd₂ hD₁,
    fun z hz ↦ ⟨fun h ↦ (endHeightCutoff_of_ne hz).trans (h₁₁ _ h),
      fun h ↦ (endHeightCutoff_of_ne hz).trans (h₂₁ _ h),
      fun h ↦ (ne_and_le_of_mem_tsupport_endHeightCutoff_zero h₁₀ h).2,
      fun h ↦ (eq_or_le_of_mem_tsupport_endHeightCutoff h₂₀ h).resolve_left hz, ?_⟩⟩
  have hle {χ : ℝ → ℝ} {c : ℝ} (hχ : ContDiff ℝ 2 χ) (hd : ∀ s, |deriv χ s| ≤ D) :=
    (norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight (c := c)
      (hχ.differentiable two_ne_zero) hd
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] 0 rfl hz).trans
        (mul_le_mul_of_nonneg_right hDδ (Real.sqrt_nonneg _))
  rintro β (rfl | rfl)
  · exact ⟨hle hχ₁ hd₁, fun h ↦ ⟨not_lt.1 fun h' ↦ h (fderiv_endHeightCutoff_eq_zero hz
      ((eventually_lt_nhds (h'.trans (by linarith))).mono h₁₁)), not_lt.1 fun h' ↦ h
        (fderiv_endHeightCutoff_eq_zero hz ((eventually_gt_nhds h').mono h₁₀))⟩⟩
  · exact ⟨hle hχ₂ hd₂, fun h ↦ ⟨not_lt.1 fun h' ↦ h (fderiv_endHeightCutoff_eq_zero hz
      ((eventually_lt_nhds h').mono h₂₀)), not_lt.1 fun h' ↦ h (fderiv_endHeightCutoff_eq_zero hz
        ((eventually_gt_nhds (lt_trans (by linarith) h')).mono fun s hs ↦ h₂₁ s hs.le))⟩⟩

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V] {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/-- The coefficient field on conformal jets of the linearized operator of the plumbed data along a
map of the plumbed sphere of neck length `L`. -/
private noncomputable def plumbedJetCoeff (ω : SymplecticForm V) (Ha Hb : Puncture → ℝ → V → ℝ)
    (q r : Puncture) (L : ℝ) (J : ℝ × ℝ → V → AlmostComplexStructure V) (f : ℝ × ℝ → V) :
    ℝ × ℝ → V × V × V →L[ℝ] V :=
  ω.floerConformalJetCoeff (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter])
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I) f

/-- The coefficient field on conformal jets of the linearized operator of the pair-of-pants data
along a map of the pair of pants. -/
private noncomputable def pantsJetCoeff (ω : SymplecticForm V) (H : Puncture → ℝ → V → ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (f : ℝ × ℝ → V) : ℝ × ℝ → V × V × V →L[ℝ] V :=
  ω.floerConformalJetCoeff cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) f

/-- **The plumbed coefficient field on the receiving piece.** At a point of the pair of pants at
height at most `L - 2` on the end `q`, the plumbed data are those of the receiving pair of pants, so
the coefficient field for the plumbed data along `u` is that of the receiving data, up to the
rescaling from the weight of the pair of pants to that of the plumbed sphere. -/
private theorem plumbedJetCoeff_eq_comp_receiving (ω : SymplecticForm V) (hq : q ≠ inf)
    (hab : Hb q = Ha inf) (r : Puncture) {L : ℝ} {J Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {z : ℝ × ℝ} (hJ : J z = Jb z) (hz : z ∈ thricePuncturedSphereReal)
    (h : (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L - 2) (u : ℝ × ℝ → V) :
    ω.plumbedJetCoeff Ha Hb q r L J u z =
      (ω.pantsJetCoeff Hb Jb u ((1 : ℝ) • z + 0)).comp
        ((homothetyScale (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter])
          cylindricalWeight 1 0 z • fst ℝ V (V × V)).prod (snd ℝ V (V × V))) := by
  have h1 (w : ℝ × ℝ) : (1 : ℝ) • w + 0 = w := by rw [one_smul, add_zero]
  rw [plumbedJetCoeff, pantsJetCoeff]
  refine ω.floerConformalJetCoeff_eq_comp_of_homothety ?_ ?_ ?_ ?_ ?_
  · rw [h1]
    exact isWeight_cylindricalWeight.pos z hz
  · simp only [h1, hJ]
  · simp only [one_smul, add_zero, plumbedPerturbation_of_re_endCoord_le hq hab h]
  · simp only [one_smul, add_zero, plumbedPerturbation_of_re_endCoord_le hq hab h]
  · simp only [h1]
    exact .rfl

/-- **The plumbed coefficient field on the inserted piece.** At a height above `2` on the end `q`,
the plumbed data are the pull-back of the inserted data along the inverse plumbing map
`z ↦ b z + d`, so the coefficient field for the plumbed data along a map which is `u' (b z + d)`
near the point is that of the inserted data along `u'`, up to the rescaling by the homothety. -/
private theorem plumbedJetCoeff_eq_comp_inserted (ω : SymplecticForm V) (hq : q ≠ inf)
    (hab : Hb q = Ha inf) (r : Puncture) {L : ℝ} {J Ja : ℝ × ℝ → V → AlmostComplexStructure V}
    {b : ℝ} {d : ℝ × ℝ} (hb : b = (q.plumbingFactor L).re⁻¹)
    (hd : d = -((q.plumbingFactor L).re⁻¹ • Complex.equivRealProdCLM q.endCenter))
    (hJ : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - L ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap L) w) = Ja w)
    {z : ℝ × ℝ} (hz : b • z + d ∈ thricePuncturedSphereReal)
    (h : 2 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re) {f : ℝ × ℝ → V}
    (hf : f =ᶠ[𝓝 z] fun w ↦ u' (b • w + d)) :
    ω.plumbedJetCoeff Ha Hb q r L J f z =
      (ω.pantsJetCoeff Ha Ja u' (b • z + d)).comp
        ((homothetyScale (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter])
          cylindricalWeight b d z • fst ℝ V (V × V)).prod (snd ℝ V (V × V))) := by
  have hc := q.ne_endCenter_of_re_endCoord_ne_zero (by linarith :
    0 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re).ne'
  have hg : b • z + d = realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z := by
    rw [hb, hd, inv_re_plumbingFactor_smul_add]
  have hgc : Complex.equivRealProdCLM.symm (b • z + d) =
      (Complex.equivRealProdCLM.symm z - q.endCenter) / q.plumbingFactor L := by
    rw [hg, equivRealProdCLM_symm_realChart]
  have hbf : (q.plumbingFactor L)⁻¹ = b := by
    rw [hb, Complex.ofReal_inv, ofReal_re_plumbingFactor]
  have hK (v : ℂ) : (fun x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v) =
      b • fun x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm (b • z + d)) x v := by
    funext x
    rw [plumbedPerturbation_eq_comp hq hab h, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', hbf, ← Complex.real_smul, map_smul, ← hgc, Pi.smul_apply]
  rw [plumbedJetCoeff, pantsJetCoeff]
  refine ω.floerConformalJetCoeff_eq_comp_of_homothety (isWeight_cylindricalWeight.pos _ hz) ?_
    (hK 1) (hK Complex.I) hf
  have hJz := hJ (b • z + d) (by
    rw [hgc]; exact q.sub_endCenter_div_plumbingFactor_ne_zero L hc) (by
    rw [hgc, re_endCoord_inf_sub_endCenter_div q L hc]; linarith)
  rw [hg, rightInverse_realChart_plumbingMap q L z, ← hg] at hJz
  simp only [hJz]

/-- **The three coefficient fields agree on the neck up to `ε`.** For every large `R`, at the
heights between `3R/8` and `3R/2` of the end `q`, the coefficient field for the plumbed data along
the pre-glued composition is bounded by a constant `B` which does not depend on `R` or `ε`, and it
is within `ε` of those along `u` and along `u'` composed with the inverse plumbing map. -/
private theorem exists_forall_pos_eventually_plumbedJetCoeff_neck (ω : SymplecticForm V)
    (hq : q ≠ inf) (r : Puncture) (hab : Hb q = Ha inf) (hHb : Periodic (Hb q) 1)
    (hHbs : ContDiff ℝ 2 (uncurry (Hb q))) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atTop (Icc 0 1))
    (hu'x : TendstoUniformlyOn (fun s t ↦ u' (endChart inf (s, t))) x atBot (Icc 0 1))
    (hdu'x : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot
        (Icc 0 1)) :
    ∃ B, 0 ≤ B ∧ ∀ ε > 0, ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      3 * R / 8 ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re →
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 3 * R / 2 →
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R) z‖ ≤ B ∧
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R) z -
        ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) u z‖ ≤ ε ∧
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R) z -
        ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (fun z ↦
          u' ((q.plumbingFactor (2 * R)).re⁻¹ • z +
            -((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter))) z‖ ≤ ε := by
  have hxc : ContDiff ℝ 1 x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHbs hx).of_le one_le_two
  obtain ⟨B, hB, hδ⟩ := ω.exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le hHb hHbs hJe
    hxc.continuous
  refine ⟨B, hB, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ₀, h⟩ := hδ ε hε
  obtain ⟨N, hN⟩ := exists_forall_neck_close hq hx hxc hxp hu hu' hux hdux hu'x hdu'x hδ₀
  filter_upwards [eventually_ge_atTop 6, eventually_ge_atTop (3 * N), eventually_ge_atTop (3 * T)]
    with R hR hRN hRT z hz h₁ h₂
  -- Read the point in the end chart of `q`.
  obtain ⟨ζ, hζ, hζz, hζ₁⟩ : ∃ ζ : ℝ × ℝ, ζ.2 ∈ Icc (0 : ℝ) 1 ∧ positiveEndChart q ζ = z ∧
      ζ.1 = (q.endCoord (Complex.equivRealProdCLM.symm z)).re :=
    ⟨endBandCoord q z, Ico_subset_Icc_self (endBandCoord_mem q z).2,
      positiveEndChart_endBandCoord q hz, by
        rw [endBandCoord_apply, fst_positiveEndCoord, endSign_eq_one hq, one_mul]⟩
  have hclose := hN R (by linarith) ζ hζ (by linarith) (by linarith)
  have hle : (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 := by linarith
  have hK (v : ℂ) : (fun x ↦ plumbedPerturbation Ha Hb q (2 * R)
      (Complex.equivRealProdCLM.symm z) x v) = fun y ↦
        pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) y v :=
    funext fun y ↦ by rw [plumbedPerturbation_of_re_endCoord_le hq hab hle]
  have hρ : 1 ≤ positiveEndChartScale q ζ * √(movingEndsWeight
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] (positiveEndChart q ζ)) :=
    le_trans (by linarith [Real.pi_gt_three])
      (two_mul_pi_le_positiveEndChartScale_mul_sqrt_movingEndsWeight q (2 * R) r ζ)
  have key (w' : ℝ × ℝ → V) (hw' : w' ∈ ({u, fun z ↦ u' ((q.plumbingFactor (2 * R)).re⁻¹ • z +
      -((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter))} :
        Set (ℝ × ℝ → V))) := h _ (J R)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) (preglueComposition q x u u' R) w' ζ (by linarith) hζ hρ
      (by rw [hζz, hJb R z hle, ← hζz]; exact hJbe ζ (by linarith))
      (by simp only [hζz, hK]) (by simp only [hζz, hK]) (fun f hf ↦ by
        rw [positiveEndHamiltonian_of_endSign_eq_one _ (endSign_eq_one hq)]
        exact hclose f (by
          rcases hf with rfl | rfl
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ hw'))
  rw [hζz] at key
  simp only [plumbedJetCoeff]
  exact ⟨(key u (by simp)).1, (key u (by simp)).2, (key _ (by simp)).2⟩

/-- **The coefficient field is close to those of the two pieces on the supports of the cutoffs.** If
the three coefficient fields for the plumbed data are within `ε` on the neck, then the one along the
pre-glued composition is within `ε` of the rescaled field of `u` at the heights at most `3R/2`, and
within `ε` of the rescaled field of `u'` at the heights at least `3R/8`: off the neck the pre-glued
composition is the respective piece. -/
private theorem plumbedJetCoeff_sub_pieces_le (ω : SymplecticForm V)
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    {J Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {R : ℝ} (hR : 8 ≤ R)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w) {ε b : ℝ} {d : ℝ × ℝ} (hε : 0 ≤ ε)
    (hb : b = (q.plumbingFactor (2 * R)).re⁻¹)
    (hd : d = -((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter))
    (hneck : ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      3 * R / 8 ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re →
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 3 * R / 2 →
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) J (preglueComposition q x u u' R) z -
        ω.plumbedJetCoeff Ha Hb q r (2 * R) J u z‖ ≤ ε ∧
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) J (preglueComposition q x u u' R) z -
        ω.plumbedJetCoeff Ha Hb q r (2 * R) J (fun z ↦ u' (b • z + d)) z‖ ≤ ε)
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i) :
    ((q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 3 * R / 2 →
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) J (preglueComposition q x u u' R) z -
        (ω.pantsJetCoeff Hb Jb u ((1 : ℝ) • z + 0)).comp ((homothetyScale
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            cylindricalWeight 1 0 z • fst ℝ V (V × V)).prod (snd ℝ V (V × V)))‖ ≤ ε) ∧
    (3 * R / 8 ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re →
      b • z + d ∈ thricePuncturedSphereReal →
      ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) J (preglueComposition q x u u' R) z -
        (ω.pantsJetCoeff Ha Ja u' (b • z + d)).comp ((homothetyScale
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            cylindricalWeight b d z • fst ℝ V (V × V)).prod (snd ℝ V (V × V)))‖ ≤ ε) := by
  have hzq : Complex.equivRealProdCLM.symm z ≠ q.endCenter := by simpa using hz 0
  refine ⟨fun h ↦ ?_, fun h hgz ↦ ?_⟩
  · rw [← ω.plumbedJetCoeff_eq_comp_receiving hq hab r (hJb z (by linarith))
      ((forall_ne_endCenter_plumbingMap_endCenter_iff hq hrq hr).1 hz).1
      (by linarith) u]
    rcases lt_or_ge (q.endCoord (Complex.equivRealProdCLM.symm z)).re (3 * R / 8) with h' | h'
    · have heq := ω.floerConformalJetCoeff_congr_of_eventuallyEq
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I) (preglueComposition_eventuallyEq_of_lt (x := x) (u := u) (u' := u') (R := R)
            hzq (by rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]; linarith))
      rw [plumbedJetCoeff, plumbedJetCoeff, heq, sub_self, norm_zero]
      exact hε
    · exact (hneck z hzq h' h).1
  · rcases le_or_gt (q.endCoord (Complex.equivRealProdCLM.symm z)).re (3 * R / 2) with h' | h'
    · rw [← ω.plumbedJetCoeff_eq_comp_inserted hq hab r hb hd hJa hgz (by linarith) .rfl]
      exact (hneck z hzq h h').2
    · have hg (w : ℝ × ℝ) : b • w + d =
          realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) w := by
        rw [hb, hd, inv_re_plumbingFactor_smul_add]
      have heq : preglueComposition q x u u' R =ᶠ[𝓝 z] fun w ↦ u' (b • w + d) := by
        have := preglueComposition_eventuallyEq_comp_realChart (x := x) (u := u) (u' := u') hq
          (by linarith : 0 ≤ R) (w := b • z + d) (by
            rw [hg, equivRealProdCLM_symm_realChart]
            exact q.sub_endCenter_div_plumbingFactor_ne_zero _ hzq) (by
            rw [hg, equivRealProdCLM_symm_realChart, re_endCoord_inf_sub_endCenter_div q _ hzq]
            linarith)
        rw [hg, rightInverse_realChart_plumbingMap q (2 * R) z] at this
        simpa only [hg, Function.comp_def] using this
      rw [ω.plumbedJetCoeff_eq_comp_inserted hq hab r hb hd hJa hgz (by linarith) heq, sub_self,
        norm_zero]
      exact hε

/-- A tolerance `ε`, for the coefficient fields and for the slopes of the cutoffs, which makes an
error depending continuously on it, and vanishing with it, at most `1 / 2`. -/
private theorem exists_pos_error_le_half {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 = 0) :
    ∃ ε > 0, f ε ≤ 1 / 2 := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < 1 / 2 :=
    hf.continuousAt.eventually_lt continuousAt_const (by rw [h₀]; norm_num)
  obtain ⟨ε, hε, hε₀⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε₀, hε.le⟩

/-- The coefficient field of the linearized operator of the plumbed data along a `C¹` map is
continuous on the plumbed sphere of neck length `L > 4`, hence measurable. -/
private theorem aestronglyMeasurable_plumbedJetCoeff (ω : SymplecticForm V) (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1)
    (hHb : ∀ p, Periodic (Hb p) 1) (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p)))
    (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p))) {L : ℝ} (hL : 4 < L)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap L 1, r.endCenter] i},
      ContDiffAt ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (z, w z))
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] i}) :
    AEStronglyMeasurable (ω.plumbedJetCoeff Ha Hb q r L J w) (areaMeasure {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ ![q.endCenter, q.plumbingMap L 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter])) := by
  have hU := isWeight_movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter]
  have hK (v : ℂ) := contDiffOn_uncurry_plumbedPerturbation_movingEndsDomain (n := 2) hq hrq hr hHa
    hHb hHas hHbs hab hL v
  have hn {z : ℝ × ℝ} (hz) (y : V) := prod_mem_nhds (hU.isOpen.mem_nhds (x := z) hz)
    (univ_mem (f := 𝓝 y))
  rw [plumbedJetCoeff]
  exact ((ω.continuousOn_floerConformalJetCoeff hU hJ
    (fun z hz ↦ (hK 1).contDiffAt (hn hz _)) (fun z hz ↦ (hK Complex.I).contDiffAt (hn hz _))
      hw).aestronglyMeasurable hU.isOpen.measurableSet).mono_ac areaMeasure_absolutelyContinuous

/-- **The comparison of the linearized operator with those of the two pieces.** There is a constant
`B` such that for all tolerances `ε` and `δ`, and every large `R`, the two charts of the plumbed
sphere are cut-off homotheties with constants `1` and `3`, for cutoffs one of which is `1` at each
point, such that the coefficient field along the pre-glued composition is within `ε` of the
pull-backs of those of the two pieces on the supports of the cutoffs, the slopes of the cutoffs are
at most `δ`, and the coefficient field is at most `B` where they do not vanish. These are the
hypotheses of the linear gluing theorems along two cut-off homotheties. -/
private theorem exists_forall_eventually_exists_isCutHomothety_plumbedJetCoeff
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ : ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ContDiffAt ℝ 1 (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (z, preglueComposition q x u u' R z))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atTop (Icc 0 1))
    (hu'x : TendstoUniformlyOn (fun s t ↦ u' (endChart inf (s, t))) x atBot (Icc 0 1))
    (hdu'x : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot (Icc 0 1)) :
    ∃ B, 0 ≤ B ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ R in atTop, ∃ β₁ β₂ : ℝ × ℝ → ℝ,
      IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        thricePuncturedSphereReal cylindricalWeight 1 0 β₁ 1 3 ∧
      IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        thricePuncturedSphereReal cylindricalWeight (q.plumbingFactor (2 * R)).re⁻¹
        (-((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter)) β₂ 1 3 ∧
      AEStronglyMeasurable
        (ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R))
        (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) ∧
      ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        (z ∈ {z | (positiveEndCoord q z).1 < 3 * R / 4} → β₁ z = 1) ∧
        (z ∈ {z | (positiveEndCoord q z).1 < 3 * R / 4}ᶜ → β₂ z = 1) ∧
        (z ∈ tsupport β₁ →
          ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R) z -
            (ω.pantsJetCoeff Hb Jb u ((1 : ℝ) • z + 0)).comp ((homothetyScale
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                cylindricalWeight 1 0 z • fst ℝ V (V × V)).prod (snd ℝ V (V × V)))‖ ≤ ε) ∧
        (z ∈ tsupport β₂ →
          ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R) z -
            (ω.pantsJetCoeff Ha Ja u' ((q.plumbingFactor (2 * R)).re⁻¹ • z +
              (-((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter)))).comp
              ((homothetyScale
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                cylindricalWeight (q.plumbingFactor (2 * R)).re⁻¹
                (-((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter))
                z • fst ℝ V (V × V)).prod (snd ℝ V (V × V)))‖ ≤ ε) ∧
        ∀ β ∈ ({β₁, β₂} : Set (ℝ × ℝ → ℝ)),
          ‖fderiv ℝ β z‖ ≤ δ * √(movingEndsWeight
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z) ∧
          (fderiv ℝ β z ≠ 0 →
            ‖ω.plumbedJetCoeff Ha Hb q r (2 * R) (J R) (preglueComposition q x u u' R) z‖ ≤ B) := by
  obtain ⟨B, hB, hneck⟩ := ω.exists_forall_pos_eventually_plumbedJetCoeff_neck hq r hab (hHb q)
    (hHbs q) hJe hJb hJbe hx hxp hu hu' hux hdux hu'x hdu'x
  have hxc : ContDiff ℝ 1 x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHbs q) hx).of_le one_le_two
  refine ⟨B, hB, fun ε hε δ hδ ↦ ?_⟩
  filter_upwards [hneck ε hε, eventually_exists_cutoffs hq hrq hr hδ, eventually_ge_atTop 8, hJ,
    eventually_contDiffOn_preglueComposition hq hrq hr hxc hxp hu hu'] with
    R hneckR ⟨β₁, β₂, h₁, h₂, hβ⟩ hR hJR hwR
  refine ⟨β₁, β₂, h₁, h₂, ω.aestronglyMeasurable_plumbedJetCoeff hq hrq hr hab hHa hHb hHas hHbs
    (by linarith) hJR hwR, fun z hz ↦ ?_⟩
  have hzq : Complex.equivRealProdCLM.symm z ≠ q.endCenter := by simpa using hz 0
  have hfst : (positiveEndCoord q z).1 = (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
    rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
  have hpieces := ω.plumbedJetCoeff_sub_pieces_le hq hrq hr hab hR (hJb R) (hJa R) hε.le rfl rfl
    (fun z hz h h' ↦ (hneckR z hz h h').2) hz
  obtain ⟨h₁₁, h₂₁, hs₁, hs₂, hd⟩ := hβ z hzq
  exact ⟨fun h ↦ h₁₁ (hfst.symm.trans_lt h), fun h ↦ h₂₁ ((not_lt.1 h).trans_eq hfst),
    fun h ↦ hpieces.1 (hs₁ h), fun h ↦ hpieces.2 (hs₂ h) ((h₂.mem_iff z h).2 hz),
    fun β hβ ↦ (hd β hβ).imp_right fun h h₀ ↦ (hneckR z hzq (h h₀).1 (h h₀).2).1⟩

/-- **Uniformly bounded right inverses along the pre-glued compositions.** Let `q` and `r` be the
two inputs of a pair of pants, and let `u` and `u'` be `C¹` maps on `S = ℂ ∖ {0, 1}` such that
`u ∘ φ'_q` converges to an orbit `x` of `H_b(q) = H_a(∞)` in `C¹` as `s → ∞`, and `u' ∘ φ_∞` as
`s → -∞`, uniformly for `t ∈ [0, 1]`. Let all Hamiltonians `H_a(p)` and `H_b(p)` be of period one
and class `C²`. Let `J_R` be structures on the plumbed sphere of neck length `2R` which are `J_b` on
the receiving part and pull back to `J_a` on the inserted part, of class `C¹` along the pre-glued
composition `w_R = preglueComposition q x u u' R`, with `J_b` equal to structures `J_e(t)`, of class
`C¹` in `(t, y)`, far out on the end `q`.

Suppose that the linearized operators `D_u` and `D_{u'} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the data
`(H_b, J_b)` and `(H_a, J_a)` have right inverses. Then there is a constant `C₁` such that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ_R ds dt)` of `J_R` and the plumbed
perturbation `K_R` along `w_R`, on the plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` with its cylindrical
weight `ρ_R`, has a right inverse of norm at most `C₁`.

The maps `u` and `u'` need not solve the Floer equation, and no rate of convergence is assumed. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ : ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ContDiffAt ℝ 1 (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (z, preglueComposition q x u u' R z))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atTop (Icc 0 1))
    (hu'x : TendstoUniformlyOn (fun s t ↦ u' (endChart inf (s, t))) x atBot (Icc 0 1))
    (hdu'x : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Qu Qu' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      u').comp Qu' = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
          (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨B, hB, h⟩ := ω.exists_forall_eventually_exists_isCutHomothety_plumbedJetCoeff hq hrq
    hr hab hHa hHb hHas hHbs hJe hJ hJb hJa hJbe hx hxp hu hu' hux hdux hu'x hdu'x
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_error_le_half
    (f := fun ε ↦ (1 * 3 * ε + B * ε) * 3 ^ 5 * (‖Qu‖ + ‖Qu'‖)) (by fun_prop) (by simp)
  refine ⟨6 * 1 * 3 ^ 6 * (‖Qu‖ + ‖Qu'‖), ?_⟩
  -- The operators with right inverses have essentially bounded coefficients.
  have hMu := ω.memLp_floerConformalJetCoeff_of_floerConformalW1pOperator_comp_eq_id hQu
  have hMu' := ω.memLp_floerConformalJetCoeff_of_floerConformalW1pOperator_comp_eq_id hQu'
  filter_upwards [h ε hε ε hε] with R ⟨β₁, β₂, h₁, h₂, hmeas, hβ⟩
  -- Read the operators and the comparisons of the coefficient fields in terms of the raw fields.
  rw [floerConformalW1pOperator_def] at hQu hQu' ⊢
  simp only [plumbedJetCoeff, pantsJetCoeff] at hβ hmeas
  exact exists_rightInverse_of_isCutHomothety h₁ h₂ zero_le_one hε.le hε.le hB
    (measurableSet_lt (measurable_positiveEndCoord q).fst measurable_const)
    (fun z hz ↦ (hβ z hz.1).1 hz.2) (fun z hz ↦ (hβ z hz.1).2.1 hz.2) hmeas hMu hMu'
    (fun z hz ↦ (hβ z hz.1).2.2.1 hz.2) (fun z hz ↦ (hβ z hz.1).2.2.2.1 hz.2)
    (fun z hz ↦ ((hβ z hz).2.2.2.2 β₁ (by simp)).1) (fun z hz ↦ ((hβ z hz).2.2.2.2 β₂ (by simp)).1)
    (fun z hz ↦ ((hβ z hz).2.2.2.2 β₁ (by simp)).2) (fun z hz ↦ ((hβ z hz).2.2.2.2 β₂ (by simp)).2)
    hQu hQu' hsmall

/-- **A uniform lower bound along the pre-glued compositions.** In the situation of
`TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`, suppose that
the linearized operators `D_u` and `D_{u'} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` have essentially bounded
coefficients and are bounded below, `‖y‖ ≤ N ‖D_u y‖` and `‖y‖ ≤ N' ‖D_{u'} y‖`. Then there is a
constant `C₁` such that `‖ξ‖ ≤ C₁ ‖D_{w_R} ξ‖` for every large `R` and every `ξ`: the linearized
operators along the pre-glued compositions are injective, with a bound uniform in the neck length.
-/
theorem exists_eventually_forall_norm_le_mul_norm_floerConformalW1pOperator_preglueComposition
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ : ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ContDiffAt ℝ 1 (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (z, preglueComposition q x u u' R z))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atTop (Icc 0 1))
    (hu'x : TendstoUniformlyOn (fun s t ↦ u' (endChart inf (s, t))) x atBot (Icc 0 1))
    (hdu'x : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (u' ∘ endChart inf) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))) atBot (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {N N' : ℝ}
    (hMu : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      ∞ (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hMu' : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) u')
      ∞ (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hDu : ∀ y, ‖y‖ ≤ N * ‖ω.floerConformalW1pOperator thricePuncturedSphereReal
      cylindricalWeight p
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u y‖)
    (hDu' : ∀ y, ‖y‖ ≤ N' * ‖ω.floerConformalW1pOperator thricePuncturedSphereReal
      cylindricalWeight p
      (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      u' y‖) :
    ∃ C₁, ∀ᶠ R in atTop, ∀ ξ, ‖ξ‖ ≤ C₁ *
      ‖ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
          (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R) ξ‖ := by
  obtain ⟨B, hB, h⟩ := ω.exists_forall_eventually_exists_isCutHomothety_plumbedJetCoeff hq hrq
    hr hab hHa hHb hHas hHbs hJe hJ hJb hJa hJbe hx hxp hu hu' hux hdux hu'x hdu'x
  -- The lower bounds hold with nonnegative constants.
  replace hDu := fun y ↦ (hDu y).trans
    (mul_le_mul_of_nonneg_right (le_max_left N 0) (norm_nonneg _))
  replace hDu' := fun y ↦ (hDu' y).trans
    (mul_le_mul_of_nonneg_right (le_max_left N' 0) (norm_nonneg _))
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_error_le_half
    (f := fun ε ↦ 3 ^ 3 * (1 + 1 * 3) * (max N 0 + max N' 0) *
      (1 * 3 ^ 5 * ε + 3 ^ 4 * (B + ε) * ε)) (by fun_prop) (by simp)
  refine ⟨2 * 1 * 3 ^ 6 * (1 + 1 * 3) * (max N 0 + max N' 0), ?_⟩
  filter_upwards [h ε hε ε hε] with R ⟨β₁, β₂, h₁, h₂, hmeas, hβ⟩ ξ
  rw [floerConformalW1pOperator_def] at hDu hDu' ⊢
  simp only [plumbedJetCoeff, pantsJetCoeff] at hβ hmeas
  exact norm_le_mul_norm_jetOperator_of_isCutHomothety h₁ h₂ zero_le_one hε.le hε.le hB
    (measurableSet_lt (measurable_positiveEndCoord q).fst measurable_const)
    (fun z hz ↦ (hβ z hz.1).1 hz.2) (fun z hz ↦ (hβ z hz.1).2.1 hz.2) hmeas hMu hMu'
    (fun z hz ↦ (hβ z hz.1).2.2.1 hz.2) (fun z hz ↦ (hβ z hz.1).2.2.2.1 hz.2)
    (fun z hz ↦ ((hβ z hz).2.2.2.2 β₁ (by simp)).1) (fun z hz ↦ ((hβ z hz).2.2.2.2 β₂ (by simp)).1)
    (fun z hz ↦ ((hβ z hz).2.2.2.2 β₁ (by simp)).2) (fun z hz ↦ ((hβ z hz).2.2.2.2 β₂ (by simp)).2)
    (le_max_right _ _) (le_max_right _ _) hDu hDu' hsmall ξ

/-- Uniform convergence of a family of maps to a normed space, from a bound tending to zero. -/
private theorem tendstoUniformlyOn_of_norm_sub_le {ι α E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {s : Set α} {g : ι → ℝ} {F : ι → α → E} {f : α → E} (hg : Tendsto g l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ a ∈ s, ‖F i a - f a‖ ≤ g i) : TendstoUniformlyOn F f l s :=
  tendstoUniformlyOn_of_dist_le hg (by simpa only [dist_eq_norm] using h)

/-- **Gluing two regular Floer pairs of pants broken at an orbit.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueComposition`, suppose
instead of uniformly bounded right inverses along the pre-glued compositions that `u` and `u'` are
regular: the linearized operators `D_u, D_{u'} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical
metric have right inverses. Then for every large `R` there is a map `w`, of class `C^ℓ` on the
plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, which solves the Floer equation of `J_R`
and the plumbed perturbation `K_R` at every point of it and lies within `C' e^{-κ R}` of the
pre-glued composition `w_R = preglueComposition q x u u' R` at every point of the plane. No
regularity is assumed of the end structures `J_e(t)`: they are those of `J_R` on the neck, hence of
class `C^ℓ`. The right inverses along `w_R` are those of `TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueComposition_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Ha p)))
    (hHbs : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ ℓ u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ∀ᶠ R in atTop,
      ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)) y)
    {Qu Qu' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      u').comp Qu' = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V,
      ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueComposition q x u u' R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have h₀ := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have h₀' := Real.tendsto_const_mul_exp_mul_atBot C hκ
  have hJe : ContDiff ℝ ℓ (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) :=
    contDiff_toContinuousLinearMap_of_eventually_contDiffOn_plumbed hq hrq hr hJℓ hJb hJbe
  -- The regular pieces give uniformly bounded right inverses along the pre-glued compositions.
  obtain ⟨C₁, hQ⟩ :=
    ω.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition hq hrq hr
      hab hHa hHb (fun p ↦ (hHas p).of_le h2) (fun p ↦ (hHbs p).of_le h2) (hJe.of_le hℓ')
      (hJℓ.mono fun R hR z hz ↦ (hR.contDiffAt (prod_mem_nhds
        ((isWeight_movingEndsWeight _).isOpen.mem_nhds hz) univ_mem)).of_le hℓ')
      hJb hJa hJbe hx hxp (hu.of_le hℓ') (hu'.of_le hℓ')
      (tendstoUniformlyOn_of_norm_sub_le h₀ hux)
      (tendstoUniformlyOn_of_norm_sub_le h₀ hdux)
      (tendstoUniformlyOn_of_norm_sub_le h₀' hu'x)
      (tendstoUniformlyOn_of_norm_sub_le h₀' hdu'x)
      hQu hQu'
  exact ω.exists_eventually_exists_floerOperator_eq_zero_preglueComposition hℓ hq hrq hr hab hHa hHb
    hHas hHbs hJe.continuous hJb hJa hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x huB
    hu'B hp hpt hJℓ hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- The zeroth order term of the plumbed Floer data, read in the orthonormal frame of the metric, is
continuous on the plumbed sphere of neck length `2R > 4`. -/
theorem continuousOn_floerConformalZerothOrder_plumbedPerturbation (ω : SymplecticForm V)
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p))) {R : ℝ}
    (hR : 2 < R) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)))
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ) := by
  have hK (v : ℂ) := contDiffOn_uncurry_plumbedPerturbation_movingEndsDomain (n := 2) hq hrq hr hHa
    hHb hHas hHbs hab (by linarith : 4 < 2 * R) v
  have hρ := isWeight_movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]
  exact ω.continuousOn_floerConformalZerothOrder hρ.continuousOn hρ.pos
    (ω.contDiffOn_uncurry_floerZerothOrder (isOpen_movingEndsDomain _) hJ (hK 1)
      (hK Complex.I)).continuousOn

/-- An operator with a bounded right inverse `Q` and zero kernel is bounded below, with constant
`‖Q‖`. -/
private theorem norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E →L[ℝ] F} {Q : F →L[ℝ] E} (hQ : D.comp Q = ContinuousLinearMap.id ℝ F)
    (hD : D.ker = ⊥) (y : E) : ‖y‖ ≤ ‖Q‖ * ‖D y‖ := by
  have h : Q (D y) = y := LinearMap.ker_eq_bot.1 hD (by exact congr($hQ (D y)))
  simpa only [h] using Q.le_opNorm (D y)

/-- **Two rigid regular Floer pairs of pants broken at an orbit glue uniquely.** Under the
hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_exists_floerOperator_eq_zero_preglueComposition_of_regular`,
suppose moreover that `u` and `u'` are rigid: the linearized operators `D_u` and `D_{u'}` have zero
kernel. Then there are a radius `r₀ > 0`, a constant `C'` and sections `ξ_R ∈ W^{1,p}_0` such that
for every large `R`, with `w_R = preglueComposition q x u u' R` the pre-glued composition,

* `‖ξ_R‖ ≤ C' e^{-κ R}`, and `w_R + ξ_R` is of class `C^ℓ` on the plumbed sphere of neck length `2R`
  and solves the Floer equation of `J_R` and the plumbed perturbation `K_R` at every point of it;
* `ξ_R` is the only `η ∈ W^{1,p}_0` with `‖η‖ ≤ r₀` for which `w_R + η` solves this equation in jet
  form almost everywhere.

The radius does not depend on the neck length. So each pair of rigid pairs of pants broken at an
orbit contributes exactly one solution near it to every plumbed sphere with a long neck. -/
theorem exists_pos_eventually_floerOperator_eq_zero_and_unique_preglueComposition_of_ker_eq_bot
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Ha p)))
    (hHbs : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ ℓ u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ∀ᶠ R in atTop,
      ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)) y)
    {Qu Qu' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      u').comp Qu' = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).ker = ⊥)
    (hDu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      u').ker = ⊥) :
    ∃ r₀ > 0, ∃ C', ∃ ξ : (R : ℝ) → W1p V
        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      ∀ᶠ R in atTop, ‖ξ R‖ ≤ C' * Real.exp (-(κ * R)) ∧
        ContDiffOn ℝ ℓ (fun z ↦ preglueComposition q x u u' R z + continuousValue p
            (hasBoundedGeometry_movingEndsWeight
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) (ξ R) z)
          (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ∧
        (∀ z ∈ movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter],
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
              Complex.I)
            (fun z ↦ preglueComposition q x u u' R z + continuousValue p
              (hasBoundedGeometry_movingEndsWeight
                ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) (ξ R) z) z = 0) ∧
        ∀ η : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
          ‖η‖ ≤ r₀ →
          ((∀ᵐ z ∂areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]),
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                  fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                  z).2.1 +
              (J R z (preglueComposition q x u u' R z + continuousValue p
                  (hasBoundedGeometry_movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z)).toLinearMap
                ((√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                    z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
                  Complex.I) z
                (preglueComposition q x u u' R z + continuousValue p
                  (hasBoundedGeometry_movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z) = 0) ↔
            η = ξ R) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  have h₀ := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have h₀' := Real.tendsto_const_mul_exp_mul_atBot C hκ
  have hJe : ContDiff ℝ ℓ (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) :=
    contDiff_toContinuousLinearMap_of_eventually_contDiffOn_plumbed hq hrq hr hJℓ hJb hJbe
  have hJw := hJℓ.mono fun R hR z hz ↦ (hR.contDiffAt (x := (z, preglueComposition q x u u' R z))
    (prod_mem_nhds ((isWeight_movingEndsWeight _).isOpen.mem_nhds hz) univ_mem)).of_le hℓ'
  have hux₀ := tendstoUniformlyOn_of_norm_sub_le h₀ hux
  have hdux₀ := tendstoUniformlyOn_of_norm_sub_le h₀ hdux
  have hu'x₀ := tendstoUniformlyOn_of_norm_sub_le h₀' hu'x
  have hdu'x₀ := tendstoUniformlyOn_of_norm_sub_le h₀' hdu'x
  have hMu := ω.memLp_floerConformalJetCoeff_of_floerConformalW1pOperator_comp_eq_id hQu
  have hMu' := ω.memLp_floerConformalJetCoeff_of_floerConformalW1pOperator_comp_eq_id hQu'
  have hNu := norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot
    (E := W1p V thricePuncturedSphereReal cylindricalWeight p) hQu hDu
  have hNu' := norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot
    (E := W1p V thricePuncturedSphereReal cylindricalWeight p) hQu' hDu'
  -- Along the pre-glued compositions the linearized operators are uniformly invertible.
  obtain ⟨C₁, hQ⟩ :=
    ω.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition hq hrq hr
      hab hHa hHb (fun p ↦ (hHas p).of_le h2) (fun p ↦ (hHbs p).of_le h2) (hJe.of_le hℓ') hJw
      hJb hJa hJbe hx hxp (hu.of_le hℓ') (hu'.of_le hℓ') hux₀ hdux₀ hu'x₀ hdu'x₀ hQu hQu'
  obtain ⟨C₂, hD⟩ :=
    ω.exists_eventually_forall_norm_le_mul_norm_floerConformalW1pOperator_preglueComposition hq hrq
      hr hab hHa hHb (fun p ↦ (hHas p).of_le h2) (fun p ↦ (hHbs p).of_le h2) (hJe.of_le hℓ') hJw
      hJb hJa hJbe hx hxp (hu.of_le hℓ') (hu'.of_le hℓ') hux₀ hdux₀ hu'x₀ hdu'x₀ hMu hMu'
      hNu hNu'
  have hxℓ : ContDiff ℝ 1 x :=
    ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField (hHbs q) hx).of_le le_self_add).of_le hℓ'
  have hK (v : ℂ) := (eventually_gt_atTop (2 : ℝ)).mono fun R hR ↦
    contDiffOn_uncurry_plumbedPerturbation_movingEndsDomain hq hrq hr hHa hHb hHas hHbs hab
      (by linarith : 4 < 2 * R) v
  have hGc := (hJℓ.and (eventually_gt_atTop 2)).mono fun _ h ↦
    ω.continuousOn_floerConformalZerothOrder_plumbedPerturbation hq hrq hr hab hHa hHb
      (fun p ↦ (hHas p).of_le h2) (fun p ↦ (hHbs p).of_le h2) h.2 (h.1.of_le hℓ')
  obtain ⟨r₀, hr₀, C', ξ, hξ⟩ :=
    ω.exists_pos_eventually_ae_floerConformal_preglueComposition_add_iff_eq hq hrq hr hab hHa
      (fun p ↦ (hHas p).of_le (hℓ'.trans le_self_add)) ((hHbs q).of_le h2) hJe.continuous hJb hJa
      hJbe hJae hx hxp huF hu'F hκ hux hdux hu'x hdu'x huB hu'B hp hpt
      (hJℓ.mono fun _ h ↦ h.continuousOn) hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
      (hu.of_le hℓ') (hu'.of_le hℓ') hD
  refine ⟨r₀, hr₀, C', ξ, ?_⟩
  filter_upwards [hξ, hJℓ, hK 1, hK Complex.I,
    eventually_contDiffOn_preglueComposition hq hrq hr hxℓ hxp (hu.of_le hℓ') (hu'.of_le hℓ')]
    with R ⟨hξn, hξr, hiff⟩ hJR hK₁ hK₂ hwR
  obtain ⟨hreg, hF⟩ :=
    ω.contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
      (hasBoundedGeometry_movingEndsWeight _) hp hpt hℓ hJR hK₁ hK₂ hwR ((hiff _ hξr).2 rfl)
  exact ⟨hξn, hreg, hF, hiff⟩

end SymplecticForm

end TauCeti
