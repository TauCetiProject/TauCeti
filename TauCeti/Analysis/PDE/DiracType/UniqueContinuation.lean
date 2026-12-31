/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DiracType.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Normed.Module.Ball.Tangent
import TauCeti.Analysis.PDE.DiracType.Carleman
import TauCeti.MeasureTheory.Function.L2Space.ExpWeight.Vanishing

/-!
# Weak unique continuation for operators of Dirac type

Let `P u = ∑ i, c i (∂_{e i} u)` be a first-order operator with `C¹` coefficients which is of Dirac
type on a connected open subset `U` of a finite-dimensional real normed space
(`TauCeti.frameDiffOperator`, `TauCeti.IsCliffordFrameOn`). A `C¹` map `u` on `U` which satisfies
the differential inequality `‖P u‖ ≤ L ‖u‖` with a locally bounded `L`, and which vanishes on a
nonempty open set, vanishes on all of `U`
(`TauCeti.IsCliffordFrameOn.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`). In particular this
holds for the solutions of `P u + V u = 0` with a locally essentially bounded potential `V`, which
need not be continuous
(`TauCeti.IsCliffordFrameOn.eqOn_zero_of_frameDiffOperator_add_eq_zero_of_eventuallyEq_zero`).

## The proof

The local statement is continuation across a level set
(`TauCeti.IsCliffordFrameOn.eventuallyEq_zero_of_forall_le_eventuallyEq_zero`): if `h` is `C²` near
`p` with `dh ≠ 0` at `p` and `u` vanishes near every other point `x` close to `p` with `h x ≤ h p`,
then `u` vanishes near `p`. Cut `u` off near `p` and apply the Carleman estimate with weight
`exp (R (h - a)²)`, for a level `a` slightly above `h p`. The error made by the cutoff lives on a
compact set where `h > h p`. There the weight is no larger than near `p`, so the factor `R` in the
estimate gives the claim as `R → ∞`.

For the global statement, use linear coordinates to measure distances in a Euclidean norm, and
suppose that the open set where `u` vanishes locally has a boundary point in `U`. Then some ball
contained in that set has a point `p` of the complement on its boundary. The ball of half the radius
which is internally tangent at `p` touches the complement only at `p`, and the local statement
applies with `h` the squared distance to its centre.

## Main results

* `TauCeti.IsCliffordFrameOn.eventuallyEq_zero_of_forall_le_eventuallyEq_zero`: continuation across
  a level set.
* `TauCeti.IsCliffordFrameOn.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`: weak unique
  continuation for the differential inequality.
* `TauCeti.IsCliffordFrameOn.eqOn_zero_of_frameDiffOperator_add_eq_zero_of_eventuallyEq_zero`: weak
  unique continuation for `P u + V u = 0`.

## References

* B. Booß-Bavnbek, M. Marcolli, B.-L. Wang, *Weak UCP and perturbed monopole equations*,
  Internat. J. Math. 13 (2002), 987–1008, Theorem 2.7.
* B. Booß-Bavnbek, K. P. Wojciechowski, *Elliptic Boundary Problems for Dirac Operators*,
  Birkhäuser, 1993, Theorem 8.2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : ι → E → F →L[ℝ] F'} {e : ι → E → E} {U : Set E}

variable [FiniteDimensional ℝ E] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Off the part of the cutoff region where `u` is not locally zero, the operator applied to the
cut-off map `χ u` satisfies the same differential inequality as for `u`. -/
private theorem norm_frameDiffOperator_bump_smul_le {p : E} (χ : ContDiffBump p) {u : E → F}
    {L : ℝ} {x : E} (hL : ‖frameDiffOperator c e u x‖ ≤ L * ‖u x‖)
    (hx : x ∉ (closedBall p χ.rOut \ ball p χ.rIn) ∩ {y | ¬ u =ᶠ[𝓝 y] 0}) :
    ‖frameDiffOperator c e (fun y ↦ χ y • u y) x‖ ≤ L * ‖χ x • u x‖ := by
  have hzero (h0 : (fun y ↦ χ y • u y) =ᶠ[𝓝 x] fun _ ↦ 0) :
      ‖frameDiffOperator c e (fun y ↦ χ y • u y) x‖ ≤ L * ‖χ x • u x‖ := by
    rw [frameDiffOperator_congr (fun _ ↦ rfl) (fun _ ↦ rfl) h0]
    have h1 : χ x • u x = 0 := h0.eq_of_nhds
    simp [frameDiffOperator_def, h1]
  by_cases hu : u =ᶠ[𝓝 x] 0
  · exact hzero (hu.mono fun y hy ↦ by simp [hy])
  by_cases hin : x ∈ ball p χ.rIn
  · have h1 : (fun y ↦ χ y • u y) =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hin] with y hy
      simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
    rwa [frameDiffOperator_congr (fun _ ↦ rfl) (fun _ ↦ rfl) h1, h1.eq_of_nhds]
  · have hout : x ∈ (closedBall p χ.rOut)ᶜ := fun h ↦ hx ⟨⟨h, hin⟩, hu⟩
    refine hzero ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with y hy
    simp [χ.zero_of_le_dist (not_le.1 fun h ↦ hy (mem_closedBall.2 h)).le]

omit [CompleteSpace F] in
/-- Continuation across a level set, from the Carleman estimate for the cut-off map `χ u` with the
weight `exp (R (h - h p - T / 2)²)`, when `h` varies by at most `T / 2` on the support of `χ`. -/
private theorem eventuallyEq_zero_of_bump_estimate [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {p : E} (χ : ContDiffBump p)
    (hc : ∀ i, ContinuousOn (c i) (closedBall p χ.rOut))
    (he : ∀ i, ContinuousOn (e i) (closedBall p χ.rOut)) {h : E → ℝ} (hh : Continuous h) {u : E → F}
    (hv : ContDiff ℝ 1 fun y ↦ χ y • u y) {L T C R₀ : ℝ} (hT : 0 < T)
    (hL : ∀ x ∈ closedBall p χ.rOut, ‖frameDiffOperator c e u x‖ ≤ L * ‖u x‖)
    (hlevel : ∀ x ∈ closedBall p χ.rOut, x ≠ p → h x ≤ h p → u =ᶠ[𝓝 x] 0)
    (hhT : ∀ x ∈ closedBall p χ.rOut, |h x - h p| ≤ T / 2)
    (hest : ∀ R ≥ R₀, R * ∫ x, Real.exp (R * (h x - (h p + T / 2)) ^ 2) * ‖χ x • u x‖ ^ 2 ∂μ ≤
      C * ∫ x, Real.exp (R * (h x - (h p + T / 2)) ^ 2) *
        ‖frameDiffOperator c e (fun y ↦ χ y • u y) x‖ ^ 2 ∂μ) : u =ᶠ[𝓝 p] 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hK := isCompact_closedBall p χ.rOut
  have hts : tsupport (fun y ↦ χ y • u y) ⊆ closedBall p χ.rOut :=
    (closure_mono (Function.support_smul_subset_left _ _)).trans χ.tsupport_eq.subset
  -- The error of the cutoff is carried by a compact set on which `h > h p`.
  set A := (closedBall p χ.rOut \ ball p χ.rIn) ∩ {y | ¬ u =ᶠ[𝓝 y] 0}
  have hA : IsCompact A := (hK.diff isOpen_ball).inter_right
    (isOpen_setOfPred_eventually_nhds (p := fun y ↦ u y = 0)).isClosed_compl
  obtain ⟨η, hη, hηA⟩ := hA.exists_forall_le' (f := fun x ↦ h x - h p)
    (hh.sub continuous_const).continuousOn (a := 0) fun x hx ↦
      sub_pos.2 (not_le.1 fun hle ↦ hx.2 (hlevel x hx.1.1 (by
        rintro rfl
        exact hx.1.2 (mem_ball_self χ.rIn_pos)) hle))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_frameDiffOperator hc he (hv.continuous_fderiv one_ne_zero).continuousOn)
  set δ := min η (T / 2)
  have hδ : 0 < δ := lt_min hη (half_pos hT)
  have hδT : δ ≤ T / 2 := min_le_right _ _
  have hV : IsOpen (ball p χ.rIn ∩ {x | |h x - h p| < δ}) := isOpen_ball.inter
    (isOpen_lt (hh.sub continuous_const).abs continuous_const)
  have hvV := eqOn_zero_of_mul_integral_exp_mul_norm_sq_le (V := ball p χ.rIn ∩ _) (L := L ^ 2)
    (φ := fun x ↦ (h x - (h p + T / 2)) ^ 2) (b := (T / 2 - δ) ^ 2) hest hv.continuous
    (hK.of_isClosed_subset (isClosed_tsupport _) hts) ((hh.sub continuous_const).pow 2)
    (fun x ↦ sq_nonneg _) ((integrableOn_const (C := B ^ 2)
      hA.measure_lt_top.ne).integrable_indicator hA.measurableSet) (fun x ↦ ?_) (fun x hx ↦ ?_) hV
    (fun x hx ↦ ?_)
  · filter_upwards [hV.mem_nhds ⟨mem_ball_self χ.rIn_pos, by simpa using hδ⟩] with x hx
    simpa [χ.one_of_mem_closedBall (ball_subset_closedBall hx.1)] using hvV hx
  · by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hB x hx.1.1) 2).trans
        (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hx, add_zero, ← mul_pow]
    by_cases hxK : x ∈ closedBall p χ.rOut
    · exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_frameDiffOperator_bump_smul_le χ (hL x hxK) hx) 2
    · simpa [frameDiffOperator_of_notMem_tsupport fun h ↦ hxK (hts h)] using sq_nonneg _
  · replace hx : x ∈ A := mem_of_indicator_ne_zero hx
    have h2 := abs_le.1 (hhT x hx.1.1)
    nlinarith [hηA x hx, min_le_left η (T / 2)]
  · nlinarith [abs_lt.1 (show |h x - h p| < δ from hx.2)]

/-- Continuation across a level set, with all hypotheses on a fixed ball. -/
private theorem IsCliffordFrameOn.eventuallyEq_zero_of_forall_le_eventuallyEq_zero_ball {p : E}
    {r : ℝ} (hr : 0 < r)
    (H : IsCliffordFrameOn c e (ball p r)) (hc : ∀ i, ContDiffOn ℝ 1 (c i) (ball p r))
    (he : ∀ i, ContDiffOn ℝ 1 (e i) (ball p r)) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hdh : ∀ x ∈ ball p r, fderiv ℝ h x ≠ 0) {u : E → F} (hu : ContDiffOn ℝ 1 u (ball p r))
    {L : ℝ} (hL : ∀ x ∈ ball p r, ‖frameDiffOperator c e u x‖ ≤ L * ‖u x‖)
    (hlevel : ∀ x ∈ ball p r, x ≠ p → h x ≤ h p → u =ᶠ[𝓝 x] 0) : u =ᶠ[𝓝 p] 0 := by
  borelize E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hKr : closedBall p (r / 2) ⊆ ball p r := closedBall_subset_ball (by linarith)
  obtain ⟨T, hT, C, R₀, -, -, hest⟩ := (H.mono hKr).exists_carleman_estimate
    (μ := Measure.addHaar) (isCompact_closedBall p (r / 2)) isOpen_ball hKr hc he
    hh.contDiffOn fun x hx ↦ hdh x (hKr hx)
  -- Shrink the ball so that `h` varies by at most `T / 2`, and cut off there.
  obtain ⟨ρ₀, hρ₀, hρh⟩ := Metric.continuousAt_iff.1 hh.continuous.continuousAt (T / 2)
    (half_pos hT)
  set ρ := min (ρ₀ / 2) (r / 2)
  have hρ : 0 < ρ := by positivity
  have hρr : closedBall p ρ ⊆ closedBall p (r / 2) :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hhT (x) (hx : x ∈ closedBall p ρ) : |h x - h p| ≤ T / 2 := by
    have h1 : dist x p < ρ₀ := (mem_closedBall.1 hx).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hρ₀))
    simpa [Real.dist_eq] using (hρh h1).le
  let χ : ContDiffBump p := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hts : tsupport (fun y ↦ χ y • u y) ⊆ closedBall p ρ :=
    (closure_mono (Function.support_smul_subset_left _ _)).trans χ.tsupport_eq.subset
  have hball := hρr.trans hKr
  have hv : ContDiff ℝ 1 fun y ↦ χ y • u y := hu.contDiff_smul_of_tsupport_subset isOpen_ball
    χ.contDiff.contDiffOn (χ.tsupport_eq.subset.trans hball)
  exact eventuallyEq_zero_of_bump_estimate χ (fun i ↦ (hc i).continuousOn.mono hball)
    (fun i ↦ (he i).continuousOn.mono hball) hh.continuous hv hT (fun x hx ↦ hL x (hball hx))
    (fun x hx ↦ hlevel x (hball hx)) hhT
    (hest _ hv (hts.trans hρr) (h p + T / 2) fun x hx ↦ by
      have := abs_le.1 (hhT x (hts hx))
      rw [abs_le]
      constructor <;> linarith)

/-- **Continuation across a level set.** Let the frame `(c, e)` be `C¹` near `p` and satisfy the
Clifford relations near `p`, let `u` be `C¹` near `p` with `‖P u‖ ≤ L ‖u‖`, and let `h` be `C²` near
`p` with nonzero derivative at `p`. If `u` vanishes near every `x ≠ p` close to `p` with
`h x ≤ h p`, then `u` vanishes near `p`. -/
theorem IsCliffordFrameOn.eventuallyEq_zero_of_forall_le_eventuallyEq_zero
    (H : IsCliffordFrameOn c e U) {p : E} (hU : U ∈ 𝓝 p) (hc : ∀ i, ContDiffAt ℝ 1 (c i) p)
    (he : ∀ i, ContDiffAt ℝ 1 (e i) p) {h : E → ℝ} (hh : ContDiffAt ℝ 2 h p)
    (hdh : fderiv ℝ h p ≠ 0) {u : E → F} (hu : ContDiffAt ℝ 1 u p) {L : ℝ}
    (hL : ∀ᶠ x in 𝓝 p, ‖frameDiffOperator c e u x‖ ≤ L * ‖u x‖)
    (hlevel : ∀ᶠ x in 𝓝 p, x ≠ p → h x ≤ h p → u =ᶠ[𝓝 x] 0) : u =ᶠ[𝓝 p] 0 := by
  obtain ⟨h', hh', -, hhh'⟩ := hh.exists_contDiff_eventuallyEq_of_finiteDimensional 2
  have hd : ∀ᶠ x in 𝓝 p, fderiv ℝ h' x ≠ 0 :=
    (hh'.continuous_fderiv two_ne_zero).continuousAt.eventually_ne (by rwa [hhh'.fderiv_eq])
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (eventually_mem_set.2 hU).and <| (eventually_all.2 fun i ↦ (hc i).eventually (by simp)).and <|
    (eventually_all.2 fun i ↦ (he i).eventually (by simp)).and <| hd.and <|
    (hu.eventually (by simp)).and <| hL.and <| hlevel.and hhh'
  choose! hxU hcx hex hdx hux hLx hlevx hhx using hball
  refine (H.mono hxU).eventuallyEq_zero_of_forall_le_eventuallyEq_zero_ball hr
    (fun i x hx ↦ (hcx x hx i).contDiffWithinAt) (fun i x hx ↦ (hex x hx i).contDiffWithinAt) hh'
    hdx (fun x hx ↦ (hux x hx).contDiffWithinAt) hLx fun x hx hxp hle ↦ hlevx x hx hxp ?_
  rwa [hhx x hx, hhh'.eq_of_nhds] at hle

end Local

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace F] {c : ι → E → F →L[ℝ] F'} {e : ι → E → E} {U : Set E}

/-- **Weak unique continuation for operators of Dirac type.** Let `U` be a connected open subset of
a finite-dimensional space, let the frame `(c, e)` be `C¹` on `U` and satisfy the Clifford relations
there, and let `u` be a `C¹` map on `U` with `‖P u‖ ≤ L ‖u‖` for a locally bounded `L`. If `u`
vanishes near one point of `U`, then `u` vanishes on `U`. -/
theorem IsCliffordFrameOn.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero
    (H : IsCliffordFrameOn c e U) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hc : ∀ i, ContDiffOn ℝ 1 (c i) U) (he : ∀ i, ContDiffOn ℝ 1 (e i) U)
    {u : E → F} (hu : ContDiffOn ℝ 1 u U)
    (hL : ∀ x ∈ U, ∃ L : ℝ, ∀ᶠ y in 𝓝 x, ‖frameDiffOperator c e u y‖ ≤ L * ‖u y‖)
    {z : E} (hz : z ∈ U) (huz : u =ᶠ[𝓝 z] 0) : EqOn u 0 U := by
  set Z := {x | u =ᶠ[𝓝 x] 0}
  have hZ : IsOpen Z := isOpen_setOfPred_eventually_nhds
  suffices hsub : U ⊆ Z from fun x hx ↦ (hsub hx).eq_of_nhds
  refine hUc.subset_of_closure_inter_subset hZ ⟨z, hz, huz⟩ fun q ⟨hqc, hqU⟩ ↦ ?_
  by_contra hqZ
  -- In Euclidean coordinates, a ball in `Z` which is tangent to the complement at `φ.symm p ∈ U`.
  let φ := toEuclidean (E := E)
  obtain ⟨p, hpU, hpZ, m, hmp, hball⟩ := (hZ.preimage
    φ.symm.continuous).exists_closedBall_sdiff_singleton_subset (q := φ q) (U := φ.symm ⁻¹' U)
    (by simpa [← φ.symm.preimage_closure] using hqc) (by simpa using hqZ)
    ((hU.preimage φ.symm.continuous).mem_nhds (by simpa using hqU))
  obtain ⟨L, hLp⟩ := hL _ hpU
  have hUp := hU.mem_nhds hpU
  refine hpZ (H.eventuallyEq_zero_of_forall_le_eventuallyEq_zero hUp
    (fun i ↦ (hc i).contDiffAt hUp) (fun i ↦ (he i).contDiffAt hUp) (h := fun x ↦ ‖φ x - m‖ ^ 2)
    ((φ.contDiff.sub contDiff_const).norm_sq ℝ).contDiffAt (fun h0 ↦ ?_) (hu.contDiffAt hUp) hLp
    (.of_forall fun x hxp hx ↦ ?_))
  · -- The derivative of `‖φ x - m‖ ^ 2` in the radial direction is not zero.
    have hd : fderiv ℝ (fun x ↦ ‖φ x - m‖ ^ 2) (φ.symm p) (φ.symm (p - m)) = 2 * ‖p - m‖ ^ 2 := by
      rw [((φ.hasFDerivAt.sub_const m).norm_sq).fderiv]
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearEquiv.coe_coe, φ.apply_symm_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul,
        Nat.cast_ofNat]
    rw [h0, _root_.zero_apply] at hd
    exact hmp (sub_eq_zero.1 (by simpa using hd.symm)).symm
  · have hxm : dist (φ x) m ≤ dist p m := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using hx)
    have hxZ : x ∈ Z := by
      simpa using hball ⟨mem_closedBall.2 hxm, fun h ↦ hxp (φ.injective (by simpa using h))⟩
    exact hxZ

/-- **Weak unique continuation for `P u + V u = 0`**, with `P` of Dirac type and a potential `V`
which is locally essentially bounded and otherwise arbitrary, for a measure `μ` which charges every
nonempty open set. On a connected open set, a `C¹` solution almost everywhere which vanishes near
one point vanishes everywhere. -/
theorem IsCliffordFrameOn.eqOn_zero_of_frameDiffOperator_add_eq_zero_of_eventuallyEq_zero
    [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    (H : IsCliffordFrameOn c e U) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hc : ∀ i, ContDiffOn ℝ 1 (c i) U) (he : ∀ i, ContDiffOn ℝ 1 (e i) U) {V : E → F →L[ℝ] F'}
    (hV : ∀ x ∈ U, ∃ L : ℝ, ∃ t ∈ 𝓝 x, ∀ᵐ y ∂μ.restrict t, ‖V y‖ ≤ L) {u : E → F}
    (hu : ContDiffOn ℝ 1 u U) (hsol : ∀ᵐ x ∂μ.restrict U, frameDiffOperator c e u x + V x (u x) = 0)
    {z : E} (hz : z ∈ U) (huz : u =ᶠ[𝓝 z] 0) : EqOn u 0 U := by
  refine H.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hU hUc hc he hu (fun x hx ↦ ?_) hz huz
  obtain ⟨L, t, ht, hL⟩ := hV x hx
  refine ⟨L, ?_⟩
  -- The bound `‖P u‖ ≤ L ‖u‖` holds almost everywhere near `x`, and both sides are continuous.
  set W := interior t ∩ U
  have hWU : W ⊆ U := inter_subset_right
  have hPu : ContinuousOn (fun y ↦ ‖frameDiffOperator c e u y‖) W :=
    (continuousOn_frameDiffOperator (fun i ↦ (hc i).continuousOn) (fun i ↦ (he i).continuousOn)
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)).norm.mono hWU
  have hae : (fun y ↦ min (L * ‖u y‖) ‖frameDiffOperator c e u y‖) =ᵐ[μ.restrict W]
      fun y ↦ ‖frameDiffOperator c e u y‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans interior_subset) hL,
      ae_restrict_of_ae_restrict_of_subset hWU hsol] with y hy hys
    rw [min_eq_right_iff, eq_neg_of_add_eq_zero_left hys, norm_neg]
    exact (V y).le_of_opNorm_le hy (u y)
  have heq := Measure.eqOn_open_of_ae_eq hae (isOpen_interior.inter hU)
    (continuous_min.comp_continuousOn
      ((continuousOn_const.mul (hu.continuousOn.mono hWU).norm).prodMk hPu)) hPu
  filter_upwards [(isOpen_interior.inter hU).mem_nhds ⟨mem_interior_iff_mem_nhds.2 ht, hx⟩]
    with y hy
  exact min_eq_right_iff.1 (heq hy)

end Global

end TauCeti
