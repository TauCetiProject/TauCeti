/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DiracType.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.PDE.DiracType.Carleman

/-!
# Weak unique continuation for operators of Dirac type

Let `P u = ∑ i, c i (∂_{e i} u)` be a first-order operator with `C¹` coefficients which is of Dirac
type on a connected open subset `U` of a finite-dimensional real normed space
(`TauCeti.diracFrameOperator`, `TauCeti.IsCliffordFrameOn`). A `C¹` map `u` on `U` which satisfies
the differential inequality `‖P u‖ ≤ L ‖u‖` with a locally bounded `L`, and which vanishes on a
nonempty open set, vanishes on all of `U`
(`TauCeti.IsCliffordFrameOn.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`). In particular this
holds for the solutions of `P u + V u = 0` with a locally bounded potential `V`, which need not be
continuous
(`TauCeti.IsCliffordFrameOn.eqOn_zero_of_diracFrameOperator_add_eq_zero_of_eventuallyEq_zero`).

## The proof

The local statement is continuation across a level set
(`TauCeti.IsCliffordFrameOn.eventuallyEq_zero_of_level`): if `h` is `C²` near `p` with `dh ≠ 0` at
`p` and `u` vanishes near every other point `x` close to `p` with `h x ≤ h p`, then `u` vanishes
near `p`. Cut `u` off near `p` and apply the Carleman estimate with weight `exp (R (h - a)²)`, for a
level `a` slightly above `h p`. The error made by the cutoff lives on a compact set where `h > h p`.
There the weight is no larger than near `p`, so the factor `R` in the estimate gives the claim as
`R → ∞`.

For the global statement, use linear coordinates to measure distances in a Euclidean norm, and
suppose that the open set where `u` vanishes locally has a boundary point in `U`. Then some ball
contained in that set has a point `p` of the complement on its boundary. The ball of half the radius
which is internally tangent at `p` touches the complement only at `p`, and the local statement
applies with `h` the squared distance to its centre.

## Main results

* `TauCeti.IsCliffordFrameOn.eventuallyEq_zero_of_level`: continuation across a level set.
* `TauCeti.IsCliffordFrameOn.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`: weak unique
  continuation for the differential inequality.
* `TauCeti.IsCliffordFrameOn.eqOn_zero_of_diracFrameOperator_add_eq_zero_of_eventuallyEq_zero`: weak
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

section Weight

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {v : E → F} {s q : E → ℝ} {A V : Set E} {L B C b : ℝ}

omit [InnerProductSpace ℝ F] [NormedSpace ℝ E] in
/-- A weighted estimate at a large parameter `R`, after removing the weights. The weight
`exp (R s²)` on `V` is at least its value on the set `A` which carries the error. -/
private theorem mul_setIntegral_norm_sq_le (hv : Continuous v) (hvc : HasCompactSupport v)
    (hs : Continuous s) (hq : ∀ x, 0 ≤ q x) (hA : IsCompact A) (hV : IsOpen V) (hC : 0 ≤ C)
    (hB : 0 ≤ B) {R : ℝ} (hR : 0 ≤ R) (hRL : 2 * (C * L) ≤ R)
    (hest : R * ∫ x, Real.exp (R * s x ^ 2) * ‖v x‖ ^ 2 ∂μ ≤
      C * ∫ x, Real.exp (R * s x ^ 2) * q x ∂μ)
    (hqle : ∀ x, q x ≤ L * ‖v x‖ ^ 2 + A.indicator (fun _ ↦ B) x)
    (hsA : ∀ x ∈ A, s x ^ 2 ≤ b) (hsV : ∀ x ∈ V, b ≤ s x ^ 2) :
    R * ∫ x in V, ‖v x‖ ^ 2 ∂μ ≤ 2 * (C * ∫ x, A.indicator (fun _ ↦ B) x ∂μ) := by
  have hN : Integrable (fun x ↦ ‖v x‖ ^ 2) μ := (hv.norm.pow 2).integrable_of_hasCompactSupport
    (.intro hvc.isCompact fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI : Integrable (A.indicator fun _ ↦ B) μ :=
    (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.measurableSet
  have hNw : Integrable (fun x ↦ Real.exp (R * s x ^ 2) * ‖v x‖ ^ 2) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul (hs.pow 2))).mul
      (hv.norm.pow 2)).integrable_of_hasCompactSupport
      (.intro hvc.isCompact fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  set N := ∫ x, Real.exp (R * s x ^ 2) * ‖v x‖ ^ 2 ∂μ
  set I := ∫ x, A.indicator (fun _ ↦ B) x ∂μ
  have hN0 : 0 ≤ N := integral_nonneg fun x ↦ by positivity
  have hq' : ∫ x, Real.exp (R * s x ^ 2) * q x ∂μ ≤ L * N + Real.exp (R * b) * I := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hNw.const_mul _) (hI.const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (Real.exp_nonneg _) (hq x))
      ((hNw.const_mul _).add (hI.const_mul _)) (.of_forall fun x ↦ ?_)
    refine (mul_le_mul_of_nonneg_left (hqle x) (Real.exp_nonneg _)).trans ?_
    rw [mul_add, mul_left_comm]
    refine add_le_add_right ?_ _
    by_cases hx : x ∈ A
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsA x hx)
        hR)) (indicator_nonneg (fun _ _ ↦ hB) x)
    · simp [hx]
  have hJ : Real.exp (R * b) * ∫ x in V, ‖v x‖ ^ 2 ∂μ ≤ N := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hN.integrableOn.const_mul _) hNw.integrableOn hV.measurableSet
      fun x hx ↦ ?_).trans (setIntegral_le_integral hNw (.of_forall fun x ↦ by positivity))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsV x hx) hR))
      (by positivity)
  have h3 := hest.trans (mul_le_mul_of_nonneg_left hq' hC)
  have h4 := mul_le_mul_of_nonneg_right hRL hN0
  have h5 := mul_le_mul_of_nonneg_left hJ hR
  exact le_of_mul_le_mul_left (by nlinarith : Real.exp (R * b) * (R * ∫ x in V, ‖v x‖ ^ 2 ∂μ) ≤
    Real.exp (R * b) * (2 * (C * I))) (Real.exp_pos _)

omit [InnerProductSpace ℝ F] [NormedSpace ℝ E] in
/-- The limit `R → ∞` in a weighted estimate: if the weight `exp (R s²)` on `V` is at least its
value on the set `A` which carries the error, then `v` vanishes on `V`. -/
private theorem eqOn_zero_of_weighted_estimate [μ.IsOpenPosMeasure] (hv : Continuous v)
    (hvc : HasCompactSupport v) (hs : Continuous s) (hq : ∀ x, 0 ≤ q x) (hA : IsCompact A)
    (hV : IsOpen V) {R₀ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hest : ∀ R ≥ R₀, R * ∫ x, Real.exp (R * s x ^ 2) * ‖v x‖ ^ 2 ∂μ ≤
      C * ∫ x, Real.exp (R * s x ^ 2) * q x ∂μ)
    (hqle : ∀ x, q x ≤ L * ‖v x‖ ^ 2 + A.indicator (fun _ ↦ B) x)
    (hsA : ∀ x ∈ A, s x ^ 2 ≤ b) (hsV : ∀ x ∈ V, b ≤ s x ^ 2) : EqOn v 0 V := by
  have hN : Integrable (fun x ↦ ‖v x‖ ^ 2) μ := (hv.norm.pow 2).integrable_of_hasCompactSupport
    (.intro hvc.isCompact fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  set I := ∫ x, A.indicator (fun _ ↦ B) x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ indicator_nonneg (fun _ _ ↦ hB) x
  have hJ0 : ∫ x in V, ‖v x‖ ^ 2 ∂μ = 0 := by
    refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (setIntegral_nonneg hV.measurableSet
      fun x _ ↦ by positivity)
    set J := ∫ x in V, ‖v x‖ ^ 2 ∂μ
    set R := max (max R₀ (2 * (C * L))) (2 * (C * I) / J + 1)
    have hR1 : 2 * (C * I) / J + 1 ≤ R := le_max_right _ _
    have h1 := mul_setIntegral_norm_sq_le hv hvc hs hq hA hV hC hB (le_trans (by positivity) hR1)
      ((le_max_right _ _).trans (le_max_left _ _))
      (hest R ((le_max_left _ _).trans (le_max_left _ _))) hqle hsA hsV
    have h2 := (le_div_iff₀ hpos).2 h1
    linarith
  have hae : (fun x ↦ ‖v x‖ ^ 2) =ᵐ[μ.restrict V] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ by positivity)
      hN.integrableOn).1 hJ0
  have hon := Measure.eqOn_open_of_ae_eq hae hV (hv.norm.pow 2).continuousOn continuousOn_const
  exact fun x hx ↦ by simpa using hon hx

end Weight

variable [FiniteDimensional ℝ E] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Off the part of the cutoff region where `u` is not locally zero, the operator applied to the
cut-off map `χ u` satisfies the same differential inequality as for `u`. -/
private theorem norm_diracFrameOperator_bump_smul_le {p : E} (χ : ContDiffBump p) {u : E → F}
    {L : ℝ} {x : E} (hL : ‖diracFrameOperator c e u x‖ ≤ L * ‖u x‖)
    (hx : x ∉ (closedBall p χ.rOut \ ball p χ.rIn) ∩ {y | ¬ u =ᶠ[𝓝 y] 0}) :
    ‖diracFrameOperator c e (fun y ↦ χ y • u y) x‖ ≤ L * ‖χ x • u x‖ := by
  have hzero (h0 : (fun y ↦ χ y • u y) =ᶠ[𝓝 x] fun _ ↦ 0) :
      ‖diracFrameOperator c e (fun y ↦ χ y • u y) x‖ ≤ L * ‖χ x • u x‖ := by
    rw [diracFrameOperator_congr (fun _ ↦ rfl) (fun _ ↦ rfl) h0]
    have h1 : χ x • u x = 0 := h0.eq_of_nhds
    simp [diracFrameOperator_def, h1]
  by_cases hu : u =ᶠ[𝓝 x] 0
  · exact hzero (hu.mono fun y hy ↦ by simp [hy])
  by_cases hin : x ∈ ball p χ.rIn
  · have h1 : (fun y ↦ χ y • u y) =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hin] with y hy
      simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
    rwa [diracFrameOperator_congr (fun _ ↦ rfl) (fun _ ↦ rfl) h1, h1.eq_of_nhds]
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
    (hv : ContDiff ℝ 1 fun y ↦ χ y • u y) {L T C R₀ : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hL : ∀ x ∈ closedBall p χ.rOut, ‖diracFrameOperator c e u x‖ ≤ L * ‖u x‖)
    (hlevel : ∀ x ∈ closedBall p χ.rOut, x ≠ p → h x ≤ h p → u =ᶠ[𝓝 x] 0)
    (hhT : ∀ x ∈ closedBall p χ.rOut, |h x - h p| ≤ T / 2)
    (hest : ∀ R ≥ R₀, R * ∫ x, Real.exp (R * (h x - (h p + T / 2)) ^ 2) * ‖χ x • u x‖ ^ 2 ∂μ ≤
      C * ∫ x, Real.exp (R * (h x - (h p + T / 2)) ^ 2) *
        ‖diracFrameOperator c e (fun y ↦ χ y • u y) x‖ ^ 2 ∂μ) : u =ᶠ[𝓝 p] 0 := by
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
    (continuousOn_diracFrameOperator hc he (hv.continuous_fderiv one_ne_zero).continuousOn)
  set δ := min η (T / 2)
  have hδ : 0 < δ := lt_min hη (half_pos hT)
  have hδT : δ ≤ T / 2 := min_le_right _ _
  have hV : IsOpen (ball p χ.rIn ∩ {x | |h x - h p| < δ}) := isOpen_ball.inter
    (isOpen_lt (hh.sub continuous_const).abs continuous_const)
  have hvV := eqOn_zero_of_weighted_estimate hv.continuous
    (hK.of_isClosed_subset (isClosed_tsupport _) hts)
    (s := fun x ↦ h x - (h p + T / 2)) (hh.sub continuous_const)
    (fun x ↦ sq_nonneg _) hA hV (L := L ^ 2) (b := (T / 2 - δ) ^ 2) hC (sq_nonneg B) hest
    (fun x ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · filter_upwards [hV.mem_nhds ⟨mem_ball_self χ.rIn_pos, by simpa using hδ⟩] with x hx
    simpa [χ.one_of_mem_closedBall (ball_subset_closedBall hx.1)] using hvV hx
  · by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hB x hx.1.1) 2).trans
        (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hx, add_zero, ← mul_pow]
    by_cases hxK : x ∈ closedBall p χ.rOut
    · exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_diracFrameOperator_bump_smul_le χ (hL x hxK) hx) 2
    · simpa [diracFrameOperator_of_notMem_tsupport fun h ↦ hxK (hts h)] using sq_nonneg _
  · have h2 := abs_le.1 (hhT x hx.1.1)
    nlinarith [hηA x hx, min_le_left η (T / 2)]
  · nlinarith [abs_lt.1 (show |h x - h p| < δ from hx.2)]

/-- Continuation across a level set, with all hypotheses on a fixed ball. -/
private theorem IsCliffordFrameOn.eventuallyEq_zero_of_level_ball {p : E} {r : ℝ} (hr : 0 < r)
    (H : IsCliffordFrameOn c e (ball p r)) (hc : ∀ i, ContDiffOn ℝ 1 (c i) (ball p r))
    (he : ∀ i, ContDiffOn ℝ 1 (e i) (ball p r)) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hdh : ∀ x ∈ ball p r, fderiv ℝ h x ≠ 0) {u : E → F} (hu : ContDiffOn ℝ 1 u (ball p r))
    {L : ℝ} (hL : ∀ x ∈ ball p r, ‖diracFrameOperator c e u x‖ ≤ L * ‖u x‖)
    (hlevel : ∀ x ∈ ball p r, x ≠ p → h x ≤ h p → u =ᶠ[𝓝 x] 0) : u =ᶠ[𝓝 p] 0 := by
  borelize E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hKr : closedBall p (r / 2) ⊆ ball p r := closedBall_subset_ball (by linarith)
  obtain ⟨T, hT, C, R₀, hC, -, hest⟩ := (H.mono hKr).exists_carleman_estimate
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
    (fun i ↦ (he i).continuousOn.mono hball) hh.continuous hv hT hC (fun x hx ↦ hL x (hball hx))
    (fun x hx ↦ hlevel x (hball hx)) hhT
    (hest _ hv (hts.trans hρr) (h p + T / 2) fun x hx ↦ by
      have := abs_le.1 (hhT x (hts hx))
      rw [abs_le]
      constructor <;> linarith)

/-- **Continuation across a level set.** Let the frame `(c, e)` be `C¹` near `p` and satisfy the
Clifford relations near `p`, let `u` be `C¹` near `p` with `‖P u‖ ≤ L ‖u‖`, and let `h` be `C²` near
`p` with nonzero derivative at `p`. If `u` vanishes near every `x ≠ p` close to `p` with
`h x ≤ h p`, then `u` vanishes near `p`. -/
theorem IsCliffordFrameOn.eventuallyEq_zero_of_level (H : IsCliffordFrameOn c e U) {p : E}
    (hU : U ∈ 𝓝 p) (hc : ∀ i, ContDiffAt ℝ 1 (c i) p) (he : ∀ i, ContDiffAt ℝ 1 (e i) p) {h : E → ℝ}
    (hh : ContDiffAt ℝ 2 h p) (hdh : fderiv ℝ h p ≠ 0) {u : E → F} (hu : ContDiffAt ℝ 1 u p)
    {L : ℝ} (hL : ∀ᶠ x in 𝓝 p, ‖diracFrameOperator c e u x‖ ≤ L * ‖u x‖)
    (hlevel : ∀ᶠ x in 𝓝 p, x ≠ p → h x ≤ h p → u =ᶠ[𝓝 x] 0) : u =ᶠ[𝓝 p] 0 := by
  obtain ⟨h', hh', -, hhh'⟩ := hh.exists_contDiff_eventuallyEq_of_finiteDimensional 2
  have hd : ∀ᶠ x in 𝓝 p, fderiv ℝ h' x ≠ 0 :=
    (hh'.continuous_fderiv two_ne_zero).continuousAt.eventually_ne (by rwa [hhh'.fderiv_eq])
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (eventually_mem_set.2 hU).and <| (eventually_all.2 fun i ↦ (hc i).eventually (by simp)).and <|
    (eventually_all.2 fun i ↦ (he i).eventually (by simp)).and <| hd.and <|
    (hu.eventually (by simp)).and <| hL.and <| hlevel.and hhh'
  refine (H.mono fun x hx ↦ (hball x hx).1).eventuallyEq_zero_of_level_ball hr
    (fun i x hx ↦ ((hball x hx).2.1 i).contDiffWithinAt)
    (fun i x hx ↦ ((hball x hx).2.2.1 i).contDiffWithinAt) hh' (fun x hx ↦ (hball x hx).2.2.2.1)
    (fun x hx ↦ (hball x hx).2.2.2.2.1.contDiffWithinAt) (fun x hx ↦ (hball x hx).2.2.2.2.2.1)
    fun x hx hxp hle ↦ (hball x hx).2.2.2.2.2.2.1 hxp ?_
  rwa [(hball x hx).2.2.2.2.2.2.2, hhh'.eq_of_nhds] at hle

end Local

section Global

/-- **An internally tangent ball.** Let `q` be a boundary point of an open set `Z` in a Euclidean
space. Every neighbourhood of `q` contains a point `p ∉ Z` with a closed ball, centred at some
`m ≠ p` and with `p` on its boundary, which lies in `Z` except for `p`. -/
private theorem exists_notMem_forall_norm_sub_sq_le_imp_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Z U : Set E} (hZ : IsOpen Z) {q : E}
    (hq : q ∈ closure Z) (hqZ : q ∉ Z) (hU : U ∈ 𝓝 q) :
    ∃ p ∈ U, p ∉ Z ∧ ∃ m ≠ p, ∀ x ≠ p, ‖x - m‖ ^ 2 ≤ ‖p - m‖ ^ 2 → x ∈ Z := by
  -- The largest ball inside `Z` centred at a point `y ∈ Z` near `q` has a point `p ∉ Z` on its
  -- boundary, which is near `q` as well.
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨y, hyZ, hyq⟩ := Metric.mem_closure_iff.1 hq (r / 2) (half_pos hr)
  obtain ⟨p, hpZ, hpy⟩ := hZ.isClosed_compl.exists_infDist_eq_dist ⟨q, hqZ⟩ y
  have hle : dist y p ≤ dist y q := hpy ▸ infDist_le_dist_of_mem hqZ
  have hball (x : E) (hx : dist y x < dist y p) : x ∈ Z := by
    by_contra hxZ
    exact (hx.trans_le (hpy ▸ infDist_le_dist_of_mem hxZ)).false
  have hpy0 : y ≠ p := fun h ↦ hpZ (h ▸ hyZ)
  -- The ball of half the radius internally tangent at `p` touches the complement only at `p`.
  set m := midpoint ℝ y p
  have hmy : m - y = p - m := by simp [m, midpoint_sub_left, right_sub_midpoint]
  refine ⟨p, hrU (mem_ball.2 ?_), hpZ, m, fun h ↦ hpy0 (by simpa [m] using h),
    fun x hxp hx ↦ hball x ?_⟩
  · rw [dist_comm] at hyq
    linarith [dist_triangle p y q, dist_comm p y, dist_comm q y]
  · rw [dist_comm y x, dist_comm y p, dist_eq_norm, dist_eq_norm,
      ← sub_add_sub_cancel x m y, ← sub_add_sub_cancel p m y, hmy]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have h1 : 0 < ‖(x - m) - (p - m)‖ ^ 2 := by
      have : x - m - (p - m) ≠ 0 := by simpa [sub_eq_zero] using hxp
      positivity
    rw [norm_sub_sq_real] at h1
    rw [norm_add_sq_real, norm_add_sq_real, real_inner_self_eq_norm_sq]
    linarith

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
    (hL : ∀ x ∈ U, ∃ L : ℝ, ∀ᶠ y in 𝓝 x, ‖diracFrameOperator c e u y‖ ≤ L * ‖u y‖)
    {z : E} (hz : z ∈ U) (huz : u =ᶠ[𝓝 z] 0) : EqOn u 0 U := by
  set Z := {x | u =ᶠ[𝓝 x] 0}
  have hZ : IsOpen Z := isOpen_setOfPred_eventually_nhds
  suffices hsub : U ⊆ Z from fun x hx ↦ (hsub hx).eq_of_nhds
  refine hUc.subset_of_closure_inter_subset hZ ⟨z, hz, huz⟩ fun q ⟨hqc, hqU⟩ ↦ ?_
  by_contra hqZ
  -- In Euclidean coordinates, a ball in `Z` which is tangent to the complement at `φ.symm p ∈ U`.
  let φ := toEuclidean (E := E)
  obtain ⟨p, hpU, hpZ, m, hmp, hball⟩ := exists_notMem_forall_norm_sub_sq_le_imp_mem
    (hZ.preimage φ.symm.continuous) (q := φ q) (U := φ.symm ⁻¹' U)
    (by simpa [← φ.symm.preimage_closure] using hqc) (by simpa using hqZ)
    ((hU.preimage φ.symm.continuous).mem_nhds (by simpa using hqU))
  obtain ⟨L, hLp⟩ := hL _ hpU
  have hUp := hU.mem_nhds hpU
  refine hpZ (H.eventuallyEq_zero_of_level hUp (fun i ↦ (hc i).contDiffAt hUp)
    (fun i ↦ (he i).contDiffAt hUp) (h := fun x ↦ ‖φ x - m‖ ^ 2)
    ((φ.contDiff.sub contDiff_const).norm_sq ℝ).contDiffAt (fun h0 ↦ ?_) (hu.contDiffAt hUp) hLp
    (.of_forall fun x hxp hx ↦ ?_))
  · have hd : HasFDerivAt (fun x : E ↦ ‖φ x - m‖ ^ 2) _ (φ.symm p) :=
      (φ.hasFDerivAt.sub_const m).norm_sq
    have h1 : ⟪p - m, p - m⟫ = 0 := by
      rw [inner_sub_left]
      simpa using congrArg (fun ψ : E →L[ℝ] ℝ ↦ ψ (φ.symm (p - m))) (hd.fderiv.symm.trans h0)
    exact hmp (sub_eq_zero.1 (inner_self_eq_zero.1 h1)).symm
  · have hxZ : x ∈ Z := by
      simpa using hball (φ x) (fun h ↦ hxp (by simp [← h])) (by simpa using hx)
    exact hxZ

/-- **Weak unique continuation for `P u + V u = 0`**, with `P` of Dirac type and a potential `V`
which is locally bounded and otherwise arbitrary. On a connected open set, a `C¹` solution which
vanishes near one point vanishes everywhere. -/
theorem IsCliffordFrameOn.eqOn_zero_of_diracFrameOperator_add_eq_zero_of_eventuallyEq_zero
    (H : IsCliffordFrameOn c e U) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hc : ∀ i, ContDiffOn ℝ 1 (c i) U) (he : ∀ i, ContDiffOn ℝ 1 (e i) U) {V : E → F →L[ℝ] F'}
    (hV : ∀ x ∈ U, ∃ L : ℝ, ∀ᶠ y in 𝓝 x, ‖V y‖ ≤ L) {u : E → F} (hu : ContDiffOn ℝ 1 u U)
    (hsol : ∀ x ∈ U, diracFrameOperator c e u x + V x (u x) = 0) {z : E} (hz : z ∈ U)
    (huz : u =ᶠ[𝓝 z] 0) : EqOn u 0 U := by
  refine H.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hU hUc hc he hu (fun x hx ↦ ?_) hz huz
  obtain ⟨L, hL⟩ := hV x hx
  refine ⟨L, ?_⟩
  filter_upwards [hL, hU.mem_nhds hx] with y hy hyU
  rw [eq_neg_of_add_eq_zero_left (hsol y hyU), norm_neg]
  exact (V y).le_of_opNorm_le hy (u y)

end Global

end TauCeti
