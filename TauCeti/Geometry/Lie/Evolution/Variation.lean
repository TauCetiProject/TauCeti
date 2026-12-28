/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Evolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# The first variation of the right evolution

Let `G` be a real Lie group modelled on a complete space. The right evolution
`E_a t = TauCeti.rightEvolution I G a s t` of a `C¹` curve `a` in the Lie algebra is the solution of
the group equation `g' = dR_g (a t)` with `g s = 1`. This file computes its derivative in the
coefficient `a`. If `a r` is a family of curves, jointly `C¹` in the parameter `r` and the time,
then the velocity of `r ↦ E_(a r) t` is the left translate by `E_(a r) t` of

`∫ u in s..t, Ad (E_(a r) u)⁻¹ (∂_r a r u)`

(`TauCeti.hasMFDerivAt_rightEvolution_param`). For a parameter in a complete normed space this
computes the differential of the smooth map of `TauCeti.contMDiff_rightEvolution_param`
(`TauCeti.mfderiv_rightEvolution_param_apply`), and for the line `a + r b` it is the derivative
in the direction `b` (`TauCeti.hasMFDerivAt_rightEvolution_add_smul`).

The formula follows from two facts.

* **Variation of constants** (`TauCeti.rightEvolution_add`): `E_(a + b) = E_a · E_c` with
  `c u = Ad (E_a u)⁻¹ (b u)`. This reduces the formula to a family which is zero at the parameter
  considered.
* For such a family `d r`, with `d r₀ = 0`, the velocity of `r ↦ E_(d r) t` at `r₀` is the integral
  of `∂_r d r u` (`TauCeti.hasMFDerivAt_rightEvolution_param_of_eq_zero`): in the chart at `1`, the
  velocity of `E_(d r)` differs from `(r - r₀) ∂_r d r₀ u` by `o(r - r₀)`, uniformly in the time `u`
  between `s` and `t`.

## Main results

* `TauCeti.rightEvolution_add`: variation of constants for the group equation.
* `TauCeti.hasMFDerivAt_rightEvolution_param_of_eq_zero`: the first variation at the zero
  coefficient.
* `TauCeti.hasMFDerivAt_rightEvolution_param`: the first variation for a one-parameter family of
  coefficients.
* `TauCeti.mfderiv_rightEvolution_param_apply`: the differential of the right evolution in a
  parameter of its coefficient.
* `TauCeti.hasMFDerivAt_rightEvolution_add_smul`: the derivative of the right evolution at the
  coefficient `a` in the direction `b`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (the group equation in the construction of horizontal lifts).
* J. Milnor, *Remarks on infinite-dimensional Lie groups*, in *Relativity, Groups and Topology II*,
  Les Houches 1983, North-Holland, 1984, §7 (the evolution map of a regular Lie group).
-/

public section

noncomputable section

open Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Calculus

/-- The difference quotients at `r₀` of a jointly `C¹` family of curves vanishing at `r₀` converge
to its partial derivative, locally uniformly in the time. -/
private theorem tendsto_inv_smul_of_contDiff {d : ℝ → ℝ → E} {r₀ u₀ : ℝ} {w : E}
    (hd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ d p.1 p.2) (hd₀ : ∀ u, d r₀ u = 0)
    (hw : HasDerivAt (fun r ↦ d r u₀) w r₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (p.1 - r₀)⁻¹ • d p.1 p.2) (𝓝[{p | p.1 ≠ r₀}] (r₀, u₀)) (𝓝 w) := by
  let D : ℝ × ℝ → E := fun p ↦ d p.1 p.2
  let D' : ℝ × ℝ →L[ℝ] E := fderiv ℝ D (r₀, u₀)
  have hderiv : w = D' (1, 0) := hw.unique
    (hasDerivAt_slice_left (u := D) (hd.differentiable one_ne_zero (r₀, u₀)))
  have hs : HasStrictFDerivAt D D' (r₀, u₀) := hd.hasStrictFDerivAt one_ne_zero
  have hT : Tendsto (fun p : ℝ × ℝ ↦ (p, (r₀, p.2))) (𝓝 (r₀, u₀))
      (𝓝 ((r₀, u₀), (r₀, u₀))) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have ho : (fun p : ℝ × ℝ ↦ d p.1 p.2 - (p.1 - r₀) • w) =o[𝓝 (r₀, u₀)] fun p ↦ p.1 - r₀ := by
    have hsub (p : ℝ × ℝ) : p - (r₀, p.2) = (p.1 - r₀) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    refine ((hs.isLittleO.comp_tendsto hT).congr_left fun p ↦ ?_).trans_le fun p ↦ ?_
    · change D p - D (r₀, p.2) - D' (p - (r₀, p.2)) = _
      rw [hsub, map_smul, ← hderiv, show D (r₀, p.2) = 0 from hd₀ p.2, sub_zero]
    · change ‖p - (r₀, p.2)‖ ≤ _
      simp [hsub, Prod.norm_def]
  have h := (ho.tendsto_inv_smul_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {p | p.1 ≠ r₀}))).add_const w
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [smul_sub, inv_smul_smul₀ (sub_ne_zero.2 hp), sub_add_cancel]

end Calculus

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

section Chart

variable (I G) in
/-- The coordinates in the chart at `1` of the right-invariant field generated by `p.1` at the point
`p.2`. -/
private def chartField (p : E × G) : E :=
  mvfderiv I (extChartAt I (1 : G)) p.2
    (mulRightInvariantVectorField (p.1 : GroupLieAlgebra I G) p.2)

-- This and the next lemma compare vectors of `TangentSpace I _` in the model space `E`.
private theorem chartField_one (w : E) : chartField I G (w, 1) = w :=
  (congrArg (mvfderiv I (extChartAt I (1 : G)) 1)
    (mulRightInvariantVectorField_one (w : GroupLieAlgebra I G))).trans
      (congrArg (fun L : E →L[ℝ] E ↦ L w) (hasMFDerivAt_extChartAt_self (I := I) (1 : G)).mfderiv)

private theorem chartField_smul (r : ℝ) (w : E) (x : G) :
    chartField I G (r • w, x) = r • chartField I G (w, x) :=
  (congrArg (mvfderiv I (extChartAt I (1 : G)) x)
    (congrFun (mulRightInvariantVectorField_smul r (w : GroupLieAlgebra I G)) x)).trans
      (map_smul _ r _)

variable [ContMDiffMul I 2 G] [CompleteSpace E]

/-- The group equation in the chart at `1`. -/
private theorem hasDerivAt_extChartAt_rightEvolution {a : ℝ → E} (ha : ContDiff ℝ 1 a) {s u : ℝ}
    (hu : rightEvolution I G a s u ∈ (chartAt H (1 : G)).source) :
    HasDerivAt (fun u ↦ extChartAt I (1 : G) (rightEvolution I G a s u))
      (chartField I G (a u, rightEvolution I G a s u)) u := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := 2) (by norm_num)
  have : IsManifold I 1 G := IsManifold.of_le (n := 2) (by norm_num)
  exact Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt hu)
    (hasMFDerivAt_rightEvolution fun _ _ ↦ ha.contDiffAt)

variable {d : ℝ → ℝ → E} {r₀ : ℝ} {c : ℝ → E}

/-- The solutions for a family `d` which vanishes at `r₀` are jointly continuous in the parameter
and the time, and constantly `1` at `r₀`. -/
private theorem continuous_rightEvolution_and_eq_one
    (hd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ d p.1 p.2) (hd₀ : ∀ u, d r₀ u = 0) (s : ℝ) :
    (Continuous fun p : ℝ × ℝ ↦ rightEvolution I G (d p.1) s p.2) ∧
      ∀ u, rightEvolution I G (d r₀) s u = 1 := by
  have : ContMDiffMul I ((1 : ℕ∞) + 1) G := ContMDiffMul.of_le (n := 2) (by norm_num)
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := 2) (by norm_num)
  refine ⟨(contMDiff_rightEvolution_param (I := I) (G := G) (n := 1) le_rfl
    (hd.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)), fun u ↦ ?_⟩
  exact (congrArg (fun a : ℝ → E ↦ rightEvolution I G a s u) (funext hd₀ : d r₀ = 0)).trans
    (rightEvolution_zero s u)

/-- For `r` near `r₀`, the solutions stay in the chart at `1` between the times `s` and `t`, and
their velocities there, divided by `r - r₀`, are uniformly close to `c`. -/
private theorem eventually_forall_norm_chartField_sub_lt
    (hd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ d p.1 p.2) (hd₀ : ∀ u, d r₀ u = 0)
    (hc : ∀ u, HasDerivAt (fun r ↦ d r u) (c u) r₀) (hcc : Continuous c) (s t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 r₀, ∀ u ∈ uIcc s t,
      rightEvolution I G (d r) s u ∈ (chartAt H (1 : G)).source ∧
        (r ≠ r₀ → ‖chartField I G ((r - r₀)⁻¹ • d r u, rightEvolution I G (d r) s u) - c u‖ <
          ε) := by
  obtain ⟨hg, hg₀⟩ := continuous_rightEvolution_and_eq_one (I := I) (G := G) hd hd₀ s
  refine isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
  have hgu : Tendsto (fun p : ℝ × ℝ ↦ rightEvolution I G (d p.1) s p.2) (𝓝 (r₀, u)) (𝓝 1) :=
    hg.tendsto' (r₀, u) 1 (hg₀ u)
  have hfu : Tendsto (fun p : ℝ × ℝ ↦
      chartField I G ((p.1 - r₀)⁻¹ • d p.1 p.2, rightEvolution I G (d p.1) s p.2))
      (𝓝[{p | p.1 ≠ r₀}] (r₀, u)) (𝓝 (chartField I G (c u, 1))) :=
    (I.continuousAt_mvfderiv_extChartAt_mulRightInvariantVectorField (c u) (1 : G)).tendsto.comp
      ((tendsto_inv_smul_of_contDiff hd hd₀ (hc u)).prodMk_nhds
        (hgu.mono_left nhdsWithin_le_nhds))
  have hcu : Tendsto (fun p : ℝ × ℝ ↦ c p.2) (𝓝[{p | p.1 ≠ r₀}] (r₀, u)) (𝓝 (c u)) :=
    ((hcc.comp continuous_snd).tendsto (r₀, u)).mono_left nhdsWithin_le_nhds
  have hlim := hfu.sub hcu
  rw [chartField_one, sub_self] at hlim
  have hnear := eventually_nhdsWithin_iff.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hlim).eventually_lt_const hε)
  filter_upwards [hgu.eventually_mem (chart_source_mem_nhds H (1 : G)), hnear] with p hp hpr
  exact ⟨hp, hpr⟩

/-- If between the times `s` and `t` the solution for the coefficient `a` stays in the chart at `1`,
with velocity there `ε`-close to `q c` after division by `q`, then it moves in the chart by
`q ∫ c`, up to an error `|q| ε |t - s|`. -/
private theorem norm_extChartAt_rightEvolution_sub_le {a : ℝ → E} (ha : ContDiff ℝ 1 a)
    (hcc : Continuous c) {s t q ε : ℝ} (hq : q ≠ 0)
    (h : ∀ u ∈ uIcc s t, rightEvolution I G a s u ∈ (chartAt H (1 : G)).source ∧
      ‖chartField I G (q⁻¹ • a u, rightEvolution I G a s u) - c u‖ < ε) :
    ‖extChartAt I (1 : G) (rightEvolution I G a s t) - extChartAt I (1 : G) 1 -
      q • ∫ u in s..t, c u‖ ≤ |q| * ε * |t - s| := by
  let ψ : ℝ → E := fun u ↦
    extChartAt I (1 : G) (rightEvolution I G a s u) - q • ∫ v in s..u, c v
  have hψ : ∀ u ∈ uIcc s t, HasDerivWithinAt ψ
      (chartField I G (a u, rightEvolution I G a s u) - q • c u) (uIcc s t) u := fun u hu ↦
    ((hasDerivAt_extChartAt_rightEvolution ha (h u hu).1).sub
      ((hcc.integral_hasStrictDerivAt s u).hasDerivAt.const_smul q)).hasDerivWithinAt
  have hbound : ∀ u ∈ uIcc s t,
      ‖chartField I G (a u, rightEvolution I G a s u) - q • c u‖ ≤ |q| * ε := by
    intro u hu
    have hfs : chartField I G (a u, rightEvolution I G a s u) =
        q • chartField I G (q⁻¹ • a u, rightEvolution I G a s u) := by
      rw [← chartField_smul, smul_inv_smul₀ hq]
    rw [hfs, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h u hu).2.le (abs_nonneg _)
  have hb := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbound
    left_mem_uIcc right_mem_uIcc
  have hψs : ψ s = extChartAt I (1 : G) 1 := by
    simp only [ψ, intervalIntegral.integral_same, smul_zero, sub_zero, rightEvolution_self]
  rw [hψs, Real.norm_eq_abs] at hb
  rwa [sub_right_comm]

/-- **The first variation at the zero coefficient.** Let `d r` be a family of curves in the Lie
algebra, jointly `C¹` in `r` and the time, with `d r₀ = 0` and `∂_r d r₀ = c`. Then
`r ↦ rightEvolution I G (d r) s t`, whose value at `r₀` is `1`, has there the velocity
`∫ u in s..t, c u`. -/
theorem hasMFDerivAt_rightEvolution_param_of_eq_zero
    (hd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ d p.1 p.2) (hd₀ : ∀ u, d r₀ u = 0)
    (hc : ∀ u, HasDerivAt (fun r ↦ d r u) (c u) r₀) (s t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ rightEvolution I G (d r) s t) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (∫ u in s..t, c u : E)) := by
  obtain ⟨hg, hg₀⟩ := continuous_rightEvolution_and_eq_one (I := I) (G := G) hd hd₀ s
  have hcc : Continuous c := by
    rw [show c = fun u ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ d p.1 p.2) (r₀, u) (1, 0) from
      funext fun u ↦ (hc u).unique (hasDerivAt_slice_left
        (u := fun p : ℝ × ℝ ↦ d p.1 p.2) (hd.differentiable one_ne_zero (r₀, u)))]
    exact ((hd.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hder : HasDerivAt (fun r ↦ extChartAt I (1 : G) (rightEvolution I G (d r) s t))
      (∫ u in s..t, c u) r₀ := by
    refine hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
    have hε' : 0 < ε / (|t - s| + 1) := by positivity
    filter_upwards [eventually_forall_norm_chartField_sub_lt (I := I) (G := G) hd hd₀ hc hcc s t
      hε'] with r hr
    change ‖extChartAt I (1 : G) (rightEvolution I G (d r) s t) -
      extChartAt I (1 : G) (rightEvolution I G (d r₀) s t) - (r - r₀) • ∫ u in s..t, c u‖ ≤
        ε * ‖r - r₀‖
    rcases eq_or_ne r r₀ with h | hne
    · simp [h]
    rw [hg₀ t, Real.norm_eq_abs (r - r₀)]
    have hle : ε / (|t - s| + 1) * |t - s| ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    calc _ ≤ |r - r₀| * (ε / (|t - s| + 1)) * |t - s| :=
          norm_extChartAt_rightEvolution_sub_le (hd.comp (contDiff_const.prodMk contDiff_id)) hcc
            (sub_ne_zero.2 hne) fun u hu ↦ ⟨(hr u hu).1, (hr u hu).2 hne⟩
      _ = |r - r₀| * (ε / (|t - s| + 1) * |t - s|) := mul_assoc _ _ _
      _ ≤ |r - r₀| * ε := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = ε * |r - r₀| := mul_comm _ _
  refine Manifold.hasMFDerivAt_curve_iff.2
    ⟨(hg.comp (continuous_id.prodMk continuous_const)).continuousAt, ?_⟩
  -- The chart in `hasMFDerivAt_curve_iff` is the one at the value of the curve at `r₀`, which is
  -- `1`.
  exact (congrArg (fun x : G ↦ HasDerivAt (extChartAt I x ∘ fun r ↦ rightEvolution I G (d r) s t)
    (∫ u in s..t, c u) r₀) (hg₀ t)).mpr hder

end Chart

variable [LieGroup I ∞ G] [CompleteSpace E]

/-- For a `C¹` coefficient `a`, moving a `C¹` family of Lie algebra elements by `Ad (g u)⁻¹`, for
the right evolution `g` of `a` at the times `u = τ x`, gives a `C¹` family. -/
theorem contDiff_adjointContinuousLinearMap_rightEvolution_inv_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ → E} (ha : ContDiff ℝ 1 a) (s : ℝ) {τ : F → ℝ}
    (hτ : ContDiff ℝ 1 τ) {b : F → E} (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (fun x ↦ show E from
      Lie.adjointContinuousLinearMap (I := I) (rightEvolution I G a s (τ x))⁻¹ (b x)) := by
  have : ContMDiffMul I ((1 : ℕ∞) + 1) G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have : LieGroup I 1 G := LieGroup.of_le (n := ∞) (by simp)
  have hg : ContMDiff 𝓘(ℝ, ℝ) I 1 (rightEvolution I G a s) :=
    (contMDiff_rightEvolution le_rfl ha).comp (contMDiff_const.prodMk contMDiff_id)
  have hAd : ContDiff ℝ 1 fun u : ℝ ↦ (show E →L[ℝ] E from
      Lie.adjointContinuousLinearMap (I := I) (rightEvolution I G a s u)⁻¹) :=
    (((Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).of_le (by simp)).comp
      hg.inv).contDiff
  exact (hAd.comp hτ).clm_apply hb

/-- **Variation of constants for the group equation.** The right evolution of a sum `a + b` is the
right evolution `g` of `a` times the right evolution of the curve `u ↦ Ad (g u)⁻¹ (b u)`. -/
theorem rightEvolution_add {a b : ℝ → E} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (s t : ℝ) :
    rightEvolution I G (a + b) s t = rightEvolution I G a s t * rightEvolution I G
      (fun u ↦ Lie.adjointContinuousLinearMap (I := I) (rightEvolution I G a s u)⁻¹ (b u)) s t := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have : ContMDiffMul I 2 G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  let c : ℝ → E := fun u ↦
    Lie.adjointContinuousLinearMap (I := I) (rightEvolution I G a s u)⁻¹ (b u)
  have hc : ContDiff ℝ 1 c :=
    contDiff_adjointContinuousLinearMap_rightEvolution_inv_apply ha s contDiff_id hb
  let γ : ℝ → G := fun u ↦ (rightEvolution I G a s u)⁻¹ * rightEvolution I G (a + b) s u
  have hγ (u : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulRightInvariantVectorField (I := I) (c u) (γ u))) :=
    -- The two coefficients differ by `(a + b) u - a u = b u`.
    ((hasMFDerivAt_rightEvolution fun _ _ ↦
      ha.contDiffAt).inv_mul_of_hasMFDerivAt_mulRightInvariantVectorField
        (hasMFDerivAt_rightEvolution fun _ _ ↦ (ha.add hb).contDiffAt)).congr_mfderiv
        (congrArg (fun w : E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (mulRightInvariantVectorField (I := I)
          (Lie.adjointContinuousLinearMap (I := I) (rightEvolution I G a s u)⁻¹ w) (γ u)))
          (add_sub_cancel_left (a u) (b u)))
  have h : γ t = rightEvolution I G c s t * γ s :=
    eq_rightEvolution_mul_of_hasMFDerivAt (b₁ := min s t - 1) (b₂ := max s t + 1)
      (fun _ _ ↦ hc.contDiffAt) (fun u _ ↦ hγ u)
      ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
      ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  have hγs : γ s = 1 := by simp [γ]
  rw [hγs, mul_one] at h
  exact inv_mul_eq_iff_eq_mul.1 h

omit [CompleteSpace E] in
/-- If a curve in `G` has at `r₀` the value `1` and the velocity `w`, then its left translate by `k`
has the velocity `mulInvariantVectorField w k`. -/
private theorem hasMFDerivAt_const_mul_of_eq_one {γ : ℝ → G} {r₀ : ℝ} (hγ : γ r₀ = 1) {w : E}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ r₀ ((1 : ℝ →L[ℝ] ℝ).smulRight w)) (k : G) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ k * γ r) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (w : GroupLieAlgebra I G) k)) := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have hleft (x : G) (hx : x = 1) : (show E from mfderiv I I (k * ·) x w) =
      mulInvariantVectorField (I := I) (w : GroupLieAlgebra I G) k := by
    subst hx
    exact (GroupLieAlgebra.mulInvariantVectorField_apply _ _).symm
  refine ((mdifferentiableAt_mul_left (I := I) (a := k) (b := γ r₀)).hasMFDerivAt.comp r₀
    h).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  -- Both sides are values at `1 : ℝ` of maps into `TangentSpace I _`, read in `E`.
  exact (congrArg (fun w : E ↦ (show E from mfderiv I I (k * ·) (γ r₀) w)) (one_smul ℝ w)).trans
    ((hleft _ hγ).trans (one_smul ℝ (_ : E)).symm)

/-- **The first variation of the right evolution.** Let `a r` be a family of curves in the Lie
algebra, jointly `C¹` in the parameter `r` and the time, with `a r₀ = a₀` and `∂_r a r₀ = c`, and
let `g u = rightEvolution I G a₀ s u`. Then `r ↦ rightEvolution I G (a r) s t` has at `r₀` the
velocity obtained from `∫ u in s..t, Ad (g u)⁻¹ (c u)` by left translation by `g t`. -/
theorem hasMFDerivAt_rightEvolution_param {a : ℝ → ℝ → E} {a₀ c : ℝ → E} {r₀ : ℝ}
    (ha : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ a p.1 p.2) (ha₀ : a r₀ = a₀)
    (hc : ∀ u, HasDerivAt (fun r ↦ a r u) (c u) r₀) (s t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ rightEvolution I G (a r) s t) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := I)
        (∫ u in s..t, Lie.adjointContinuousLinearMap (I := I)
          (rightEvolution I G a₀ s u)⁻¹ (c u) : E) (rightEvolution I G a₀ s t))) := by
  subst ha₀
  have : ContMDiffMul I 2 G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  let g : ℝ → G := rightEvolution I G (a r₀) s
  have har (r : ℝ) : ContDiff ℝ 1 (a r) := ha.comp (contDiff_const.prodMk contDiff_id)
  -- By variation of constants, the solution for `a r` is `g` times the solution for `d r`.
  let d : ℝ → ℝ → E := fun r u ↦
    Lie.adjointContinuousLinearMap (I := I) (g u)⁻¹ (a r u - a r₀ u : E)
  have hd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ d p.1 p.2 :=
    contDiff_adjointContinuousLinearMap_rightEvolution_inv_apply (har r₀) s contDiff_snd
      (ha.sub ((har r₀).comp contDiff_snd))
  have hd₀ (u : ℝ) : d r₀ u = 0 :=
    (congrArg (fun w : E ↦ (show E from Lie.adjointContinuousLinearMap (I := I) (g u)⁻¹ w))
      (sub_self (a r₀ u))).trans (map_zero (Lie.adjointContinuousLinearMap (I := I) (g u)⁻¹))
  have hprod (r : ℝ) : rightEvolution I G (a r) s t = g t * rightEvolution I G (d r) s t :=
    (congrArg (fun b : ℝ → E ↦ rightEvolution I G b s t) (add_sub_cancel (a r₀) (a r))).symm.trans
      (rightEvolution_add (har r₀) ((har r).sub (har r₀)) s t)
  have hdc (u : ℝ) : HasDerivAt (fun r ↦ d r u)
      (show E from Lie.adjointContinuousLinearMap (I := I) (g u)⁻¹ (c u)) r₀ := by
    let L : E →L[ℝ] E := Lie.adjointContinuousLinearMap (I := I) (g u)⁻¹
    exact L.hasFDerivAt.comp_hasDerivAt r₀ ((hc u).sub_const (a r₀ u))
  exact (hasMFDerivAt_const_mul_of_eq_one (γ := fun r ↦ rightEvolution I G (d r) s t)
    ((continuous_rightEvolution_and_eq_one hd hd₀ s).2 t)
    (hasMFDerivAt_rightEvolution_param_of_eq_zero hd hd₀ hdc s t) (g t)).congr_of_eventuallyEq_abuse
      (.of_forall hprod)

/-- **The derivative of the right evolution in its coefficient.** For `C¹` curves `a` and `b` in the
Lie algebra and `g u = rightEvolution I G a s u`, the curve
`r ↦ rightEvolution I G (a + r • b) s t` has at `r = 0` the velocity obtained from
`∫ u in s..t, Ad (g u)⁻¹ (b u)` by left translation by `g t`. -/
theorem hasMFDerivAt_rightEvolution_add_smul {a b : ℝ → E} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (s t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r : ℝ ↦ rightEvolution I G (a + r • b) s t) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := I)
        (∫ u in s..t, Lie.adjointContinuousLinearMap (I := I)
          (rightEvolution I G a s u)⁻¹ (b u) : E) (rightEvolution I G a s t))) :=
  hasMFDerivAt_rightEvolution_param (a := fun r : ℝ ↦ a + r • b)
    ((ha.comp contDiff_snd).add (contDiff_fst.smul (hb.comp contDiff_snd)))
    (by rw [zero_smul, add_zero])
    (fun u ↦ (((hasDerivAt_id' (0 : ℝ)).smul_const (b u)).const_add (a u)).congr_deriv
      (one_smul ℝ (b u))) s t

/-- **The differential of the right evolution in a parameter of its coefficient.** Let `a x` be a
family of curves in the Lie algebra, jointly `C¹` in the point `x` of a complete normed space and
the time, and let `g u = rightEvolution I G (a x₀) s u`. The differential at `x₀` of
`x ↦ rightEvolution I G (a x) s t` sends `v` to the left translate by `g t` of
`∫ u in s..t, Ad (g u)⁻¹ (∂_v a x₀ u)`. -/
theorem mfderiv_rightEvolution_param_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a : F → ℝ → E} (ha : ContDiff ℝ 1 fun p : F × ℝ ↦ a p.1 p.2) (x₀ v : F)
    (s t : ℝ) :
    mfderiv 𝓘(ℝ, F) I (fun x ↦ rightEvolution I G (a x) s t) x₀ v =
      mulInvariantVectorField (I := I)
        (∫ u in s..t, Lie.adjointContinuousLinearMap (I := I) (rightEvolution I G (a x₀) s u)⁻¹
          (fderiv ℝ (fun x ↦ a x u) x₀ v : E) : E) (rightEvolution I G (a x₀) s t) := by
  have : ContMDiffMul I ((1 : ℕ∞) + 1) G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have hΦ : MDifferentiable 𝓘(ℝ, F) I (fun x ↦ rightEvolution I G (a x) s t) :=
    ((contMDiff_rightEvolution_param (I := I) (G := G) (n := 1) le_rfl
      (ha.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))).comp
        (contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const))).mdifferentiable one_ne_zero
  have hx₀ : x₀ + (0 : ℝ) • v = x₀ := by rw [zero_smul, add_zero]
  -- Restrict to the line `r ↦ x₀ + r v`.
  have hline := hasMFDerivAt_rightEvolution_param (I := I) (G := G)
    (a := fun r : ℝ ↦ a (x₀ + r • v))
    (ha.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd))
    (congrArg a hx₀) (fun u ↦ ((ha.comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero x₀).hasFDerivAt.hasDerivAt_add_smul_zero v) s t
  -- Evaluate both derivatives of the restriction to the line at `1`, reading them in `E`.
  exact (congrArg (fun x ↦ (show E from
      mfderiv 𝓘(ℝ, F) I (fun x ↦ rightEvolution I G (a x) s t) x v)) hx₀).symm.trans
    ((hΦ (x₀ + (0 : ℝ) • v)).mfderiv_comp_add_smul_apply_one.symm.trans
      ((congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hline.mfderiv).trans (one_smul ℝ (_ : E))))

end TauCeti
