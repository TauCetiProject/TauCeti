/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Geometry.Manifold.Lipschitz.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Topology.Connected.Clopen

/-!
# Uniqueness of integral curves on intervals with endpoints

On a Hausdorff manifold, integral curves on a preconnected real parameter set agree everywhere
if they agree once and the vector field is locally Lipschitz along the first curve, including when
the initial time is an endpoint (`IsMIntegralCurveOn.eqOn_of_isPreconnected_of_contMDiffHolderAt`).
Local Lipschitz continuity of the field is that of the section `x ↦ (x, v x)` of the tangent
bundle, `TauCeti.ContMDiffHolderAt` of order `0` and exponent `1`, which does not depend on the
charts. A field that is C¹ along the curve is locally Lipschitz there
(`IsMIntegralCurveOn.eqOn_of_isPreconnected`). The local comparison uses one-sided derivatives
and Grönwall's inequality in a fixed chart. It does not require an extension of either curve
beyond its parameter set, nor regularity of the vector field away from the first curve.

If the field vanishes at one point and is C¹ there, a curve passing through that point
is constant, even without a Hausdorff assumption (`IsMIntegralCurveOn.apply_eq_of_eq_zero`
and `IsMIntegralCurve.apply_eq_of_eq_zero`). If the field vanishes along the whole curve, no
regularity of the field is needed (`IsMIntegralCurve.apply_eq_of_forall_eq_zero`). A map whose
differential annihilates the field along the curve sends it to an integral curve of the zero
field, so the map is constant along the curve on any preconnected time set
(`IsMIntegralCurveOn.apply_eq_of_mfderiv_apply_eq_zero`).

A continuous curve on a preconnected set of times that has zero velocity whenever it lies
in an open set `U` must be constant if it meets `U`
(`IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero`). Thus a chord of time-dependent fields
vanishing on `U` avoids `U` if the two endpoint sets have no common point in `U`
(`IsOpen.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero`). These results also allow
non-Hausdorff manifolds.

For the general uniqueness results assume the manifold is Hausdorff.
The curves may meet the boundary of the manifold. In a chart the coordinate field is Lipschitz
on a neighbourhood relative to the range of the model (for a C¹ field because that range is
convex), and the chart coordinates of both curves stay in the range. Thus uniqueness
holds at boundary points, where Mathlib's `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff` asks for
interior points. In particular two forward integral curves starting at the same boundary
point agree, which is what is needed to glue local flows of an inward-pointing vector field.

This extends the open-interval uniqueness API to closed and half-open intervals. In
particular it applies to velocity lifts of geodesic segments.

Running two curves backwards from a common endpoint only needs C¹ regularity on the first
curve over the time traversed, excluding the left endpoint. Continuity gives equality there
(`IsMIntegralCurveOn.apply_sub_min_eq_of_apply_eq`). Thus forward integral curves starting on
the boundary and immediately entering the interior meet only at equal times and from the same
start (`IsMIntegralCurveOn.eq_and_apply_zero_eq_of_apply_eq`).

Comparing two restrictions of one curve separates its open initial arc from its closed tail
in a chart when the curve has no early return. The field need only be C¹ along the open arc
(`IsMIntegralCurveOn.exists_isOpen_image_symm_subset_sdiff`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 9.
* Mathlib's `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff` supplies the local-coordinate and
  connectedness proof architecture. Mathlib's closed-interval comparisons supply the fixed-chart
  result, and `TauCeti.contMDiffHolderAt_zero_one_iff` the Lipschitz bound within the range of
  the model, which for a C¹ field comes from `ContMDiffAt.contMDiffHolderAt_one`.
-/

public noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Topology NNReal

namespace IsMIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {γ δ : ℝ → M}
  {s : Set ℝ} {a b t₀ : ℝ}

/-- Integral curves in a common chart, with a Lipschitz coordinate vector field, agree on a
closed interval if they agree at one parameter. No manifold boundary assumption is needed. -/
theorem eqOn_Icc_of_lipschitzOnWith_extChartAt {x : M} {z : Set E} {K : ℝ≥0}
    (hγ : IsMIntegralCurveOn γ v (Icc a b))
    (hδ : IsMIntegralCurveOn δ v (Icc a b))
    (hγsrc : ∀ t ∈ Icc a b, γ t ∈ (extChartAt I x).source)
    (hδsrc : ∀ t ∈ Icc a b, δ t ∈ (extChartAt I x).source)
    (hγz : ∀ t ∈ Icc a b, extChartAt I x (γ t) ∈ z)
    (hδz : ∀ t ∈ Icc a b, extChartAt I x (δ t) ∈ z)
    (hv : LipschitzOnWith K (fun y ↦ tangentCoordChange I ((extChartAt I x).symm y)
      x ((extChartAt I x).symm y) (v ((extChartAt I x).symm y))) z)
    (ht : t₀ ∈ Icc a b) (heq : γ t₀ = δ t₀) : EqOn γ δ (Icc a b) := by
  let φ := extChartAt I x
  let w : E → E := fun y ↦ tangentCoordChange I (φ.symm y) x (φ.symm y) (v (φ.symm y))
  have hd {c : ℝ → M} (hc : IsMIntegralCurveOn c v (Icc a b))
      (hcs : ∀ t ∈ Icc a b, c t ∈ φ.source) (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (φ ∘ c) (w (φ (c r))) (Icc a b) r := by
    dsimp only [w]
    rw [φ.left_inv (hcs r hr)]
    exact (hc r hr).hasDerivWithinAt_extChartAt_comp (hcs r hr)
  have hcoord : EqOn (φ ∘ γ) (φ ∘ δ) (Icc a b) := by
    intro r hr
    rcases le_total t₀ r with htr | hrt
    · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht.1
      exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hv)
        (fun u hu ↦ (hd hγ hγsrc u (hsub hu)).continuousWithinAt.mono hsub)
        (fun u hu ↦ (hd hγ hγsrc u ⟨ht.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans hu.1, hu.2⟩))
        (fun u hu ↦ hγz u ⟨ht.1.trans hu.1, hu.2.le⟩)
        (fun u hu ↦ (hd hδ hδsrc u (hsub hu)).continuousWithinAt.mono hsub)
        (fun u hu ↦ (hd hδ hδsrc u ⟨ht.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans hu.1, hu.2⟩))
        (fun u hu ↦ hδz u ⟨ht.1.trans hu.1, hu.2.le⟩) (congrArg φ heq) ⟨htr, hr.2⟩
    · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht.2
      exact ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hv)
        (fun u hu ↦ (hd hγ hγsrc u (hsub hu)).continuousWithinAt.mono hsub)
        (fun u hu ↦ (hd hγ hγsrc u ⟨hu.1.le, hu.2.trans ht.2⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ⟨hu.1, hu.2.trans ht.2⟩))
        (fun u hu ↦ hγz u ⟨hu.1.le, hu.2.trans ht.2⟩)
        (fun u hu ↦ (hd hδ hδsrc u (hsub hu)).continuousWithinAt.mono hsub)
        (fun u hu ↦ (hd hδ hδsrc u ⟨hu.1.le, hu.2.trans ht.2⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ⟨hu.1, hu.2.trans ht.2⟩))
        (fun u hu ↦ hδz u ⟨hu.1.le, hu.2.trans ht.2⟩) (congrArg φ heq) ⟨hr.1, hrt⟩
  exact fun r hr ↦ φ.injOn (hγsrc r hr) (hδsrc r hr) (hcoord hr)

/-- Two integral curves that agree at a parameter agree near it within a preconnected
parameter set, as soon as the vector field is locally Lipschitz at their common value. That value
may lie on the boundary of the manifold: uniqueness, unlike existence, needs no interior
assumption. -/
theorem eventuallyEq_of_isPreconnected_of_contMDiffHolderAt
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ v s)
    (hs : IsPreconnected s) (ht : t₀ ∈ s)
    (hv : TauCeti.ContMDiffHolderAt I I.tangent 0 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (heq : γ t₀ = δ t₀) : γ =ᶠ[𝓝[s] t₀] δ := by
  let φ := extChartAt I (γ t₀)
  -- The coordinate field is the fibre component of the chart representative of the section, so it
  -- is Lipschitz on a neighbourhood of the common value relative to the range of the model.
  obtain ⟨-, K, z, hz, hK⟩ := TauCeti.contMDiffHolderAt_zero_one_iff.mp hv
  have hlip : LipschitzOnWith (1 * K) (fun y ↦ tangentCoordChange I (φ.symm y) (γ t₀) (φ.symm y)
      (v (φ.symm y))) z :=
    LipschitzOnWith.congr (LipschitzWith.prod_snd.comp_lipschitzOnWith hK) fun y _ ↦ by
      rw [Function.comp_apply, writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
        extChartAt_coe, Function.comp_apply, TangentBundle.chartAt]
      exact (TangentBundle.trivializationAt_snd_eq_tangentCoordChange _).symm
  -- Chart coordinates of a curve through the common value stay in the range of the model, so
  -- they eventually lie in `z`.
  have hnear {c : ℝ → M} (hc : IsMIntegralCurveOn c v s) (hc₀ : c t₀ = γ t₀) :
      ∀ᶠ r in 𝓝[s] t₀, c r ∈ φ.source ∧ φ (c r) ∈ z := by
    have hcont : Tendsto c (𝓝[s] t₀) (𝓝 (γ t₀)) := hc₀ ▸ (hc.continuousWithinAt ht).tendsto
    have hsrc : ∀ᶠ r in 𝓝[s] t₀, c r ∈ φ.source := hcont (extChartAt_source_mem_nhds _)
    have hφc : Tendsto (φ ∘ c) (𝓝[s] t₀) (𝓝[range I] (φ (γ t₀))) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_extChartAt (γ t₀)).tendsto.comp hcont,
        hsrc.mono fun r hr ↦ extChartAt_target_subset_range _ (φ.map_source hr)⟩
    exact hsrc.and (hφc hz)
  obtain ⟨ε, hε, hgood⟩ := Metric.mem_nhdsWithin_iff.mp ((hnear hγ rfl).and (hnear hδ heq.symm))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hε), self_mem_nhdsWithin]
    with t htε hts
  -- On the interval between `t₀` and `t` both curves stay where the Lipschitz bound applies.
  have hsub : uIcc t₀ t ⊆ Metric.ball t₀ ε ∩ s :=
    ((convex_ball t₀ ε).ordConnected.inter hs.ordConnected).uIcc_subset
      ⟨Metric.mem_ball_self hε, ht⟩ ⟨htε, hts⟩
  have hsubs : uIcc t₀ t ⊆ s := fun r hr ↦ (hsub hr).2
  exact (hγ.mono hsubs).eqOn_Icc_of_lipschitzOnWith_extChartAt (hδ.mono hsubs)
    (fun r hr ↦ (hgood (hsub hr)).1.1) (fun r hr ↦ (hgood (hsub hr)).2.1)
    (fun r hr ↦ (hgood (hsub hr)).1.2) (fun r hr ↦ (hgood (hsub hr)).2.2) hlip
    left_mem_uIcc heq right_mem_uIcc

/-- Two integral curves that agree at a parameter agree near it within a preconnected
parameter set, as soon as the vector field is C¹ at their common value. That value may lie on
the boundary of the manifold: uniqueness, unlike existence, needs no interior assumption. -/
theorem eventuallyEq_of_isPreconnected
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ v s)
    (hs : IsPreconnected s) (ht : t₀ ∈ s)
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (heq : γ t₀ = δ t₀) : γ =ᶠ[𝓝[s] t₀] δ :=
  hγ.eventuallyEq_of_isPreconnected_of_contMDiffHolderAt hδ hs ht
    (ContMDiffAt.contMDiffHolderAt_one (k := 0) (by simpa using hv)) heq

/-- An integral curve through a zero of the field is constant on any preconnected set of
times, including its endpoints. The field need only be C¹ at the zero. -/
theorem apply_eq_of_eq_zero (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s)
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) (h : v (γ t₀) = 0)
    {t : ℝ} (ht : t ∈ s) : γ t = γ t₀ := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have : T1Space M := I.t1Space M
  -- Restrict to the parameter set so that the local comparison includes endpoints.
  refine isPreconnected_univ.eqOn_const_of_eventually_eq
    (f := fun u : s ↦ γ u) (mem_univ ⟨t₀, ht₀⟩)
    (fun _ _ ↦ hγ.continuousOn.domRestrict.continuousAt) ?_ (mem_univ ⟨t, ht⟩)
  intro u _ hu
  have he := ((isMIntegralCurve_const h).isMIntegralCurveOn s).eventuallyEq_of_isPreconnected
    hγ hs u.property hv hu.symm
  rw [nhds_subtype_eq_comap_nhdsWithin]
  exact Filter.preimage_mem_comap he.symm

/-- A global integral curve through a zero of the field is constant if the field is C¹
at that zero. -/
theorem _root_.IsMIntegralCurve.apply_eq_of_eq_zero
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (hγ : IsMIntegralCurve γ v) (h : v (γ t₀) = 0) (t : ℝ) : γ t = γ t₀ :=
  (hγ.isMIntegralCurveOn univ).apply_eq_of_eq_zero isPreconnected_univ (mem_univ t₀)
    hv h (mem_univ t)

/-- **An integral curve along which the field vanishes is constant.** If `v (γ t) = 0` for every
`t`, then the integral curve `γ` of `v` has zero derivative everywhere, so it is constant. -/
theorem _root_.IsMIntegralCurve.apply_eq_of_forall_eq_zero (hγ : IsMIntegralCurve γ v)
    (hv : ∀ t, v (γ t) = 0) (s t : ℝ) : γ t = γ s :=
  ((TauCeti.isMIntegralCurve_congr_vectorField (w := 0) hv).mp hγ).apply_eq_of_eq_zero
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) _) (t₀ := s) rfl t

omit [IsManifold I 1 M] in
/-- **Constancy of a manifold-valued map along an integral curve.** If `g : M → N` is
differentiable along an integral curve `γ` of `v` on a preconnected set of times `s` and
`dg(v) = 0` along `γ` on `s`, then the curve stays in one fibre of `g`, including at endpoints. -/
theorem apply_eq_of_mfderiv_apply_eq_zero {F H' N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {g : M → N} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (hg : ∀ t ∈ s, MDifferentiableAt I J g (γ t))
    (hvg : ∀ t ∈ s, mfderiv I J g (γ t) (v (γ t)) = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g (γ t) = g (γ t₀) :=
  (hγ.map_of_mfderiv_eq (f := g) (W := 0) hg hvg).apply_eq_of_eq_zero hs ht₀
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace J) _) rfl ht

/-- **A curve is constant while its velocity vanishes in an open set.** Let `γ` be continuous on
a preconnected real parameter set `s`, and let `U` be an open subset of `M`. Suppose that at every
time of `s` at which `γ` lies in `U`, its velocity within `s` is zero. If `γ` lies in `U` at some
time `t₀ ∈ s`, then `γ` stays at `γ t₀` throughout `s`. The times may be endpoints of `s`, and
the curve may meet the boundary of `M`. -/
theorem _root_.IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero
    {s : Set ℝ} {U : Set M} {t₀ t : ℝ} (hs : IsPreconnected s) (hU : IsOpen U)
    (hγc : ContinuousOn γ s) (hγ : ∀ t ∈ s, γ t ∈ U → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t 0)
    (ht₀ : t₀ ∈ s) (hU₀ : γ t₀ ∈ U) (ht : t ∈ s) : γ t = γ t₀ := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have : T1Space M := I.t1Space M
  refine isPreconnected_univ.eqOn_const_of_eventually_eq
    (f := fun u : s ↦ γ u) (mem_univ ⟨t₀, ht₀⟩)
    (fun _ _ ↦ hγc.domRestrict.continuousAt) ?_ (mem_univ ⟨t, ht⟩)
  intro u _ hu
  -- Near any return to `γ t₀`, the curve stays in `U` and follows the zero vector field.
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγc u u.property).preimage_mem_nhdsWithin (hU.mem_nhds (hu ▸ hU₀)))
  have hs' := ((convex_ball (u : ℝ) ε).ordConnected.inter hs.ordConnected).isPreconnected
  have hγ' : IsMIntegralCurveOn γ (fun x ↦ (0 : TangentSpace I x)) (Metric.ball (u : ℝ) ε ∩ s) :=
    fun v hv ↦ by
      rw [ContinuousLinearMap.smulRight_zero]
      exact (hγ v hv.2 (hεU hv)).mono inter_subset_right
  filter_upwards [(continuous_subtypeVal.tendsto u) (Metric.ball_mem_nhds (u : ℝ) hε)] with v hv
  exact (hγ'.apply_eq_of_eq_zero hs' ⟨Metric.mem_ball_self hε, u.property⟩
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) _) rfl ⟨hv, v.property⟩).trans hu

/-- **A chord avoids an open set in which its vector fields vanish.** Let `X_t` be time-dependent
vector fields vanishing on an open set `U`, and let `γ` be a curve with `γ'(t) = X_t(γ(t))` for
`t ∈ [a, b]`, velocities taken within `[a, b]`. If `γ` starts in `L₀`, ends in `L₁`, and `L₀` and
`L₁` have no common point in `U`, then `γ` never meets `U`: on entering `U` it would stop, so it
would stay at one point of `U` common to `L₀` and `L₁`. -/
theorem _root_.IsOpen.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero
    {U L₀ L₁ : Set M} {X : ℝ → (x : M) → TangentSpace I x} {a b t : ℝ} (hU : IsOpen U)
    (hL : ∀ x ∈ L₀, x ∈ L₁ → x ∉ U) (hX : ∀ t ∈ Icc a b, ∀ x ∈ U, X t x = 0)
    (hγ : ∀ t ∈ Icc a b,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))))
    (ha : γ a ∈ L₀) (hb : γ b ∈ L₁) (ht : t ∈ Icc a b) : γ t ∉ U := by
  intro htU
  have hab : a ≤ b := ht.1.trans ht.2
  -- In `U` the curve has velocity `0`, so it stays at `γ t`.
  have hconst (t' : ℝ) (ht' : t' ∈ Icc a b) : γ t' = γ t :=
    isPreconnected_Icc.apply_eq_of_hasMFDerivWithinAt_zero hU
      (fun t' ht' ↦ (hγ t' ht').continuousWithinAt)
      (fun t' ht' hU' ↦ by
        have := hγ t' ht'
        rwa [hX t' ht' _ hU', ContinuousLinearMap.smulRight_zero] at this)
      ht htU ht'
  exact hL _ (hconst a (left_mem_Icc.2 hab) ▸ ha) (hconst b (right_mem_Icc.2 hab) ▸ hb) htU

/-- On a Hausdorff manifold, integral curves of a vector field on a preconnected real parameter
set are determined by their value at any one parameter, including an endpoint, provided the field
is locally Lipschitz at each point of the first curve. The curves may meet the boundary of the
manifold. -/
theorem eqOn_of_isPreconnected_of_contMDiffHolderAt [T2Space M]
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ v s)
    (hs : IsPreconnected s) (ht : t₀ ∈ s)
    (hv : ∀ t ∈ s,
      TauCeti.ContMDiffHolderAt I I.tangent 0 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (heq : γ t₀ = δ t₀) : EqOn γ δ s := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hcγ : Continuous (fun t : s ↦ γ t) := hγ.continuousOn.domRestrict
  have hcδ : Continuous (fun t : s ↦ δ t) := hδ.continuousOn.domRestrict
  have hopen : IsOpen {t : s | γ t = δ t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht'
    have he := hγ.eventuallyEq_of_isPreconnected_of_contMDiffHolderAt hδ hs t.property
      (hv t t.property) ht'
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.preimage_mem_comap he
  have hall := IsClopen.eq_univ (s := {t : s | γ t = δ t})
    ⟨isClosed_eq hcγ hcδ, hopen⟩ ⟨⟨t₀, ht⟩, heq⟩
  intro t ht'
  exact Set.eq_univ_iff_forall.mp hall ⟨t, ht'⟩

/-- On a Hausdorff manifold, integral curves of a vector field on a preconnected real parameter
set are determined by their value at any one parameter, including an endpoint, provided the field
is C¹ at each point of the first curve. The curves may meet the boundary of the manifold. -/
theorem eqOn_of_isPreconnected [T2Space M]
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ v s)
    (hs : IsPreconnected s) (ht : t₀ ∈ s)
    (hv : ∀ t ∈ s, CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (heq : γ t₀ = δ t₀) : EqOn γ δ s :=
  hγ.eqOn_of_isPreconnected_of_contMDiffHolderAt hδ hs ht
    (fun t ht ↦ ContMDiffAt.contMDiffHolderAt_one (k := 0) (by simpa using hv t ht)) heq

/-- Integral curves on `[0, a]` and `[0, b]` with a common end point `γ a = δ b` agree after
running back for the same time `min a b`. The field need only be C¹ along the first curve
over `(a - min a b, a]`. -/
theorem apply_sub_min_eq_of_apply_eq [T2Space M]
    (hγ : IsMIntegralCurveOn γ v (Icc 0 a)) (hδ : IsMIntegralCurveOn δ v (Icc 0 b))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ t ∈ Ioc (a - min a b) a, CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (h : γ a = δ b) : γ (a - min a b) = δ (b - min a b) := by
  -- Shift both curves so that they are defined on `[0, min a b]` and meet at its right end.
  rcases (le_min ha hb).eq_or_lt with hm | hm
  · simpa only [← hm, sub_zero] using h
  have hγ' : IsMIntegralCurveOn (γ ∘ (· + (a - min a b))) v (Icc 0 (min a b)) :=
    (hγ.comp_add _).mono fun t ht ↦ ⟨by linarith [ht.1, min_le_left a b], by linarith [ht.2]⟩
  have hδ' : IsMIntegralCurveOn (δ ∘ (· + (b - min a b))) v (Icc 0 (min a b)) :=
    (hδ.comp_add _).mono fun t ht ↦ ⟨by linarith [ht.1, min_le_right a b], by linarith [ht.2]⟩
  -- Apply uniqueness away from zero and then extend the equality by continuity.
  have heq := (hγ'.mono Ioc_subset_Icc_self).eqOn_of_isPreconnected
    (hδ'.mono Ioc_subset_Icc_self) isPreconnected_Ioc (right_mem_Ioc.mpr hm)
    (fun t ht ↦ hv _ ⟨lt_add_of_pos_left _ ht.1, by linarith [ht.2]⟩)
    (by simpa only [comp_apply, add_sub_cancel] using h)
  have hzero := heq.of_subset_closure hγ'.continuousOn hδ'.continuousOn Ioc_subset_Icc_self
    (closure_Ioc hm.ne).ge (left_mem_Icc.mpr hm.le)
  simpa only [comp_apply, zero_add] using hzero

/-- **Forward integral curves from the boundary meet only at equal times and from the same
start.** Let `γ` and `δ` be integral curves of `v` on `[0, a]` and `[0, b]`, with `a, b ≥ 0`,
starting on the boundary of `M` and lying in its interior at every positive time. If `γ a = δ b`,
then `a = b` and the two curves start at the same point, provided the field is C¹ along the first
curve over `(a - min a b, a]`. -/
theorem eq_and_apply_zero_eq_of_apply_eq [T2Space M]
    (hγ : IsMIntegralCurveOn γ v (Icc 0 a)) (hδ : IsMIntegralCurveOn δ v (Icc 0 b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : γ 0 ∈ I.boundary M) (hδ0 : δ 0 ∈ I.boundary M)
    (hγi : ∀ t ∈ Ioc 0 a, γ t ∈ I.interior M) (hδi : ∀ t ∈ Ioc 0 b, δ t ∈ I.interior M)
    (hv : ∀ t ∈ Ioc (a - min a b) a, CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (h : γ a = δ b) : a = b ∧ γ 0 = δ 0 := by
  -- Running back for the time `min a b` reaches the starting point of the shorter curve, on the
  -- boundary, and a point of the longer curve, in the interior unless the times agree.
  have key := apply_sub_min_eq_of_apply_eq hγ hδ ha hb hv h
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [min_eq_left hab.le, sub_self] at key
    exact absurd key (I.disjoint_interior_boundary.ne_of_mem
      (hδi _ ⟨sub_pos.2 hab, sub_le_self _ ha⟩) hγ0).symm
  · simpa using key
  · rw [min_eq_right hba.le, sub_self] at key
    exact absurd key (I.disjoint_interior_boundary.ne_of_mem
      (hγi _ ⟨sub_pos.2 hba, sub_le_self _ hb⟩) hδ0)

/-- **A chart neighbourhood avoiding the rest of a trajectory.** On a Hausdorff manifold, suppose
an integral curve `γ` on `[0, T]` does not return to its initial point in `(0, T)`. Let `z`
parametrize the curve in a chart `φ` on `(0, σ)`, over the interior of `N`. If the field is `C¹` at
those points of the curve, the chart segment has an open neighbourhood in the chart target
whose image under `φ⁻¹` lies in `N` and misses the trajectory on `[σ, T]`. -/
theorem exists_isOpen_image_symm_subset_sdiff [T2Space M] {T σ : ℝ}
    (hγ : IsMIntegralCurveOn γ v (Icc 0 T))
    {Y : Type*} [TopologicalSpace Y] (φ : OpenPartialHomeomorph M Y) (z : ℝ → Y)
    {N : Set M}
    (hv : ∀ t ∈ Ioo 0 σ, CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (hmin : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0)
    (hz : MapsTo z (Ioo 0 σ) (φ.target ∩ φ.symm ⁻¹' interior N))
    (hchart : EqOn γ (φ.symm ∘ z) (Ioo 0 σ)) :
    ∃ V : Set Y, IsOpen V ∧ MapsTo z (Ioo 0 σ) V ∧ V ⊆ φ.target ∧
      φ.symm '' V ⊆ N \ γ '' Icc σ T := by
  rcases le_or_gt σ 0 with hσ | hσ
  · refine ⟨∅, isOpen_empty, ?_, empty_subset _, by simp⟩
    simp [Ioo_eq_empty_of_le hσ, MapsTo]
  have htail := isCompact_Icc.image_of_continuousOn
    (hγ.continuousOn.mono (Icc_subset_Icc_left (b := T) hσ.le))
  refine φ.exists_isOpen_image_symm_subset_sdiff z _ htail.isClosed ?_ hz hchart
  refine disjoint_image_image fun s hs t ht hst ↦ ?_
  -- Run the two restrictions back by `s`. A meeting gives an early return at `t - s`.
  have hlt := hs.2.trans_le ht.1
  have heq := (hγ.mono (Icc_subset_Icc_right (hlt.le.trans ht.2))).apply_sub_min_eq_of_apply_eq
    (hγ.mono (Icc_subset_Icc_right ht.2)) hs.1.le (hs.1.trans hlt).le
    (fun r hr ↦ hv r ⟨(sub_nonneg.mpr (min_le_left s t)).trans_lt hr.1, hr.2.trans_lt hs.2⟩)
    hst
  apply hmin (t - s) ⟨sub_pos.mpr hlt, (sub_lt_self _ hs.1).trans_le ht.2⟩
  simpa only [min_eq_left hlt.le, sub_self] using heq.symm

end IsMIntegralCurveOn
