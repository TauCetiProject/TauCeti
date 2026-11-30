/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Sweeping a linear slice by exponentials

Let a Lie group `G` with Lie algebra `𝔤` act smoothly on a manifold `M`, and let `chart` be a chart
of `M` at `x` with values in a finite-dimensional space `V`, with `chart x = 0`. For a linear map
`T : P → V` this file studies the map

`Φ(ξ, p) = chart (exp ξ • chart⁻¹ (T p))`

from `𝔤 × P` to `V`, which moves the points of the linear slice `chart⁻¹ (T P)` along the
one-parameter subgroups of `G`. It is smooth at the origin
(`TauCeti.contDiffAt_chart_mulInvariantExp_smul_chart_symm`), and its derivative there is
`(ξ, p) ↦ d chart (ξ_M x) + T p`, where `ξ_M` is the fundamental vector field of `ξ`
(`TauCeti.fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inl`,
`TauCeti.fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inr`). The first formula is the
initial velocity `d chart (ξ_M x)` of the exponential line `t ↦ chart (exp (t ξ) • x)`
(`TauCeti.hasDerivAt_chart_mulInvariantExp_smul`).

When the orbit directions `d chart (ξ_M x)` and the image of `T` together span `V`, this derivative
is onto, so by the surjective form of the inverse function theorem (Mathlib's
`HasStrictFDerivAt.map_nhds_eq_of_surj`) `Φ` maps neighbourhoods of the origin onto
neighbourhoods of `0`: every point near `x` is `exp ξ • chart⁻¹ (T p)` for small `(ξ, p)`
(`TauCeti.eventually_exists_mulInvariantExp_smul_eq`). No assumption is made on the isotropy of
`x`: the derivative may have a kernel, as it does when the slice meets the orbit directions or the
action is not locally free. This is how a local normal form along a slice transverse to the orbit
is spread over a neighbourhood of `x`, for instance to show that near `x` the level set of an
invariant function consists of translates of points of the slice.

Compare `TauCeti.Geometry.Manifold.GroupAction.TransverseSlice`, which parametrises a slice by the
group itself and treats the locally free case, where the slice map is a local diffeomorphism.

## Main results

* `TauCeti.hasDerivAt_chart_mulInvariantExp_smul`: exponential lines read in a chart have initial
  velocity `d chart (ξ_M x)`.
* `TauCeti.fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inl`,
  `TauCeti.fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inr`: the derivative of `Φ` at the
  origin.
* `TauCeti.eventually_exists_mulInvariantExp_smul_eq`: a slice spanning `V` together with the
  orbit directions sweeps out a neighbourhood of `x`.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The map `(ξ, p) ↦ chart (exp ξ • chart⁻¹ (T p))` is smooth at the origin. -/
theorem contDiffAt_chart_mulInvariantExp_smul_chart_symm
    {chart : PartialDiffeomorph I' 𝓘(ℝ, V) M V ∞} {x : M} (hx : x ∈ chart.source)
    (hcx : chart x = 0) (T : P →L[ℝ] V) :
    ContDiffAt ℝ ∞ (fun q : E × P ↦
      chart (mulInvariantExp (I := I) (G := G) (q.1 : GroupLieAlgebra I G) •
        chart.symm (T q.2))) 0 := by
  have h0 : (0 : V) ∈ chart.target := hcx ▸ chart.map_source hx
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  have hexp : ContMDiffAt 𝓘(ℝ, E × P) I ∞
      (fun q : E × P ↦ mulInvariantExp (I := I) (G := G) (q.1 : GroupLieAlgebra I G)) 0 :=
    (contMDiff_mulInvariantExp (I := I) (G := G)).contMDiffAt.comp 0
      (contDiff_fst.contMDiff.contMDiffAt)
  have hsymm : ContMDiffAt 𝓘(ℝ, E × P) I' ∞ (fun q : E × P ↦ chart.symm (T q.2)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, V) I' ∞ chart.symm (T (0 : E × P).2) := by
      simp only [Prod.snd_zero, map_zero]
      exact (chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)
    exact h1.comp (f := fun q : E × P ↦ T q.2) 0
      ((T.contDiff.comp contDiff_snd).contMDiff.contMDiffAt)
  have hsmul : ContMDiffAt 𝓘(ℝ, E × P) I' ∞ (fun q : E × P ↦
      mulInvariantExp (I := I) (G := G) (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2)) 0 :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞) (G := G) (M := M)).contMDiffAt.comp
      0 (hexp.prodMk hsymm)
  have hchart : ContMDiffAt I' 𝓘(ℝ, V) ∞ chart
      (mulInvariantExp (I := I) (G := G) ((0 : E × P).1 : GroupLieAlgebra I G) •
        chart.symm (T (0 : E × P).2)) := by
    have he : mulInvariantExp (I := I) (G := G) ((0 : E) : GroupLieAlgebra I G) = 1 :=
      mulInvariantExp_zero (I := I) (G := G)
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, hs, he, one_smul]
    exact (chart.contMDiffOn_toFun x hx).contMDiffAt (chart.open_source.mem_nhds hx)
  exact contMDiffAt_iff_contDiffAt.1 (hchart.comp 0 hsmul)

/-- **Exponential lines read in a chart.** The curve `t ↦ chart (exp (t ξ) • x)` has velocity
`d chart (ξ_M x)` at `t = 0`, where `ξ_M` is the fundamental vector field of `ξ`. -/
theorem hasDerivAt_chart_mulInvariantExp_smul {chart : PartialDiffeomorph I' 𝓘(ℝ, V) M V ∞}
    {x : M} (hx : x ∈ chart.source) (ξ : GroupLieAlgebra I G) :
    HasDerivAt (fun t : ℝ ↦ chart (mulInvariantExp (I := I) (G := G) (t • ξ) • x))
      (mfderiv I' 𝓘(ℝ, V) chart x (mfderiv I I' (fun g : G ↦ g • x) 1 ξ)) 0 := by
  -- The chain rule through `t ↦ exp (t ξ)`, `g ↦ g • x` and the chart, at the base point
  -- `g₀ = exp (0 • ξ)`, which is `1`.
  set g₀ := mulInvariantExp (I := I) (G := G) ((0 : ℝ) • ξ)
  have hg₀ : g₀ = 1 := by
    simp only [g₀, zero_smul]
    exact mulInvariantExp_zero (I := I) (G := G)
  have hmem : g₀ • x ∈ chart.source := by rw [hg₀, one_smul]; exact hx
  have hm := HasMFDerivAt.comp (0 : ℝ) (chart.mdifferentiableAt (by simp) hmem).hasMFDerivAt
    (HasMFDerivAt.comp (0 : ℝ)
      ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
        (x := g₀) (by simp)).hasMFDerivAt
      (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) ξ))
  rw [hasMFDerivAt_iff_hasFDerivAt] at hm
  -- Moving the base point `g₀` to `1` does not change the derivative.
  have hpt : ∀ (g : G) (y : M) (v : E), g = 1 → y = x →
      mfderiv I' 𝓘(ℝ, V) chart y (mfderiv I I' (fun g' : G ↦ g' • x) g v) =
        mfderiv I' 𝓘(ℝ, V) chart x (mfderiv I I' (fun g' : G ↦ g' • x) 1 v) := by
    rintro g y v rfl rfl
    rfl
  refine hasDerivAt_iff_hasFDerivAt.2
    (hm.congr_fderiv (ContinuousLinearMap.ext fun (t : ℝ) ↦ ?_))
  -- The tangent spaces of `ℝ` and `V` are the spaces themselves, so both sides are the values
  -- of the composite derivative at `t • ξ`.
  change mfderiv I' 𝓘(ℝ, V) chart (g₀ • x) (mfderiv I I' (fun g : G ↦ g • x) g₀ (t • ξ)) =
    t • mfderiv I' 𝓘(ℝ, V) chart x (mfderiv I I' (fun g : G ↦ g • x) 1 ξ)
  exact ((congrArg (mfderiv I' 𝓘(ℝ, V) chart (g₀ • x))
    ((mfderiv I I' (fun g : G ↦ g • x) g₀).map_smul t ξ)).trans
    ((mfderiv I' 𝓘(ℝ, V) chart (g₀ • x)).map_smul t _)).trans
    (congrArg (fun v : V ↦ t • v) (hpt g₀ (g₀ • x) ξ hg₀ (by rw [hg₀, one_smul])))

/-- **The derivative along the orbit directions.** At the origin, the derivative of
`(ξ, p) ↦ chart (exp ξ • chart⁻¹ (T p))` sends `(ξ, 0)` to `d chart (ξ_M x)`. -/
theorem fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inl
    {chart : PartialDiffeomorph I' 𝓘(ℝ, V) M V ∞} {x : M} (hx : x ∈ chart.source)
    (hcx : chart x = 0) (T : P →L[ℝ] V) (ξ : E) :
    fderiv ℝ (fun q : E × P ↦ chart (mulInvariantExp (I := I) (G := G)
      (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2))) 0 (ξ, 0) =
        mfderiv I' 𝓘(ℝ, V) chart x
          (fundamentalVectorField (I := I) (G := G) I' (ξ : GroupLieAlgebra I G) x) := by
  have hd := (contDiffAt_chart_mulInvariantExp_smul_chart_symm (I := I) (G := G) hx hcx
    T).differentiableAt (by simp)
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  -- Along `(ξ, 0)` the map is `t ↦ chart (exp (t ξ) • x)`, with initial velocity `d chart ξ_M`.
  have hline := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).smul_const (ξ, (0 : P))) (by simp)
  have hfun : (fun q : E × P ↦ chart (mulInvariantExp (I := I) (G := G)
      (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2))) ∘ (fun t : ℝ ↦ id t • (ξ, (0 : P))) =
      fun t : ℝ ↦
        chart (mulInvariantExp (I := I) (G := G) (t • (ξ : GroupLieAlgebra I G)) • x) := by
    funext t
    simp only [Function.comp_apply, id_eq, Prod.smul_mk, smul_zero, map_zero]
    exact congrArg (fun y ↦ chart (mulInvariantExp (I := I) (G := G)
      (t • (ξ : GroupLieAlgebra I G)) • y)) hs
  rw [hfun, one_smul] at hline
  exact (hline.unique (hasDerivAt_chart_mulInvariantExp_smul (I := I) (G := G) hx
    (ξ : GroupLieAlgebra I G))).trans (congrArg (mfderiv I' 𝓘(ℝ, V) chart x)
      (fundamentalVectorField_apply (I := I) (G := G) (ξ : GroupLieAlgebra I G) x).symm)

/-- **The derivative along the slice.** At the origin, the derivative of
`(ξ, p) ↦ chart (exp ξ • chart⁻¹ (T p))` sends `(0, p)` to `T p`. -/
theorem fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inr
    {chart : PartialDiffeomorph I' 𝓘(ℝ, V) M V ∞} {x : M} (hx : x ∈ chart.source)
    (hcx : chart x = 0) (T : P →L[ℝ] V) (p : P) :
    fderiv ℝ (fun q : E × P ↦ chart (mulInvariantExp (I := I) (G := G)
      (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2))) 0 (0, p) = T p := by
  have hd := (contDiffAt_chart_mulInvariantExp_smul_chart_symm (I := I) (G := G) hx hcx
    T).differentiableAt (by simp)
  have h0 : (0 : V) ∈ chart.target := hcx ▸ chart.map_source hx
  have he : mulInvariantExp (I := I) (G := G) ((0 : E) : GroupLieAlgebra I G) = 1 :=
    mulInvariantExp_zero (I := I) (G := G)
  -- Along `(0, p)` the map is `p ↦ T p` near `0`.
  have hev : (fun p : P ↦ chart (mulInvariantExp (I := I) (G := G)
      ((0 : E) : GroupLieAlgebra I G) • chart.symm (T p))) =ᶠ[𝓝 0] T := by
    filter_upwards [T.continuous.continuousAt.preimage_mem_nhds
      (by simpa using chart.open_target.mem_nhds h0)] with p hp
    rw [he, one_smul]
    exact chart.right_inv hp
  have h2 := HasFDerivAt.comp (0 : P) hd.hasFDerivAt (hasFDerivAt_prodMk_right (0 : E) (0 : P))
  simpa using congr($(h2.unique (T.hasFDerivAt.congr_of_eventuallyEq hev)) p)

/-- **Sweeping a slice by the action.** Let `chart` be a chart of `M` at `x` with values in a
finite-dimensional space `V`, with `chart x = 0`, and let `T : P → V` be linear with image
spanning `V` together with the orbit directions `d chart (ξ_M x)`. Then every point `y` near `x`
is `exp ξ • chart⁻¹ (T p)` for some `(ξ, p)` in any prescribed neighbourhood `N` of `0`. -/
theorem eventually_exists_mulInvariantExp_smul_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ P]
    {chart : PartialDiffeomorph I' 𝓘(ℝ, V) M V ∞} {x : M} (hx : x ∈ chart.source)
    (hcx : chart x = 0) (T : P →L[ℝ] V)
    (hspan : ∀ v : V, ∃ (ξ : E) (p : P), mfderiv I' 𝓘(ℝ, V) chart x
      (fundamentalVectorField (I := I) (G := G) I' (ξ : GroupLieAlgebra I G) x) = v - T p)
    {N : Set (E × P)} (hN : N ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 x, ∃ q ∈ N, T q.2 ∈ chart.target ∧
      y = mulInvariantExp (I := I) (G := G) (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have h0 : (0 : V) ∈ chart.target := hcx ▸ chart.map_source hx
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  have he : mulInvariantExp (I := I) (G := G) ((0 : E) : GroupLieAlgebra I G) = 1 :=
    mulInvariantExp_zero (I := I) (G := G)
  -- The derivative `(ξ, p) ↦ d chart (ξ_M x) + T p` at the origin is onto.
  have hcd := contDiffAt_chart_mulInvariantExp_smul_chart_symm (I := I) (G := G) hx hcx T
  have hd := hcd.hasStrictFDerivAt (hcd.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hsurj : (fderiv ℝ (fun q : E × P ↦ chart (mulInvariantExp (I := I) (G := G)
      (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2))) 0).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v ↦ ?_
    obtain ⟨ξ, p, hξ⟩ := hspan v
    refine ⟨(ξ, p), ?_⟩
    rw [ContinuousLinearMap.coe_coe, show (ξ, p) = (ξ, (0 : P)) + ((0 : E), p) by simp, map_add,
      fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inl hx hcx,
      fderiv_chart_mulInvariantExp_smul_chart_symm_apply_inr hx hcx, hξ, sub_add_cancel]
  have hmap := hd.map_nhds_eq_of_surj hsurj
  -- Shrink `N` to the points whose slice point and translate lie in the chart.
  have hcont : ContinuousAt (fun q : E × P ↦ mulInvariantExp (I := I) (G := G)
      (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2)) 0 := by
    have h1 : ContinuousAt (fun q : E × P ↦ chart.symm (T q.2)) 0 := by
      have : ContinuousAt chart.symm (T (0 : E × P).2) := by
        simpa using (chart.symm.contMDiffOn_toFun.continuousOn).continuousAt
          (chart.open_target.mem_nhds h0)
      exact this.comp (f := fun q : E × P ↦ T q.2) (x := 0)
        (T.continuous.comp continuous_snd).continuousAt
    exact ((contMDiff_mulInvariantExp (I := I) (G := G)).continuous.comp
      continuous_fst).continuousAt.smul h1
  have hN' : ∀ᶠ q : E × P in 𝓝 0, q ∈ N ∧ T q.2 ∈ chart.target ∧ mulInvariantExp (I := I)
      (G := G) (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2) ∈ chart.source := by
    refine (show ∀ᶠ q in 𝓝 (0 : E × P), q ∈ N from hN).and (Eventually.and ?_ ?_)
    · exact (T.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
        (by simpa using chart.open_target.mem_nhds h0)
    · refine hcont.preimage_mem_nhds (chart.open_source.mem_nhds ?_)
      convert hx using 1
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, he, one_smul]
      exact hs
  have himage := image_mem_map (m := fun q : E × P ↦ chart (mulInvariantExp (I := I) (G := G)
    (q.1 : GroupLieAlgebra I G) • chart.symm (T q.2))) hN'
  rw [hmap] at himage
  have hΦ0 : chart (mulInvariantExp (I := I) (G := G) ((0 : E × P).1 : GroupLieAlgebra I G) •
      chart.symm (T (0 : E × P).2)) = 0 := by
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, he, one_smul]
    rw [hs, hcx]
  rw [hΦ0] at himage
  have hc : ContinuousAt chart x :=
    chart.contMDiffOn_toFun.continuousOn.continuousAt (chart.open_source.mem_nhds hx)
  filter_upwards [chart.open_source.mem_nhds hx, hc.preimage_mem_nhds (by rw [hcx]; exact himage)]
    with y hyx ⟨q, ⟨hqN, hqT, hqs⟩, hq⟩
  exact ⟨q, hqN, hqT, chart.injOn hyx hqs hq.symm⟩

end TauCeti
