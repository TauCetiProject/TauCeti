/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Topology.Order.Interval.Basic

/-!
# Vector fields read in a chart

A vector field `w` on the model space `E` of a manifold `M`, read in the extended chart at a point
`x` and extended by zero outside the chart domain, is a vector field `chartField x w` on `M`.
On a smooth Hausdorff manifold with complete model space it is smooth when `w` is smooth and
supported in a compact subset of the chart target. On a `C¹` manifold, if the segment
`s ↦ c + s • d` lies in the chart target and `w (c + s • d) = d` throughout, the inverse chart
takes it to an integral curve of `chartField x w`.

The basic case is a constant field `v` cut off by a bump function `ρ` in a chart at `x` on a
Hausdorff `C¹` manifold whose model space admits smooth bump functions. If the open inner
ball of `ρ` lies in the chart target, the flow lines of `bumpChartField x ρ v` there are straight
lines with velocity `v` in the chart. Uniqueness follows from smoothness of the model field.
In finite dimension, if the closed outer ball also lies in the target, the field is compactly
supported. These coordinate motions are used in Milnor's proof of the homogeneity lemma.
The chart formula gives continuous linear dependence of the field value at `z` on `v`,
expressed by `bumpChartFieldL x ρ z : E →L[ℝ] T_z M`. A family given in this form
satisfies the linearity hypothesis of
`TauCeti.IsEhresmannConnection.contMDiff_horizontalLiftField_clm`, about horizontal lifts.

## Main declarations

* `TauCeti.chartField`: a vector field on the model space, read in the extended chart at a point
  and extended by zero; `TauCeti.chartField_add` and `TauCeti.chartField_const_smul` show it is
  linear in the field, `TauCeti.contMDiff_chartField` gives `C^m` regularity for a `C^m` field
  compactly supported in the chart target on a `C^(m+1)` manifold, and
  `TauCeti.isMIntegralCurveOn_chartField` that integral curves of the field in the chart target
  are carried by the inverse chart to integral curves of the chart field (by
  `TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp`), with
  `TauCeti.isMIntegralCurveOn_chartField_add_smul` its form for straight segments `s ↦ c + s • d`
  in the chart target on which `w (c + s • d) = d`.
* `TauCeti.bumpChartField`: a constant field cut off by a bump function, read in the chart;
  `TauCeti.bumpChartField_extChartAt_symm` and
  `TauCeti.bumpChartField_extChartAt_symm_of_mem_closedBall` give its values in the chart;
  `TauCeti.contMDiff_bumpChartField` and `TauCeti.bumpChartField_eq_zero` control its regularity
  and support. In the inner ball `TauCeti.isMIntegralCurveOn_bumpChartField` identifies
  straight lines of velocity `v` in the chart as integral curves.
  `TauCeti.maximalIntegralCurve_bumpChartField_extChartAt_symm` gives existence and the
  endpoint of the maximal curve. `TauCeti.maximalIntegralCurve_bumpChartField_extChartAt_sub`
  shows that the field in the direction from `x` to a nearby point `z` has a trajectory
  defined at time one that moves `x` to `z`.
* `TauCeti.bumpChartFieldL`: the continuous linear map `v ↦ bumpChartField x ρ v z`;
  `TauCeti.bumpChartField_add` and `TauCeti.bumpChartField_smul` give the linearity.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia
  (1965), §4, Homogeneity Lemma; the flow of a cut-off constant vector field is the one used
  there.
-/

public section

noncomputable section

open Set Filter Metric Topology VectorField
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-! ### Vector fields read in a chart -/

section ChartField

variable {x z : M} {w : (p : E) → TangentSpace 𝓘(ℝ, E) p}

/-- A vector field `w` on the model space, read in the extended chart at `x` and extended by zero
outside the chart domain. -/
def chartField (x : M) (w : (p : E) → TangentSpace 𝓘(ℝ, E) p) (z : M) :
    TangentSpace I z :=
  letI := Classical.dec (z ∈ (extChartAt I x).source)
  if z ∈ (extChartAt I x).source then mpullback I 𝓘(ℝ, E) (extChartAt I x) w z else 0

/-- On the chart domain, the chart field is the pullback of `w` by the extended chart. -/
theorem chartField_of_mem (hz : z ∈ (extChartAt I x).source) :
    chartField (I := I) x w z = mpullback I 𝓘(ℝ, E) (extChartAt I x) w z := by
  simp only [chartField, hz, ↓reduceIte]

/-- Outside the chart domain, the chart field vanishes. -/
theorem chartField_of_notMem (hz : z ∉ (extChartAt I x).source) :
    chartField (I := I) x w z = 0 := by
  simp only [chartField, hz, ↓reduceIte]

/-- If `w` vanishes outside `K`, the chart field vanishes outside the image of `K` under the
inverse chart `(extChartAt I x).symm`. -/
theorem chartField_eq_zero {K : Set E}
    (hwK : ∀ p ∉ K, w p = 0) (hz : z ∉ (extChartAt I x).symm '' K) :
    chartField (I := I) x w z = 0 := by
  by_cases hs : z ∈ (extChartAt I x).source
  · have hK : extChartAt I x z ∉ K := fun h ↦ hz ⟨_, h, (extChartAt I x).left_inv hs⟩
    rw [chartField_of_mem hs, mpullback_apply, hwK _ hK, map_zero]
  · exact chartField_of_notMem hs

/-- Reading a vector field of the model space in the chart at `x` is additive. -/
@[simp]
theorem chartField_add (w w' : (p : E) → TangentSpace 𝓘(ℝ, E) p) (z : M) :
    chartField (I := I) x (w + w') z = chartField x w z + chartField x w' z := by
  by_cases hz : z ∈ (extChartAt I x).source
  · rw [chartField_of_mem hz, chartField_of_mem hz, chartField_of_mem hz, mpullback_add_apply]
  · rw [chartField_of_notMem hz, chartField_of_notMem hz, chartField_of_notMem hz, add_zero]

/-- Reading a vector field of the model space in the chart at `x` commutes with scalar
multiplication by constants. -/
@[simp]
theorem chartField_const_smul (c : ℝ) (w : (p : E) → TangentSpace 𝓘(ℝ, E) p) (z : M) :
    chartField (I := I) x (c • w) z = c • chartField x w z := by
  by_cases hz : z ∈ (extChartAt I x).source
  · rw [chartField_of_mem hz, chartField_of_mem hz, mpullback_const_smul_apply]
  · rw [chartField_of_notMem hz, chartField_of_notMem hz, smul_zero]

variable [IsManifold I 1 M]

/-- At a point `p` of the chart target with `w p = d`, the chart field at `(extChartAt I x).symm p`
is the image of `d` under the derivative of the inverse chart. -/
theorem chartField_extChartAt_symm {p : E} {d : TangentSpace 𝓘(ℝ, E) p}
    (hp : p ∈ (extChartAt I x).target) (hwp : w p = d) :
    chartField (I := I) x w ((extChartAt I x).symm p) =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) p d := by
  have hs := (extChartAt I x).map_target hp
  rw [chartField_of_mem hs, mpullback_apply, (isInvertible_mfderiv_extChartAt hs).inverse_apply_eq]
  have key : mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm p)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) p d) = d :=
    DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hp) d
  exact ((congrArg (fun a ↦ (w a : E)) ((extChartAt I x).right_inv hp)).trans hwp).trans key.symm

/-- The inverse chart carries an integral curve `γ` of `w` on `J` that stays in the chart target to
an integral curve of the chart field of `w` on `J`. -/
theorem isMIntegralCurveOn_chartField {γ : ℝ → E} {J : Set ℝ}
    (hJt : ∀ s ∈ J, γ s ∈ (extChartAt I x).target) (hγ : IsMIntegralCurveOn γ w J) :
    IsMIntegralCurveOn (fun s ↦ (extChartAt I x).symm (γ s)) (chartField (I := I) x w) J :=
  fun s hs ↦ by
  have hd : HasDerivWithinAt γ (w (γ s) : E) J s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hγ s hs)
  rw [chartField_extChartAt_symm (hJt s hs) rfl]
  exact TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp (hJt s hs)
    (eventually_nhdsWithin_of_forall fun r hr ↦ extChartAt_target_subset_range x (hJt r hr)) hd

/-- A straight segment `s ↦ c + s • d` in the chart is an integral curve of the chart field of `w`
at the times `s ∈ J` at which it is in the chart target and `w` takes the value `d`. -/
theorem isMIntegralCurveOn_chartField_add_smul {c d : E} {J : Set ℝ}
    (hJt : ∀ s ∈ J, c + s • d ∈ (extChartAt I x).target)
    (hJw : ∀ s ∈ J, w (c + s • d) = d) :
    IsMIntegralCurveOn (fun s : ℝ ↦ (extChartAt I x).symm (c + s • d)) (chartField (I := I) x w)
      J := by
  refine isMIntegralCurveOn_chartField hJt fun s hs ↦ ?_
  have hseg : HasDerivAt (fun r : ℝ ↦ c + r • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add c
  rw [hJw s hs]
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hseg.hasDerivWithinAt.hasFDerivWithinAt

/-- The chart field of a `C^m` vector field supported in a compact subset of the chart target is
a `C^m` vector field on `M`, provided `M` is `C^(m + 1)`. -/
theorem contMDiff_chartField [CompleteSpace E] [T2Space M] {n m : ℕ∞ω}
    [IsManifold I n M] (hmn : m + 1 ≤ n)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun p ↦ (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, E) E)))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I x).target) (hwK : ∀ p ∉ K, w p = 0) :
    ContMDiff I I.tangent m (fun z ↦ (⟨z, chartField x w z⟩ : TangentBundle I M)) := by
  intro z
  by_cases hz : z ∈ (extChartAt I x).symm '' K
  · -- Near the support, the chart field is the pullback of `w` by the chart.
    obtain ⟨p, hp, rfl⟩ := hz
    have hs := (extChartAt I x).map_target (hKt hp)
    refine (ContMDiffAt.mpullback_vectorField_preimage (hw _)
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := I)]))
      (isInvertible_mfderiv_extChartAt hs) hmn).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds' hs] with y hy
    rw [chartField_of_mem hy]
  · -- Away from the compact support, the chart field is the zero section.
    have hL : IsClosed ((extChartAt I x).symm '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt)).isClosed
    refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) z).congr_of_eventuallyEq ?_
    filter_upwards [hL.isOpen_compl.mem_nhds hz] with y hy
    rw [chartField_eq_zero hwK hy]
    rfl


end ChartField

/-! ### Cut-off constant fields -/

section BumpChartField

variable {x z : M} {ρ : ContDiffBump (extChartAt I x x)}

section

variable [HasContDiffBump E]

variable (x ρ) in
/-- The constant vector field `v` on the model space, cut off by the bump function `ρ` and read in
the chart at `x`. -/
def bumpChartField (v : E) (z : M) : TangentSpace I z :=
  chartField x (fun p : E ↦ ((ρ p : ℝ) • v : E)) z

/-- The cut-off field `bumpChartField x ρ v` is the chart field of `p ↦ ρ p • v`. -/
theorem bumpChartField_def (v : E) (z : M) :
    bumpChartField x ρ v z = chartField x (fun p : E ↦ ((ρ p : ℝ) • v : E)) z :=
  (rfl)

/-- The cut-off field `bumpChartField x ρ v` is additive in `v`. -/
@[simp]
theorem bumpChartField_add (v w : E) (z : M) :
    bumpChartField x ρ (v + w) z = bumpChartField x ρ v z + bumpChartField x ρ w z := by
  rw [bumpChartField_def, bumpChartField_def, bumpChartField_def]
  -- `TangentSpace 𝓘(ℝ, E) p` is `E` by definition, so `p ↦ ρ p • v` is a vector field on `E`.
  exact (congrArg (chartField x · z) (funext fun p ↦ smul_add (ρ p) v w)).trans
    (chartField_add _ _ z)

/-- The cut-off field `bumpChartField x ρ v` is homogeneous in `v`. -/
@[simp]
theorem bumpChartField_smul (c : ℝ) (v : E) (z : M) :
    bumpChartField x ρ (c • v) z = c • bumpChartField x ρ v z := by
  rw [bumpChartField_def, bumpChartField_def]
  -- `TangentSpace 𝓘(ℝ, E) p` is `E` by definition, so `p ↦ ρ p • v` is a vector field on `E`.
  exact (congrArg (chartField x · z) (funext fun p ↦ smul_comm (ρ p) c v)).trans
    (chartField_const_smul c _ z)

/-- The cut-off field `bumpChartField x ρ v` vanishes for `v = 0`. -/
@[simp]
theorem bumpChartField_zero (z : M) : bumpChartField x ρ 0 z = 0 := by
  simpa only [zero_smul] using bumpChartField_smul (ρ := ρ) 0 0 z

/-- The cut-off field `bumpChartField x ρ v` commutes with negation of `v`. -/
@[simp]
theorem bumpChartField_neg (v : E) (z : M) :
    bumpChartField x ρ (-v) z = -bumpChartField x ρ v z := by
  simpa only [neg_one_smul] using bumpChartField_smul (ρ := ρ) (-1) v z

/-- The cut-off field `bumpChartField x ρ v` commutes with subtraction in `v`. -/
@[simp]
theorem bumpChartField_sub (v w : E) (z : M) :
    bumpChartField x ρ (v - w) z = bumpChartField x ρ v z - bumpChartField x ρ w z := by
  rw [sub_eq_add_neg, bumpChartField_add, bumpChartField_neg, ← sub_eq_add_neg]

variable (x ρ) in
/-- The value at `z` of the cut-off field `bumpChartField x ρ v`, as a continuous linear map of the
vector `v`. -/
def bumpChartFieldL (z : M) : E →L[ℝ] TangentSpace I z :=
  { toFun := fun v ↦ bumpChartField x ρ v z
    map_add' := fun v w ↦ bumpChartField_add v w z
    map_smul' := fun c v ↦ bumpChartField_smul c v z
    cont := by
      -- The model tangent fibre at each `p` is definitionally `E`. Give the field its
      -- dependent type so both chart evaluation lemmas match it.
      let W (v : E) : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ ((ρ p : ℝ) • v : E)
      have hdef (v : E) : bumpChartField x ρ v z = chartField x (W v) z :=
        bumpChartField_def v z
      simp only [hdef]
      by_cases h : z ∈ (extChartAt I x).source
      · simp only [chartField_of_mem h, mpullback_apply]
        exact (mfderiv I 𝓘(ℝ, E) (extChartAt I x) z).inverse.continuous.comp
          (show Continuous (fun v : E ↦ (ρ (extChartAt I x z) : ℝ) • v) from
            continuous_const.smul continuous_id)
      simp only [chartField_of_notMem h]
      exact continuous_const }

@[simp]
theorem bumpChartFieldL_apply (z : M) (v : E) :
    bumpChartFieldL x ρ z v = bumpChartField x ρ v z :=
  (rfl)

variable (v : E)

private theorem smul_eq_zero_of_notMem_closedBall {p : E}
    (hp : p ∉ closedBall (extChartAt I x x) ρ.rOut) : ((ρ p : ℝ) • v : E) = 0 := by
  have hρp : ρ p = 0 := Function.notMem_support.1 fun h ↦
    hp (ball_subset_closedBall (ρ.support_eq ▸ h))
  rw [hρp, zero_smul]

/-- The cut-off field `bumpChartField x ρ v` vanishes outside the image under the inverse chart of
the closed outer ball of `ρ`. -/
theorem bumpChartField_eq_zero
    (hz : z ∉ (extChartAt I x).symm '' closedBall (extChartAt I x x) ρ.rOut) :
    bumpChartField x ρ v z = 0 :=
  chartField_eq_zero (fun _ hp ↦ smul_eq_zero_of_notMem_closedBall v hp) hz

variable [IsManifold I 1 M]

/-- On the chart target, the cut-off field `bumpChartField x ρ v` is the image of `ρ p • v` under
the derivative of the inverse chart. -/
theorem bumpChartField_extChartAt_symm {p : E} (hp : p ∈ (extChartAt I x).target) :
    bumpChartField x ρ v ((extChartAt I x).symm p) =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) p ((ρ p : ℝ) • v) :=
  chartField_extChartAt_symm hp rfl

/-- At points in the chart target and in the closed inner ball of `ρ`, the cut-off field
`bumpChartField x ρ v` is the image of `v` under the derivative of the inverse chart. -/
theorem bumpChartField_extChartAt_symm_of_mem_closedBall {p : E}
    (hpt : p ∈ (extChartAt I x).target) (hp : p ∈ closedBall (extChartAt I x x) ρ.rIn) :
    bumpChartField x ρ v ((extChartAt I x).symm p) =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) p v := by
  rw [bumpChartField_extChartAt_symm v hpt, ρ.one_of_mem_closedBall hp, one_smul]

end

variable (v : E) [IsManifold I 1 M]

/-- In finite dimension the cut-off field `bumpChartField x ρ v` is `C^m` when `M` is `C^(m + 1)`
and the closed outer ball of `ρ` lies in the chart target. -/
theorem contMDiff_bumpChartField [FiniteDimensional ℝ E] [T2Space M]
    {n : ℕ∞ω} {m : ℕ∞} [IsManifold I n M]
    (hmn : (m : ℕ∞ω) + 1 ≤ n)
    (hρ : closedBall (extChartAt I x x) ρ.rOut ⊆ (extChartAt I x).target) :
    ContMDiff I I.tangent m fun z ↦ (⟨z, bumpChartField x ρ v z⟩ : TangentBundle I M) := by
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m
      (fun p ↦ (⟨p, ((ρ p : ℝ) • v : E)⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (ρ.contDiff.smul contDiff_const)
  exact contMDiff_chartField hmn hw (isCompact_closedBall _ _) hρ fun _ hp ↦
    smul_eq_zero_of_notMem_closedBall v hp

variable [HasContDiffBump E]

/-- A straight segment `s ↦ c + s • v` in the chart target is an integral curve of the cut-off
field `bumpChartField x ρ v` for times at which it stays in the closed inner ball of `ρ`. -/
theorem isMIntegralCurveOn_bumpChartField {c : E} {J : Set ℝ}
    (hJt : ∀ s ∈ J, c + s • v ∈ (extChartAt I x).target)
    (hJ : ∀ s ∈ J, c + s • v ∈ closedBall (extChartAt I x x) ρ.rIn) :
    IsMIntegralCurveOn (fun s ↦ (extChartAt I x).symm (c + s • v)) (bumpChartField x ρ v) J :=
  isMIntegralCurveOn_chartField_add_smul hJt fun s hs ↦ by
    simp only [ρ.one_of_mem_closedBall (hJ s hs), one_smul]
    -- The model tangent fibre at `c + s • v` is definitionally `E`.
    rfl

/-- If the open inner ball of `ρ` lies in the chart target and contains both `c` and `c + t • v`,
the maximal integral curve of `bumpChartField x ρ v` through `(extChartAt I x).symm c` is defined
at time `t` and has chart coordinates `c + t • v` there. -/
theorem maximalIntegralCurve_bumpChartField_extChartAt_symm [T2Space M]
    (hρ : ball (extChartAt I x x) ρ.rIn ⊆ (extChartAt I x).target) {c : E} {t : ℝ}
    (hc : c ∈ ball (extChartAt I x x) ρ.rIn)
    (hct : c + t • v ∈ ball (extChartAt I x x) ρ.rIn) :
    t ∈ maximalIntegralCurveInterval (bumpChartField x ρ v) ((extChartAt I x).symm c) ∧
      maximalIntegralCurve (bumpChartField x ρ v) ((extChartAt I x).symm c) t =
        (extChartAt I x).symm (c + t • v) := by
  -- Convexity keeps the segment in the inner ball. Openness gives an interval around it.
  have hseg : uIcc 0 t ⊆ (fun s : ℝ ↦ c + s • v) ⁻¹' ball (extChartAt I x x) ρ.rIn := by
    intro s hs
    exact (convex_ball _ _).segment_subset hc hct
      (by simpa using add_smul_mem_segment (p := c) (v := v) hs)
  obtain ⟨a, b, hsub, hball⟩ := (isOpen_ball.preimage (by fun_prop : Continuous
    (fun s : ℝ ↦ c + s • v))).exists_Ioo_subset_of_uIcc_subset hseg
  have hγ := isMIntegralCurveOn_bumpChartField v (fun _ hs ↦ hρ (hball hs))
    (fun _ hs ↦ ball_subset_closedBall (hball hs))
  have hsrc (s : ℝ) (hs : s ∈ uIcc 0 t) :
      (extChartAt I x).symm (c + s • v) ∈ (extChartAt I x).source :=
    (extChartAt I x).map_target (hρ (hseg hs))
  -- The chart field need not be C¹. Transfer uniqueness to its smooth model field.
  let Y : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ ((ρ p : ℝ) • v : E)
  have hY : CMDiff 1 (T% Y) :=
    contMDiff_vectorSpace_iff_contDiff.2 (ρ.contDiff.smul contDiff_const)
  rw [← mem_flowDomain, ← flowOf_apply]
  refine hγ.flowOf_eq_of_locallyInjective (f := extChartAt I x) (Y := Y)
    (hsub left_mem_uIcc) (by simp) (hsub right_mem_uIcc) (isOpen_extChartAt_source x)
    (fun s hs ↦ hsrc s hs)
    (fun s hs ↦ ⟨_, (isOpen_extChartAt_source x).mem_nhds (hsrc s hs), (extChartAt I x).injOn⟩)
    (fun _ hz ↦ mdifferentiableAt_extChartAt (by simpa using hz)) ?_ (fun _ _ ↦ hY _)
  intro z hz
  rw [bumpChartField_def, chartField_of_mem (w := Y) hz, mpullback_apply]
  exact (isInvertible_mfderiv_extChartAt hz).self_apply_inverse _

/-- If the open inner ball of `ρ` lies in the chart target and contains the coordinates of `z`,
the trajectory from `x` in the direction of the coordinate difference is defined at time one
and reaches `z` then. -/
theorem maximalIntegralCurve_bumpChartField_extChartAt_sub [T2Space M]
    (hρ : ball (extChartAt I x x) ρ.rIn ⊆ (extChartAt I x).target) {z : M}
    (hz : z ∈ (extChartAt I x).source)
    (hzρ : extChartAt I x z ∈ ball (extChartAt I x x) ρ.rIn) :
    1 ∈ maximalIntegralCurveInterval (bumpChartField x ρ (extChartAt I x z - extChartAt I x x)) x ∧
      maximalIntegralCurve (bumpChartField x ρ (extChartAt I x z - extChartAt I x x)) x 1 = z := by
  have h := maximalIntegralCurve_bumpChartField_extChartAt_symm
    (extChartAt I x z - extChartAt I x x) hρ (c := extChartAt I x x) (t := 1)
    (mem_ball_self ρ.rIn_pos) (by simpa only [one_smul, add_sub_cancel] using hzρ)
  rwa [(extChartAt I x).left_inv (mem_extChartAt_source x), one_smul, add_sub_cancel,
    (extChartAt I x).left_inv hz] at h

end BumpChartField

end TauCeti
