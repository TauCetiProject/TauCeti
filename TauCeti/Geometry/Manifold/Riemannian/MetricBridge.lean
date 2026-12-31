/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact

/-!
# Coordinate displacement is bounded by Riemannian path length

This file supplies local analytic bridges between the Riemannian distance and coordinate charts.
If the chart derivative is bounded along a `C¹` path, the coordinate displacement of the path is
bounded by that derivative bound times its Riemannian length. Fix a point `x` and `r > 1`. Every
continuous linear map from `T_x M` to a real normed space, read in the extended chart at `x`,
is Lipschitz on a neighborhood of `x` with constant `r` times its operator norm. The same
neighborhood works for every continuous linear map. In particular, the chart taking values in the
tangent space at `x` with its Riemannian norm is `r`-Lipschitz there. Its inverse has the
same estimate after shrinking the neighborhood.

This is the chart-level estimate needed when transferring vector-valued variation estimates to
`Manifold.pathELength` in the Hopf--Rinow lower-semicontinuity argument.  The proof uses the
interval-integral estimate
`eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc` and the chain rule for `mfderivWithin`.

The pairwise model-coordinate bound composes the tangent-space bound
`exists_open_lipschitzOnWith_extChartAt_tangentSpace`, which comes from
`exists_open_enorm_apply_extChartAt_sub_le`, with the identification of the central tangent fibre
with the model space. A `C¹` coordinate change moves it to other points of the chart source.
Separately, the ball displacement estimate `norm_sub_le_mul_dist_of_mem_ball` comes from the
path-length comparison `enorm_sub_le_mul_pathELength`.
The interval-integral estimate and the local-coordinate differential argument follow the
corresponding constructions in Mathlib's `Geometry/Manifold/Riemannian/Basic.lean`.

## Main results

* `TauCeti.Manifold.enorm_sub_le_mul_pathELength`: a differential bound along a differentiable
  path controls the displacement of a function whose composition with the path is `C¹`.
* `TauCeti.Manifold.enorm_extChartAt_sub_le_mul_pathELength`: the chart-valued specialization.
* `ContinuousLinearMap.enorm_apply_extChartAt_sub_le_mul_pathELength`: the specialization to a
  continuous linear map applied to chart coordinates, with a bound on chart distortion.
* `TauCeti.Manifold.exists_open_enorm_apply_extChartAt_sub_le` and
  `TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le`: the sharp local chart--distance
  estimate for continuous linear maps.
* `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace`: the chart taking values
  in the tangent space at its center has Lipschitz constant arbitrarily close to one.
* `TauCeti.Manifold.exists_open_edist_le_mul_edist_extChartAt_tangentSpace`: the reverse distance
  bound in the same tangent norm.
* `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn`: on one
  neighborhood, this chart and a left inverse on its image are both `r`-Lipschitz.
* `TauCeti.Manifold.edist_le_mul_riemannianEDist`: a `C¹` map whose differential stretches tangent
  vectors by at most `C ≠ 0` is `C`-Lipschitz from the Riemannian distance.
* `TauCeti.Manifold.norm_sub_le_mul_toReal_riemannianEDist`: the same bound in real numbers for
  points at finite Riemannian distance, where `C = 0` is allowed.
* `TauCeti.Manifold.min_edist_le_riemannianEDist`: a `C¹` map whose differential has norm at most
  one on an open set `U` bounds the Riemannian distance from `x` below, up to the distance from `x`
  to the complement of `U`.
* `TauCeti.Manifold.norm_sub_le_mul_dist_of_mem_ball`: a uniform differential bound on a ball
  controls distances from its center.
* `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt` and
  `TauCeti.Manifold.locallyLipschitzOn_extChartAt`: forward model-coordinate bounds for
  the induced extended Riemannian distance, including boundary and corner points.
* `TauCeti.Manifold.locallyLipschitzOn_extChartAt_symm`: the inverse of an extended chart is locally
  Lipschitz on the chart target, including at boundary and corner points.
* `TauCeti.Manifold.exists_open_biLipschitz_extChartAt_riemannianEDist`,
  `TauCeti.Manifold.exists_open_biLipschitz_extChartAt_edist`,
  `TauCeti.Manifold.exists_open_biLipschitz_extChartAt_dist`, and
  `TauCeti.Manifold.locallyBiLipschitzExtChart_of_edist`: local bi-Lipschitz comparisons
  between an extended chart and the Riemannian extended distance or an extended pseudometric (or
  pseudometric) agreeing with it at distances below a positive threshold.
* `TauCeti.Manifold.exists_eventually_dist_extChartAt_le_mul_dist` and
  `TauCeti.Manifold.exists_eventually_dist_le_mul_dist_extChartAt`: for the ambient distance of a
  Riemannian manifold, the extended chart at `x` is bi-Lipschitz at its centre, comparing the
  distance from `x` to nearby points with the distance of their images from the image of `x`.
* `TauCeti.Manifold.exists_contMDiff_forall_dist_sq_le`: near each point, the squared distance
  is bounded by a multiple of the sum of the squared differences of finitely many globally smooth
  functions, the chart coordinates cut off by a bump function.
* `ContMDiffAt.exists_lipschitzOnWith`, `ContMDiff.locallyLipschitz` and
  `ContMDiff.exists_lipschitzWith`: a `C¹` map between Riemannian manifolds, with boundary and
  corners allowed, is Lipschitz near each point, and globally when the source is compact and
  preconnected. Read in charts, it is a `C¹` map on the convex range of the model, which is
  Lipschitz there, and the charts compare the Riemannian distances with the model distances.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7 §2.
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped Bundle ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace Manifold

section Path

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- A bound on the differential of a vector-valued function applied to the within-derivative of a
differentiable path controls the displacement of the function along that path, provided the
composition is `C¹`. -/
theorem enorm_sub_le_mul_pathELength {f : M → F} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : MDiff[Icc a b] γ)
    (hf : CMDiff[Icc a b] 1 (f ∘ γ))
    (hfdiff : ∀ t ∈ Icc a b, MDifferentiableAt I 𝓘(ℝ, F) f (γ t))
    {C : ℝ≥0} (hC : ∀ t ∈ Icc a b,
      ‖(mfderiv% f (γ t)) (mfderiv[Icc a b] γ t 1)‖ₑ ≤
        C * ‖mfderiv[Icc a b] γ t 1‖ₑ) :
    ‖f (γ b) - f (γ a)‖ₑ ≤ C * pathELength I γ a b := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hbound : ‖(f ∘ γ) b - (f ∘ γ) a‖ₑ ≤ C * pathELength I γ a b := by
    calc
      ‖(f ∘ γ) b - (f ∘ γ) a‖ₑ ≤
          ∫⁻ t in Icc a b, ‖derivWithin (f ∘ γ) (Icc a b) t‖ₑ := by
        apply eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ hab.le
        rwa [← contMDiffOn_iff_contDiffOn]
      _ ≤ ∫⁻ t in Icc a b, C * ‖mfderiv[Icc a b] γ t 1‖ₑ := by
        apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
        have hderiv := (TauCeti.Manifold.hasDerivWithinAt_comp_curve
          (hfdiff t ht)
          (hasMFDerivWithinAt_curveVelocityWithin
            (hγ t ht))).derivWithin
              (uniqueDiffOn_Icc hab t ht)
        rw [hderiv, curveVelocityWithin_apply]
        exact hC t ht
      _ = C * pathELength I γ a b := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          pathELength_eq_lintegral_mfderivWithin_Icc]
  simpa using hbound

/-- A chart-valued instance of `enorm_sub_le_mul_pathELength`. -/
theorem enorm_extChartAt_sub_le_mul_pathELength [IsManifold I 1 M] (x : M) {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : CMDiff[Icc a b] 1 γ)
    (hγsrc : ∀ t ∈ Icc a b, γ t ∈ (chartAt H x).source)
    {C : ℝ≥0} (hC : ∀ t ∈ Icc a b,
      ‖(mfderiv% (extChartAt I x) (γ t)) (mfderiv[Icc a b] γ t 1)‖ₑ ≤
        C * ‖mfderiv[Icc a b] γ t 1‖ₑ) :
    ‖extChartAt I x (γ b) - extChartAt I x (γ a)‖ₑ ≤ C * pathELength I γ a b := by
  apply enorm_sub_le_mul_pathELength hab (hγ.mdifferentiableOn one_ne_zero)
  · exact contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H x).source)
      hγ (fun t ht ↦ hγsrc t ht)
  · exact fun t ht ↦ mdifferentiableAt_extChartAt (hγsrc t ht)
  · exact hC

/-- Along a `C¹` path which stays where the chart at `x` distorts Riemannian norms by at most
`r`, a continuous linear map `ℓ` from `T_x M` to `F`, read in that chart, changes by at most
`r ‖ℓ‖` times the length of the path. -/
theorem _root_.ContinuousLinearMap.enorm_apply_extChartAt_sub_le_mul_pathELength
    [IsManifold I 1 M] {x : M} {r : ℝ}
    (ℓ : TangentSpace I x →L[ℝ] F) {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : CMDiff[Icc a b] 1 γ)
    (hmem : ∀ s ∈ Icc a b, γ s ∈ (chartAt H x).source ∧
      ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) x).symmL ℝ x ∘L
        (trivializationAt E (fun x : M ↦ TangentSpace I x) x).continuousLinearMapAt ℝ (γ s)‖ ≤ r) :
    ‖ℓ (extChartAt I x (γ b) - extChartAt I x (γ a))‖ₑ ≤
      ENNReal.ofReal r * ‖ℓ‖ₑ * Manifold.pathELength I γ a b := by
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) x
  -- The same linear map, typed on the model space so that it can be composed with the chart.
  let ℓE : E →L[ℝ] F := ℓ
  let f : M → F := fun z ↦ ℓE (extChartAt I x z)
  have hf : CMDiff[Icc a b] 1 (f ∘ γ) :=
    ℓE.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.comp (I' := I)
      (t := (chartAt H x).source) hγ fun s hs ↦ (hmem s hs).1)
  have hfdiff : ∀ s ∈ Icc a b, MDifferentiableAt I 𝓘(ℝ, F) f (γ s) := fun s hs ↦
    ℓE.mdifferentiableAt.comp (γ s) (mdifferentiableAt_extChartAt (hmem s hs).1)
  have hC : ∀ s ∈ Icc a b, ‖(mfderiv% f (γ s)) (mfderiv[Icc a b] γ s 1)‖ₑ ≤
      (r.toNNReal * ‖ℓ‖₊ : ℝ≥0) * ‖mfderiv[Icc a b] γ s 1‖ₑ := by
    intro s hs
    set v := mfderiv[Icc a b] γ s 1
    have hcomp : mfderiv% f (γ s) = ℓE ∘L mfderiv% (extChartAt I x) (γ s) := by
      -- Unfold the local wrapper into the composition to which the chain rule applies.
      change mfderiv% (ℓE ∘ extChartAt I x) (γ s) = _
      rw [mfderiv_comp (γ s) ℓE.mdifferentiableAt
        (mdifferentiableAt_extChartAt (hmem s hs).1), ContinuousLinearMap.mfderiv_eq]
      -- `ℓE` is `ℓ` retyped, and the tangent space of `F` is only definitionally `F`.
      rfl
    rw [hcomp]
    calc ‖ℓE (mfderiv% (extChartAt I x) (γ s) v)‖ₑ
        = ‖ℓ ((T.symmL ℝ x ∘L T.continuousLinearMapAt ℝ (γ s)) v)‖ₑ := by
          -- At the base point the inverse trivialization is the identity, and at `γ s` the
          -- trivialization is the derivative of the chart; both identifications, and `ℓE = ℓ`,
          -- hold only up to the definitional equality `TangentSpace I x = E`.
          rw [ContinuousLinearMap.comp_apply,
            TangentBundle.continuousLinearMapAt_trivializationAt (hmem s hs).1,
            TangentBundle.symmL_trivializationAt (mem_chart_source H x),
            mfderivWithin_range_extChartAt_symm]
          rfl
      _ ≤ ‖ℓ‖ₑ * (‖T.symmL ℝ x ∘L T.continuousLinearMapAt ℝ (γ s)‖ₑ * ‖v‖ₑ) :=
          (ℓ.le_opENorm _).trans (by gcongr; exact ContinuousLinearMap.le_opENorm _ _)
      _ ≤ ‖ℓ‖ₑ * (ENNReal.ofReal r * ‖v‖ₑ) := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hmem s hs).2
      _ = (r.toNNReal * ‖ℓ‖₊ : ℝ≥0) * ‖v‖ₑ := by
          rw [ENNReal.coe_mul, mul_comm (r.toNNReal : ℝ≥0∞), mul_assoc]
          rfl
  have key := enorm_sub_le_mul_pathELength hab (hγ.mdifferentiableOn one_ne_zero) hf hfdiff hC
  have hsub : f (γ b) - f (γ a) = ℓ (extChartAt I x (γ b) - extChartAt I x (γ a)) :=
    (map_sub ℓ _ _).symm
  rw [hsub, ENNReal.coe_mul] at key
  exact key

/-- **A map with bounded differential is Lipschitz for the Riemannian distance.** If a `C¹` map
`f` to a real normed space stretches every tangent vector by a factor at most `C ≠ 0`, then the
distance between the images of two points is at most `C` times their Riemannian distance. The
condition `C ≠ 0` cannot be dropped: a locally constant map has zero differential, while points of
different components are at infinite Riemannian distance and `0 * ∞ = 0`. -/
theorem edist_le_mul_riemannianEDist {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {C : ℝ≥0} (hC0 : C ≠ 0)
    (hC : ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ₑ ≤ C * ‖v‖ₑ) (x y : M) :
    edist (f x) (f y) ≤ C * riemannianEDist I x y := by
  have hC0' : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC0
  -- Every `C¹` path from `x` to `y` has length at least `edist (f x) (f y) / C`.
  have key : edist (f x) (f y) / C ≤ riemannianEDist I x y := by
    refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    have h := enorm_sub_le_mul_pathELength zero_le_one (hγ.mdifferentiableOn one_ne_zero)
      (hf.comp_contMDiffOn hγ) (fun t _ ↦ (hf (γ t)).mdifferentiableAt one_ne_zero)
      fun t _ ↦ hC _ _
    rw [hγ0, hγ1, ← eDist_eq_eNorm_sub, edist_comm] at h
    exact ENNReal.div_le_of_le_mul' h
  calc edist (f x) (f y) = C * (edist (f x) (f y) / C) :=
        (ENNReal.mul_div_cancel hC0' ENNReal.coe_ne_top).symm
    _ ≤ C * riemannianEDist I x y := by gcongr

/-- **A map with bounded differential is Lipschitz for finite Riemannian distances.** If a `C¹` map
`f` to a real normed space stretches every tangent vector by a factor at most `C`, then
`‖f x - f y‖ ≤ C d(x, y)` whenever the Riemannian distance `d(x, y)` is finite. (For a continuous
metric, this is exactly when `y` lies in the connected component of `x`.) Unlike
`TauCeti.Manifold.edist_le_mul_riemannianEDist`, the constant `C` may vanish, since the distance is
finite. -/
theorem norm_sub_le_mul_toReal_riemannianEDist {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {C : ℝ≥0}
    (hC : ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ ≤ C * ‖v‖) {x y : M}
    (hxy : riemannianEDist I x y ≠ ⊤) :
    ‖f x - f y‖ ≤ C * (riemannianEDist I x y).toReal := by
  set d := (riemannianEDist I x y).toReal
  -- For every nonzero bound `K ≥ C`, this is `edist_le_mul_riemannianEDist` in real numbers.
  have key : ∀ K : ℝ≥0, C ≤ K → K ≠ 0 → ‖f x - f y‖ ≤ K * d := fun K hCK hK0 ↦ by
    have hKe : ∀ z (v : TangentSpace I z), ‖mvfderiv I f z v‖ₑ ≤ K * ‖v‖ₑ := fun z v ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal ((hC z v).trans (by gcongr))
    rw [← dist_eq_norm, dist_edist, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hxy)
      (edist_le_mul_riemannianEDist hf hK0 hKe x y)
  -- Letting `K` decrease to `C` gives the bound with `C`, also when `C = 0`.
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hε : 0 < δ / (d + 1) := by positivity
  have h := key (C + (δ / (d + 1)).toNNReal) le_self_add
    ((Real.toNNReal_pos.2 hε).trans_le le_add_self).ne'
  rw [NNReal.coe_add, Real.coe_toNNReal _ hε.le, add_mul] at h
  have hδd : δ / (d + 1) * d < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **A lower bound for the distance.** If `‖du‖ ≤ 1` on an open set `U`, then the
Riemannian distance from `x` to any point `y` is at least the smaller of `dist (u x) (u y)` and the
distance from `x` to the complement of `U`: a curve from `x` to `y` either stays in `U`, or first
reaches the complement. No completeness is assumed. -/
theorem min_edist_le_riemannianEDist {u : M → F} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, F) 1 u U)
    (hdu : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I u x v‖ ≤ ‖v‖) (x y : M) :
    min (edist (u x) (u y)) (⨅ z ∈ Uᶜ, riemannianEDist I x z) ≤ riemannianEDist I x y := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  by_cases hmaps : MapsTo γ (Icc 0 1) U
  · refine (min_le_left _ _).trans ?_
    have h := enorm_sub_le_mul_pathELength zero_le_one (hγ.mdifferentiableOn one_ne_zero)
      (hu.comp hγ hmaps)
      (fun t ht ↦ (hu.contMDiffAt (hU.mem_nhds (hmaps ht))).mdifferentiableAt one_ne_zero)
      (C := 1) (fun t ht ↦ by
        have hv := hdu _ (hmaps ht) (mfderiv[Icc 0 1] γ t 1)
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hv
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
        -- The norm on `TangentSpace 𝓘(ℝ, F) (u (γ t))` is by definition the norm of `F`, so
        -- `fromTangentSpace` preserves it definitionally.
        exact ENNReal.ofReal_le_ofReal hv)
    rwa [h0, h1, ← eDist_eq_eNorm_sub, edist_comm, ENNReal.coe_one, one_mul] at h
  · simp only [MapsTo, not_forall] at hmaps
    obtain ⟨t, ht, hγt⟩ := hmaps
    calc min (edist (u x) (u y)) (⨅ z ∈ Uᶜ, riemannianEDist I x z)
        ≤ riemannianEDist I x (γ t) := (min_le_right _ _).trans (iInf₂_le (γ t) hγt)
      _ ≤ pathELength I γ 0 t :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht.2

end Path

section LocalComparison

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- Near the chart center, every pair of points satisfies the sharp upper distance distortion
bound measured by a continuous linear map on the tangent space at the center. -/
theorem exists_open_enorm_apply_extChartAt_sub_le [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) {r : ℝ} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U,
      ∀ ℓ : TangentSpace I x →L[ℝ] F,
        ‖ℓ (extChartAt I x z - extChartAt I x y)‖ₑ ≤ ENNReal.ofReal r * ‖ℓ‖ₑ * edist y z := by
  have hu : {y | y ∈ (chartAt H x).source ∧
      ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) x).symmL ℝ x ∘L
        (trivializationAt E (fun x : M ↦ TangentSpace I x) x).continuousLinearMapAt ℝ y‖ < r}
      ∈ 𝓝 x :=
    inter_mem (chart_source_mem_nhds H x)
      (eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : M ↦ TangentSpace I x) x hr)
  -- Points at Riemannian distance less than `c` from `x` lie in this good neighbourhood.
  obtain ⟨C, hC, hCu⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I hu
  let c := min C 1
  have hc : 0 < c := lt_min hC zero_lt_one
  have hcfin : c ≠ ⊤ := ((min_le_right C 1).trans_lt ENNReal.one_lt_top).ne
  have hcu {y : M} (hy : Manifold.riemannianEDist I x y < c) :=
    hCu (hy.trans_le (min_le_left C 1))
  have hc2 : 0 < c / 2 := ENNReal.div_pos hc.ne' (by norm_num)
  have hc4 : 0 < c / 2 / 2 := ENNReal.div_pos hc2.ne' (by norm_num)
  refine ⟨Metric.eball x (c / 2 / 2), Metric.isOpen_eball, ?_, ?_⟩
  · exact Metric.mem_eball_self hc4
  intro y hy z hz ℓ
  have hy' : Manifold.riemannianEDist I x y < c / 2 / 2 := by
    rw [← IsRiemannianManifold.out (I := I), edist_comm]
    exact hy
  have hz' : Manifold.riemannianEDist I x z < c / 2 / 2 := by
    rw [← IsRiemannianManifold.out (I := I), edist_comm]
    exact hz
  have hyz : Manifold.riemannianEDist I y z < c / 2 := by
    calc
      _ ≤ Manifold.riemannianEDist I y x + Manifold.riemannianEDist I x z :=
        Manifold.riemannianEDist_triangle
      _ < c / 2 / 2 + c / 2 / 2 := by
        have hyx : Manifold.riemannianEDist I y x < c / 2 / 2 := by
          rwa [Manifold.riemannianEDist_comm]
        exact ENNReal.add_lt_add hyx hz'
      _ = c / 2 := ENNReal.add_halves _
  -- A short path between two points of the ball remains in the good neighbourhood.
  have hδ : ∀ δ, Manifold.riemannianEDist I y z < δ → δ ≤ c / 2 →
      ‖ℓ (extChartAt I x z - extChartAt I x y)‖ₑ ≤ ENNReal.ofReal r * ‖ℓ‖ₑ * δ := by
    intro δ hyδ hδc
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hyδ zero_lt_one
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ _ := fun s hs ↦ hcu <|
      calc
        Manifold.riemannianEDist I x (γ s) ≤ Manifold.riemannianEDist I x y +
            Manifold.riemannianEDist I y (γ s) := Manifold.riemannianEDist_triangle
        _ ≤ c / 2 / 2 + Manifold.pathELength I γ 0 s :=
          add_le_add hy'.le (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl hs.1)
        _ ≤ c / 2 / 2 + Manifold.pathELength I γ 0 1 :=
          add_le_add_right (Manifold.pathELength_mono le_rfl hs.2) _
        _ < c / 2 / 2 + c / 2 := ENNReal.add_lt_add_left (by finiteness) (hlen.trans_le hδc)
        _ ≤ c := by
          calc
            c / 2 / 2 + c / 2 ≤ c / 2 + c / 2 := by
              apply add_le_add_left
              calc
                c / 2 / 2 ≤ c / 2 / 2 + c / 2 / 2 := le_self_add
                _ = c / 2 := ENNReal.add_halves _
            _ = c := ENNReal.add_halves c
    have key := ℓ.enorm_apply_extChartAt_sub_le_mul_pathELength zero_le_one hγ.contMDiffOn
      (fun s hs ↦ ⟨(hmem s hs).1, (hmem s hs).2.le⟩)
    rw [hγ0, hγ1] at key
    exact key.trans (by gcongr)
  -- Letting `δ` decrease to the distance gives the claim.
  rw [IsRiemannianManifold.out (I := I) y z]
  have : (𝓝[>] (Manifold.riemannianEDist I y z)).NeBot := nhdsGT_neBot_of_exists_gt ⟨c / 2, hyz⟩
  have hlim : Tendsto (fun δ ↦ ENNReal.ofReal r * ‖ℓ‖ₑ * δ)
      (𝓝[>] (Manifold.riemannianEDist I y z))
      (𝓝 (ENNReal.ofReal r * ‖ℓ‖ₑ * Manifold.riemannianEDist I y z)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr (by finiteness))).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hyz] with δ hδmem using hδ δ hδmem.1 hδmem.2.le

/-- **Sharp local Lipschitz bound for the extended chart.** For `r > 1`, near `x` every continuous
linear map `ℓ` from `T_x M` to a real normed space, read in the extended chart at `x`, is
`(r ‖ℓ‖)`-Lipschitz at `x` for the Riemannian distance. -/
theorem eventually_enorm_apply_extChartAt_sub_le [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, ∀ ℓ : TangentSpace I x →L[ℝ] F,
      ‖ℓ (extChartAt I x y - extChartAt I x x)‖ₑ ≤ ENNReal.ofReal r * ‖ℓ‖ₑ * edist x y := by
  obtain ⟨U, hU, hxU, h⟩ := exists_open_enorm_apply_extChartAt_sub_le (I := I) (F := F) x hr
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact h x hxU y hy

/-- For every `r > 1`, the chart coordinates transferred to the tangent space at their center
are `r`-Lipschitz on an open neighborhood of the center. The target uses the Riemannian norm. -/
theorem exists_open_lipschitzOnWith_extChartAt_tangentSpace [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith r
      (fun y ↦ (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x
        (extChartAt I x y)) U := by
  obtain ⟨U, hU, hxU, h⟩ := exists_open_enorm_apply_extChartAt_sub_le
    (I := I) (F := TangentSpace I x) x (NNReal.one_lt_coe.2 hr)
  refine ⟨U, hU, hxU, fun y hy z hz ↦ ?_⟩
  let T := (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x
  rw [edist_comm, eDist_eq_eNorm_sub, ← map_sub]
  have hb := h y hy z hz (ContinuousLinearMap.id ℝ (TangentSpace I x))
  have hT (v : E) :
      (ContinuousLinearMap.id ℝ (TangentSpace I x)) v = T v :=
    (symmL_trivializationAt_self (I := I) x v).symm
  rw [hT, ENNReal.ofReal_coe_nnreal] at hb
  refine hb.trans ?_
  have hid : ‖ContinuousLinearMap.id ℝ (TangentSpace I x)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
  calc
    _ ≤ (r : ℝ≥0∞) * 1 * edist y z := by gcongr
    _ = _ := by rw [mul_one]

/-- The extended chart is Lipschitz into its model norm on an open neighborhood of its center
for the induced extended Riemannian distance. -/
theorem exists_open_lipschitzOnWith_extChartAt [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt I x) U := by
  obtain ⟨U, hU, hxU, h⟩ :=
    exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) x one_lt_two
  let L := (trivializationAt E (fun z : M ↦ TangentSpace I z) x).continuousLinearMapAt ℝ x
  refine ⟨U, hU, hxU, ‖L‖₊ * 2, ?_⟩
  simpa only [Function.comp_def, L, Trivialization.continuousLinearMapAt_symmL _
    (FiberBundle.mem_baseSet_trivializationAt' x)] using L.lipschitzWith.comp_lipschitzOnWith h

/-- An extended chart is locally Lipschitz on its source for the extended Riemannian distance.
This holds for any model with corners, including at boundary and corner points of the manifold,
and needs no boundarylessness assumption. -/
theorem locallyLipschitzOn_extChartAt [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (x : M) :
    LocallyLipschitzOn (extChartAt I x).source (extChartAt I x) := by
  intro q hq
  obtain ⟨U, hU, hqU, K, hK⟩ := exists_open_lipschitzOnWith_extChartAt (I := I) q
  let c := extChartAt I q
  have hV : U ∩ c.source ∈ 𝓝 q := inter_mem (hU.mem_nhds hqU) (extChartAt_source_mem_nhds q)
  -- For `γ := id`, `f ∘ id` reduces to `f` and `extChartAt I q` is `(chartAt H q).extend I`.
  exact (hK.mono inter_subset_left).exists_lipschitzOnWith_comp_of_extend (e := chartAt H q)
    (I := I) (γ := id) (f := extChartAt I x) hq (mem_nhdsWithin_of_mem_nhds hV) (fun _ hy ↦ hy.2)
    (contDiffWithinAt_ext_coord_change x q (c.mem_symm_trans_source (mem_extChartAt_source q) hq))

/-- The ambient distance is bounded by `r` times the distance in the tangent norm of the
chart center, for every pair in a neighborhood of that center. -/
theorem exists_open_edist_le_mul_edist_extChartAt_tangentSpace [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U,
      edist y z ≤ (r : ℝ≥0∞) *
        edist ((trivializationAt E (fun w : M ↦ TangentSpace I w) x).symmL ℝ x (extChartAt I x y))
          ((trivializationAt E (fun w : M ↦ TangentSpace I w) x).symmL ℝ x (extChartAt I x z)) := by
  -- Follow Mathlib's inverse-chart segment proof of
  -- `eventually_riemannianEDist_le_edist_extChartAt`, using the center's tangent norm.
  let T := trivializationAt E (fun w : M ↦ TangentSpace I w) x
  let A := T.continuousLinearMapAt ℝ x
  let W := extChartAt I x
  have hbd : ∀ᶠ v in 𝓝[range I] (W x),
      ‖mfderiv[range I] W.symm v ∘L A‖ < (r : ℝ) := by
    have hF := eventually_norm_symmL_trivializationAt_comp_self_lt E
      (fun w : M ↦ TangentSpace I w) x (NNReal.one_lt_coe.2 hr)
    have hc : ContinuousAt W.symm (W x) := continuousAt_extChartAt_symm x
    have hcenter : W.symm (W x) = x := extChartAt_to_inv x
    have ht : Tendsto W.symm (𝓝[range I] (W x)) (𝓝 x) := by
      have h : Tendsto W.symm (𝓝[range I] (W x)) (𝓝 (W.symm (W x))) :=
        hc.continuousWithinAt
      rwa [hcenter] at h
    filter_upwards [ht.eventually hF, extChartAt_target_mem_nhdsWithin x] with v hv hvW
    have hvsrc : W.symm v ∈ (chartAt H x).source :=
      (extChartAt_source I x).symm ▸ W.map_target hvW
    have hder := TangentBundle.symmL_trivializationAt (I := I) hvsrc
    have hv' : extChartAt I x (W.symm v) = v := W.right_inv hvW
    rw [hv'] at hder
    rw [← hder]
    exact hv
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0,
      Metric.ball (W x) ε ∩ range I ⊆
        W.target ∩ {v | ‖mfderiv[range I] W.symm v ∘L A‖ < (r : ℝ)} :=
    Metric.mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hbd)
  have hW : W ⁻¹' (Metric.ball (W x) ε ∩ range I) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hε)
  obtain ⟨U, hU, hUopen, hxU⟩ :=
    mem_nhds_iff.1 (inter_mem hW (chart_source_mem_nhds H x))
  refine ⟨U, hUopen, hxU, fun y hy z hz ↦ ?_⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) (W y) (W z)
  let γ := W.symm ∘ η
  have hη : Icc (0 : ℝ) 1 ⊆ η ⁻¹'
      (W.target ∩ {v | ‖mfderiv[range I] W.symm v ∘L A‖ < (r : ℝ)}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap,
      η]
    exact (((convex_ball _ _).inter I.convex_range).segment_subset
      (hU hy).1 (hU hz).1).trans hεU
  simp only [preimage_inter, subset_inter_iff] at hη
  have hηsmooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγsmooth : CMDiff[Icc 0 1] 1 γ := (contMDiffOn_extChartAt_symm x).comp hηsmooth hη.1
  have hγ₀ : γ 0 = y := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, W, (hU hy).2]
  have hγ₁ : γ 1 = z := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, W, (hU hz).2]
  rw [IsRiemannianManifold.out (I := I)]
  refine (Manifold.riemannianEDist_le_pathELength hγsmooth hγ₀ hγ₁ zero_le_one).trans ?_
  -- The inverse-chart segment has constant frozen coordinate velocity.
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hnorm (v : E) : A (T.symmL ℝ x v) = v := by
    dsimp only [A]
    exact (continuousLinearMapAt_trivializationAt_self (I := I) x _).trans
      (symmL_trivializationAt_self (I := I) x _)
  refine le_trans (b := ∫⁻ _ in Icc (0 : ℝ) 1,
    (r : ℝ≥0∞) * ‖T.symmL ℝ x (W z - W y)‖ₑ) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    have hcomp : mfderiv[Icc 0 1] γ t =
        mfderiv[range I] W.symm (η t) ∘L mfderiv[Icc 0 1] η t := by
      apply mfderivWithin_comp
      · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
      · exact hηsmooth.mdifferentiableOn one_ne_zero t ht
      · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one t ht
    have hvel : mfderiv[Icc 0 1] η t 1 = W z - W y := by
      rw [mfderivWithin_eq_fderivWithin]
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
        (ContinuousAffineMap.differentiableAt _)]
      -- Both tangent spaces of the normed model carry its original normed-space structure.
      change fderiv ℝ η t 1 = W z - W y
      simp [η]
    rw [hcomp, ContinuousLinearMap.comp_apply, hvel]
    have hvelA := hnorm (W z - W y)
    conv_lhs => rw [← hvelA]
    rw [← ContinuousLinearMap.comp_apply]
    have hv : ‖mfderiv[range I] W.symm (η t) ∘L A‖ₑ ≤ (r : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hη.2 ht).le
    exact ((mfderiv[range I] W.symm (η t) ∘L A).le_opENorm _).trans (mul_le_mul' hv le_rfl)
  · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ]
    simp only [univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [map_sub, ← eDist_eq_eNorm_sub, edist_comm]

/-- The inverse of an extended chart is locally Lipschitz on the chart target, from the norm
distance of the model space to the extended Riemannian distance. As for the chart itself
(`TauCeti.Manifold.locallyLipschitzOn_extChartAt`), this holds for any model with corners, including
at boundary and corner points of the manifold. -/
theorem locallyLipschitzOn_extChartAt_symm [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (x : M) :
    LocallyLipschitzOn (extChartAt I x).target (extChartAt I x).symm := by
  intro z hz
  let q := (extChartAt I x).symm z
  -- Near `q` the distance is controlled by the coordinates at `q`, which are a `C¹` function of
  -- those at `x`.
  obtain ⟨U, hU, hqU, h⟩ :=
    exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) q one_lt_two
  let T := (trivializationAt E (fun w : M ↦ TangentSpace I w) q).symmL ℝ q
  have he : ContDiffWithinAt ℝ 1 (extChartAt I q ∘ (extChartAt I x).symm) (range I) z :=
    contDiffWithinAt_ext_coord_change q x (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨hz, mem_extChartAt_source q⟩)
  obtain ⟨L, W, hW, hL⟩ := he.exists_lipschitzOnWith I.convex_range
  refine ⟨2 * (‖T‖₊ * L), (extChartAt I x).symm ⁻¹' U ∩ W,
    inter_mem ((continuousOn_extChartAt_symm x z hz) (hU.mem_nhds hqU))
      (nhdsWithin_mono z (extChartAt_target_subset_range x) hW), fun a ha b hb ↦ ?_⟩
  refine (h _ ha.1 _ hb.1).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (T.lipschitzWith.comp_lipschitzOnWith hL ha.2 hb.2) _

/-- For every `r > 1`, on an open neighborhood of the chart center inside the chart source, the
chart taking values in the tangent space at the center is `r`-Lipschitz, and it has a left inverse
that is `r`-Lipschitz on its image. The tangent space carries the Riemannian norm at the center. -/
theorem exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn
    [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) {r : ℝ≥0} (hr : 1 < r) :
    let c : M → TangentSpace I x := fun y ↦
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      LipschitzOnWith r c U ∧ ∃ g, LeftInvOn g c U ∧ LipschitzOnWith r g (c '' U) := by
  intro c
  obtain ⟨U, hU, hxU, hforward⟩ :=
    exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) x hr
  obtain ⟨V, hV, hxV, hreverse⟩ :=
    exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) x hr
  let W := U ∩ V ∩ (extChartAt I x).source
  have hgc : LeftInvOn (extChartAt I x).symm c W := fun y hy ↦ by
    simp only [c, symmL_trivializationAt_self (I := I) x, (extChartAt I x).left_inv hy.2]
  have ha : AntilipschitzWith r (W.domRestrict c) := fun y z ↦
    hreverse y y.property.1.2 z z.property.1.2
  refine ⟨W, (hU.inter hV).inter (isOpen_extChartAt_source x),
    ⟨⟨hxU, hxV⟩, mem_extChartAt_source x⟩, inter_subset_right,
    hforward.mono fun y hy ↦ hy.1.1, (extChartAt I x).symm, hgc, ?_⟩
  refine lipschitzOnWith_iff_restrict.2 (ha.to_rightInvOn' ?_ hgc.rightInvOn_image)
  rintro _ ⟨y, hy, rfl⟩
  rwa [hgc hy]

/-- Local bi-Lipschitz comparison between `extChartAt I p` and `Manifold.riemannianEDist I`. -/
theorem exists_open_biLipschitz_extChartAt_riemannianEDist
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {p q : M} (hq : q ∈ (extChartAt I p).source) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ W, ∀ z ∈ W,
        ENNReal.ofReal (C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖) ≤
          Manifold.riemannianEDist I y z ∧
        Manifold.riemannianEDist I y z ≤
          ENNReal.ofReal (C * ‖extChartAt I p y - extChartAt I p z‖) := by
  let _ : PseudoEMetricSpace M := .ofRiemannianMetric I M
  obtain ⟨K₁, U₁, hU₁, hL₁⟩ := locallyLipschitzOn_extChartAt (I := I) p hq
  obtain ⟨K₂, V₂, hV₂, hL₂⟩ := locallyLipschitzOn_extChartAt_symm (I := I) p
    ((extChartAt I p).map_source hq)
  have hU₁' : U₁ ∈ 𝓝 q := by
    rwa [nhdsWithin_eq_nhds.2 (extChartAt_source_mem_nhds' hq)] at hU₁
  rw [nhdsWithin_extChartAt_target_eq' hq] at hV₂
  have hV₂' : extChartAt I p ⁻¹' V₂ ∈ 𝓝 q :=
    extChartAt_preimage_mem_nhds_of_mem_nhdsWithin hq hV₂
  obtain ⟨W, hWsub, hWopen, hqW⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem (inter_mem hU₁' hV₂') (extChartAt_source_mem_nhds' hq))
  let C : ℝ := max 1 (max (K₁ : ℝ) (K₂ : ℝ))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  refine ⟨W, hWopen, hqW, hWsub.trans inter_subset_right, C, hC1, fun y hy z hz ↦ ?_⟩
  have hfwd := hL₁ (hWsub hy).1.1 (hWsub hz).1.1
  have hrev := hL₂ (hWsub hy).1.2 (hWsub hz).1.2
  rw [(extChartAt I p).left_inv (hWsub hy).2, (extChartAt I p).left_inv (hWsub hz).2] at hrev
  rw [eDist_eq_eNorm_sub, eNorm_eq_nnNorm] at hfwd hrev
  have hK₁C' : (K₁ : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_eq_coe_nnreal hCpos.le]
    exact_mod_cast ((le_max_left (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right 1 _))
  have hK₂C' : (K₂ : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_eq_coe_nnreal hCpos.le]
    exact_mod_cast ((le_max_right (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right 1 _))
  refine ⟨?_, ?_⟩
  · have hle : ENNReal.ofReal ‖extChartAt I p y - extChartAt I p z‖ ≤
        ENNReal.ofReal C * Manifold.riemannianEDist I y z := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
      exact hfwd.trans (mul_le_mul' hK₁C' le_rfl)
    rw [ENNReal.ofReal_mul' (norm_nonneg _), ENNReal.ofReal_inv_of_pos hCpos,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hCpos).ne' ENNReal.ofReal_ne_top]
    exact hle
  · rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    exact hrev.trans (mul_le_mul' hK₂C' le_rfl)

/-- Local bi-Lipschitz comparison between `extChartAt I p` and an extended pseudometric agreeing
with `Manifold.riemannianEDist I` at distances `< ε`. -/
theorem exists_open_biLipschitz_extChartAt_edist
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hd : ∀ x y : M, edist x y < ε → edist x y = Manifold.riemannianEDist I x y)
    {p q : M} (hq : q ∈ (extChartAt I p).source) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ W, ∀ z ∈ W,
        ENNReal.ofReal (C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖) ≤ edist y z ∧
        edist y z ≤ ENNReal.ofReal (C * ‖extChartAt I p y - extChartAt I p z‖) := by
  obtain ⟨W₀, hW₀open, hqW₀, hW₀sub, C, hC1, hbi⟩ :=
    exists_open_biLipschitz_extChartAt_riemannianEDist (I := I) hq
  let c : ℝ≥0∞ := min ε 1
  have hc : 0 < c := lt_min hε zero_lt_one
  have hc2 : 0 < c / 2 := ENNReal.div_pos hc.ne' (by norm_num)
  refine ⟨W₀ ∩ Metric.eball q (c / 2), hW₀open.inter Metric.isOpen_eball,
    ⟨hqW₀, Metric.mem_eball_self hc2⟩, inter_subset_left.trans hW₀sub,
    C, hC1, fun y hy z hz ↦ ?_⟩
  have hedist_lt : edist y z < ε := by
    calc edist y z ≤ edist y q + edist z q := edist_triangle_right y z q
      _ < c / 2 + c / 2 := ENNReal.add_lt_add (Metric.mem_eball.1 hy.2) (Metric.mem_eball.1 hz.2)
      _ = c := ENNReal.add_halves c
      _ ≤ ε := min_le_left ε 1
  rw [hd y z hedist_lt]
  exact hbi y hy.1 z hz.1

/-- Local bi-Lipschitz comparison between `extChartAt I p` and a pseudometric agreeing with
`Manifold.riemannianEDist I` at distances `< ε`. -/
theorem exists_open_biLipschitz_extChartAt_dist
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ x y : M, dist x y < ε → edist x y = Manifold.riemannianEDist I x y)
    {p q : M} (hq : q ∈ (extChartAt I p).source) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖ := by
  obtain ⟨W, hWo, hqW, hWs, C, hC1, hbi⟩ :=
    exists_open_biLipschitz_extChartAt_edist (I := I) (ENNReal.ofReal_pos.2 hε)
      (fun x y hxy ↦ hd x y (by
        rw [edist_dist] at hxy
        exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hxy))
      hq
  refine ⟨W, hWo, hqW, hWs, C, hC1, fun y hy z hz ↦ ?_⟩
  obtain ⟨hlo, hup⟩ := hbi y hy z hz
  rw [edist_dist] at hlo hup
  exact ⟨(ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hlo,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hup⟩

/-- An extended pseudometric agreeing with `Manifold.riemannianEDist I` at distances `< ε` (for
some `ε > 0`) makes every extended chart locally bi-Lipschitz. -/
theorem locallyBiLipschitzExtChart_of_edist
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hd : ∀ x y : M, edist x y < ε → edist x y = Manifold.riemannianEDist I x y) :
    I.LocallyBiLipschitzExtChart M :=
  (I.locallyBiLipschitzExtChart_iff M).2 fun _ _ hq ↦
    let ⟨W, hWo, hqW, hWs, C, hC1, hbi⟩ :=
      exists_open_biLipschitz_extChartAt_edist (I := I) hε hd hq
    ⟨W, hWo, hqW, hWs, C, zero_lt_one.trans_le hC1, hbi⟩

end LocalComparison

section Ball

open Metric

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- **Lipschitz bound from the centre of a ball.** A map `f` into a real normed space which is
`C¹` on the open ball `B(p, r)` and whose differential at points of the ball stretches tangent
vectors by at most `K` satisfies `‖f x - f p‖ ≤ K d(p, x)` on the ball.

Adapted from Giada Franz's verified `ForTauCeti` formalization. The path bound uses
`TauCeti.Manifold.enorm_sub_le_mul_pathELength`. -/
theorem norm_sub_le_mul_dist_of_mem_ball {f : M → F} {p x : M} {r K : ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f (ball p r)) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ ball p r, ∀ v : TangentSpace I y, ‖mvfderiv I f y v‖ ≤ K * ‖v‖)
    (hx : x ∈ ball p r) : ‖f x - f p‖ ≤ K * dist p x := by
  have key : ∀ s, dist p x < s → s < r → ‖f x - f p‖ ≤ K * s := by
    intro s hs hsr
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I hs
    have hball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p r := fun t ht ↦
      ball_subset_ball hsr.le (mem_ball_of_pathELength_lt hγ hγ0 hlen ht)
    have hfγ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, F) 1 f (γ t) := fun t ht ↦
      hf.contMDiffAt (isOpen_ball.mem_nhds (hball t ht))
    have h := enorm_sub_le_mul_pathELength zero_le_one (hγ.mdifferentiableOn one_ne_zero)
      (fun t ht ↦ (hfγ t ht).comp_contMDiffWithinAt t (hγ t ht))
      (fun t ht ↦ (hfγ t ht).mdifferentiableAt one_ne_zero) (C := NNReal.mk K hK0) (fun t ht ↦ by
        -- Compare real norms: the canonical identification from the tangent space of `F`
        -- preserves them, so `mvfderiv` and `mfderiv` give definitionally equal bounds.
        simpa only [← ofReal_norm, ENNReal.ofReal_mul hK0,
          ENNReal.ofReal_eq_coe_nnreal hK0] using! ENNReal.ofReal_le_ofReal (hK _ (hball t ht) _))
    rw [hγ0, hγ1] at h
    have h' : ‖f x - f p‖ₑ ≤ ENNReal.ofReal (K * s) := by
      refine h.trans ?_
      simpa only [ENNReal.ofReal_mul hK0, ENNReal.ofReal_eq_coe_nnreal hK0] using
        mul_le_mul_right hlen.le (ENNReal.ofReal K)
    rw [← ofReal_norm] at h'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (dist_nonneg.trans hs.le))).1 h'
  have hlim : Tendsto (fun s : ℝ ↦ K * s) (𝓝[>] (dist p x)) (𝓝 (K * dist p x)) :=
    ((continuous_const_mul K).tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  have hxr : dist p x < r := by rwa [dist_comm, ← mem_ball]
  filter_upwards [Ioo_mem_nhdsGT hxr]
    with s hs
  exact key s hs.1 hs.2

end Ball

section Centre

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The extended chart is Lipschitz at its centre.** Near `x`, the extended chart at `x` moves
each point `y` at most a constant times `dist x y` away from the image of `x`. -/
theorem exists_eventually_dist_extChartAt_le_mul_dist (x : M) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x, dist (extChartAt I x x) (extChartAt I x y) ≤ C * dist x y := by
  obtain ⟨U, hU, hx, C, hC⟩ := exists_open_lipschitzOnWith_extChartAt (I := I) x
  refine ⟨C, ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hC.dist_le_mul _ hx _ hy

/-- **The inverse extended chart is Lipschitz at the centre.** Near `x`, the distance from `x` to
`y` is at most a constant times the distance between their images under the extended chart at
`x`. -/
theorem exists_eventually_dist_le_mul_dist_extChartAt (x : M) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x, dist x y ≤ C * dist (extChartAt I x x) (extChartAt I x y) := by
  obtain ⟨C, -, hC⟩ := eventually_riemannianEDist_le_edist_extChartAt I x
  refine ⟨C, hC.mono fun y hy ↦ ?_⟩
  rw [← IsRiemannianManifold.out (I := I)] at hy
  simpa [edist_dist, ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) hy

end Centre

section Coordinates

open scoped ContDiff

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Smooth functions controlling the distance.** Near every point `p` of a Riemannian manifold
there are `dim M` globally defined smooth functions `uᵢ` and a constant `C` with
`dist a b ^ 2 ≤ C ∑ᵢ (uᵢ b - uᵢ a) ^ 2` for all `a, b` near `p`. They are the coordinates of the
chart at `p`, cut off by a smooth bump function. -/
theorem exists_contMDiff_forall_dist_sq_le (p : M) :
    ∃ W ∈ 𝓝 p, ∃ C ≥ 0, ∃ u : Fin (Module.finrank ℝ E) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i)) ∧
      ∀ a ∈ W, ∀ b ∈ W, dist a b ^ 2 ≤ C * ∑ i, (u i b - u i a) ^ 2 := by
  let φ := extChartAt I p
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) p
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let N : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖
  obtain ⟨K, t, ht, hK⟩ := locallyLipschitzOn_extChartAt_symm (I := I) p (mem_extChartAt_target p)
  -- On this neighbourhood `g` is the chart, whose inverse is Lipschitz.
  have hW : {x | φ x ∈ t} ∩ (φ.source ∩ {x | g x = φ x}) ∈ 𝓝 p := by
    refine inter_mem ?_ (inter_mem (extChartAt_source_mem_nhds p) hg)
    rw [nhdsWithin_extChartAt_target_eq, ← map_extChartAt_nhds] at ht
    exact ht
  refine ⟨_, hW, (K * N) ^ 2, by positivity, fun i x ↦ e (g x) i, fun i ↦ ?_,
    fun a ⟨hat, has, hga⟩ b ⟨hbt, hbs, hgb⟩ ↦ ?_⟩
  · exact ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).comp (e : E →L[ℝ] _)).contMDiff.comp g.contMDiff
  · have hga : g a = φ a := hga
    have hgb : g b = φ b := hgb
    have h₁ : dist a b ≤ K * dist (φ a) (φ b) := by
      simpa only [φ, (extChartAt I p).left_inv has, (extChartAt I p).left_inv hbs] using
        hK.dist_le_mul _ hat _ hbt
    have h₂ : dist (φ a) (φ b) ≤ N * ‖e (g b) - e (g a)‖ := by
      rw [dist_comm, dist_eq_norm, ← hga, ← hgb, ← map_sub e]
      simpa using ContinuousLinearMap.le_opNorm
        (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) (e (g b - g a))
    calc dist a b ^ 2 ≤ (K * (N * ‖e (g b) - e (g a)‖)) ^ 2 := by
          gcongr
          exact h₁.trans (by gcongr)
      _ = (K * N) ^ 2 * ‖e (g b) - e (g a)‖ ^ 2 := by ring
      _ = _ := by simp [EuclideanSpace.norm_sq_eq]

end Coordinates

section ContMDiff

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y)] {f : M → N}

/-- A map between Riemannian manifolds is Lipschitz for the Riemannian distances on a
neighbourhood of each point at which it is `C¹`. This holds at boundary and corner points too. -/
theorem _root_.ContMDiffAt.exists_lipschitzOnWith {x : M} (hf : ContMDiffAt I J 1 f x) :
    ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t := by
  set c := extChartAt I x
  set d := extChartAt J (f x)
  -- Near `x`, `f` is read in the charts `c` at `x` and `d` at `f x` as the `C¹` map
  -- `h = d ∘ f ∘ c.symm` on the convex set `range I`. The chart `c` is Lipschitz near `x`, `h` is
  -- Lipschitz near `c x` within `range I`, and distances near `f x` are bounded by those of their
  -- images under `d`, read in the tangent norm at `f x`.
  have hh : ContDiffWithinAt ℝ 1 (d ∘ f ∘ c.symm) (range I) (c x) := (contMDiffAt_iff.1 hf).2
  obtain ⟨L, t, ht, hL⟩ := hh.exists_lipschitzOnWith I.convex_range
  have ht' : c ⁻¹' t ∈ 𝓝 x := Filter.mem_map.1 (by rwa [map_extChartAt_nhds])
  obtain ⟨K, V, hV, hK⟩ := locallyLipschitzOn_extChartAt (I := I) x (mem_extChartAt_source x)
  rw [nhdsWithin_eq_nhds.2 (extChartAt_source_mem_nhds x)] at hV
  obtain ⟨U, hU, hfxU, hUd⟩ :=
    exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := J) (f x) one_lt_two
  set T := (trivializationAt E' (fun y : N ↦ TangentSpace J y) (f x)).symmL ℝ (f x)
  have hfc : ContinuousAt f x := hf.continuousAt
  refine ⟨2 * ‖T‖₊ * L * K, V ∩ c.source ∩ c ⁻¹' t ∩ f ⁻¹' U,
    inter_mem (inter_mem (inter_mem hV (extChartAt_source_mem_nhds x)) ht')
      (hfc.preimage_mem_nhds (hU.mem_nhds hfxU)), ?_⟩
  rintro y ⟨⟨⟨hyV, hyc⟩, hyt⟩, hyU⟩ z ⟨⟨⟨hzV, hzc⟩, hzt⟩, hzU⟩
  have hdh (w : M) (hw : w ∈ c.source) : d (f w) = (d ∘ f ∘ c.symm) (c w) := by
    simp only [Function.comp_apply, c.left_inv hw]
  calc edist (f y) (f z) ≤ 2 * edist (T (d (f y))) (T (d (f z))) := hUd _ hyU _ hzU
    _ ≤ 2 * (‖T‖₊ * edist (d (f y)) (d (f z))) := by gcongr; exact T.lipschitzWith _ _
    _ ≤ 2 * (‖T‖₊ * (L * (K * edist y z))) := by
        rw [hdh y hyc, hdh z hzc]
        gcongr
        exact hL.edist_le_mul_of_le hyt hzt (hK hyV hzV)
    _ = (2 * ‖T‖₊ * L * K : ℝ≥0) * edist y z := by push_cast; ring

/-- A `C¹` map between Riemannian manifolds is locally Lipschitz for the Riemannian
distances. -/
theorem _root_.ContMDiff.locallyLipschitz (hf : ContMDiff I J 1 f) : LocallyLipschitz f :=
  fun x ↦ (hf x).exists_lipschitzOnWith

/-- A `C¹` map from a compact preconnected Riemannian manifold to a Riemannian manifold is
Lipschitz for the Riemannian distances. -/
theorem _root_.ContMDiff.exists_lipschitzWith [CompactSpace M] [PreconnectedSpace M]
    (hf : ContMDiff I J 1 f) : ∃ C, LipschitzWith C f := by
  obtain ⟨C, hC⟩ := hf.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact_isPreconnected isCompact_univ isPreconnected_univ
  exact ⟨C, lipschitzOnWith_univ.1 hC⟩

end ContMDiff

end Manifold
end TauCeti
