/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Seminorm.OpNorm
public import TauCeti.Geometry.Manifold.ExtChartAt.Image
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Norm
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.VectorBundle.Coordinates.Apply

/-!
# The norm of the differential of a map between manifolds

Let `M` and `N` carry families of norms `ν x` on `T_xM` and `ν' y` on `T_yN`, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as the differential
of a differentiable map or a weak differential of a Sobolev map. The function
`TauCeti.mfderivNorm ν ν' f Df`, written `‖Df‖` below, is `x ↦ ‖Df x‖`, the operator norm for `ν x`
and `ν' (f x)` (`Seminorm.opNorm`). For Riemannian metrics it is the operator norm of `Df x`
(`TauCeti.mfderivNorm_normSeminorm`). The norms need not come from an inner product, and `N` may be
modelled on a Banach space.

## Main results

* `TauCeti.mfderivNorm_mfderiv_eq_norm_mvfderiv`: for a map `f` from a Riemannian manifold into a
  normed space, `‖mfderiv f x‖` is the operator norm of `mvfderiv I f x`.
* `TauCeti.apply_le_mfderivNorm_mul`, `TauCeti.mfderivNorm_le_bound`: for compatible continuous
  tangent norms (`TauCeti.IsContinuousTangentNorm`), `‖Df x‖` bounds `Df x`, and it is the least
  such constant.
* `TauCeti.mfderivNorm_le_mul_mfderivNorm`: tangent norms comparable by factors `a` on the source
  and `b` on the target give values of `‖Df‖` comparable by the factor `a * b`.
* `TauCeti.mfderivNorm_comp_of_forall_eq`: postcomposing with norm-preserving linear maps leaves
  `‖Df‖` unchanged. `TauCeti.mfderivNorm_comp_le_mul`: postcomposing with linear maps bounded by `c`
  multiplies it by at most `c`.
* `TauCeti.mfderivNorm_comp_subtype_val`: `‖Df‖` restricts to open subsets of `M`.
* `TauCeti.mfderivNorm_eq_inCoordinates`, `TauCeti.mfderivNorm_extChartAt_symm`: in charts, `‖Df‖`
  is the operator norm of the chart expression of `Df` for the norms read in the tangent
  trivializations (`TauCeti.chartNorm`).
* `TauCeti.tendsto_opNorm_chartNorm`: that operator norm depends continuously on the points of
  `M` and `N` and on the linear map jointly.
* `TauCeti.exists_isOpen_bounds_mfderivNorm`: `‖Df‖` is locally comparable with the norm of the
  chart expression of `Df`.
* `ContMDiffAt.continuousAt_mfderivNorm`, `ContMDiff.continuous_mfderivNorm`: for `C¹` maps,
  `x ↦ ‖mfderiv f x‖` is continuous.
* `ContMDiffAt.continuousAt_norm_mfderiv`, `ContMDiff.continuous_norm_mfderiv`: the same for the
  operator norms of continuous Riemannian metrics.
* `ContMDiffAt.continuousAt_norm_mvfderiv`, `ContMDiff.continuous_norm_mvfderiv`: the same for the
  differential `mvfderiv I f` of a map into a normed space.
-/

public section

open Bundle Filter Set
open scoped Manifold NNReal Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

/-- The norm of a family `Df x : T_xM →L[ℝ] T_{f x}N` along `f`, for families of norms `ν` on the
tangent spaces of `M` and `ν'` on those of `N`: at `x`, the operator norm of `Df x` for the norms
`ν x` and `ν' (f x)`. -/
noncomputable def mfderivNorm (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x))
    (ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)) (f : M → N)
    (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) (x : M) : ℝ :=
  (ν x).opNorm (ν' (f x)) (Df x).toLinearMap

/-- Unfolding `TauCeti.mfderivNorm` at a point. -/
theorem mfderivNorm_apply (x : M) :
    mfderivNorm ν ν' f Df x = (ν x).opNorm (ν' (f x)) (Df x).toLinearMap := by rfl

/-- The norm of a family along `f` is nonnegative. -/
theorem mfderivNorm_nonneg (x : M) : 0 ≤ mfderivNorm ν ν' f Df x := Seminorm.opNorm_nonneg

/-- The norm of the zero family along `f` is zero. -/
@[simp]
theorem mfderivNorm_zero : mfderivNorm ν ν' f (fun _ ↦ 0) = 0 := funext fun _ ↦ Seminorm.opNorm_zero

/-- For the norms of Riemannian metrics on `M` and `N`, the norm of a family along `f` is the
pointwise operator norm `‖Df x‖`. -/
@[simp]
theorem mfderivNorm_normSeminorm
    [RiemannianBundle fun x : M ↦ TangentSpace I x] [RiemannianBundle fun y : N ↦ TangentSpace J y]
    (f : M → N) (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) (x : M) :
    mfderivNorm (fun x ↦ normSeminorm ℝ (TangentSpace I x))
      (fun y ↦ normSeminorm ℝ (TangentSpace J y)) f Df x = ‖Df x‖ :=
  Seminorm.opNorm_normSeminorm (Df x)

/-- For a map between normed spaces seen as manifolds over themselves, with their own norms on the
tangent spaces, the norm of a family along `f` is the pointwise operator norm. The tangent spaces
of `E` and `E'` are type synonyms of `E` and `E'`, so `show` reads `Df x` as a map `E →L[ℝ] E'`
without changing it. -/
theorem mfderivNorm_modelSpace (f : E → E')
    (Df : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E') (f x)) (x : E) :
    mfderivNorm (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E')) (fun _ ↦ normSeminorm ℝ E)
      (fun _ ↦ normSeminorm ℝ E') f Df x = ‖(show E →L[ℝ] E' from Df x)‖ :=
  Seminorm.opNorm_normSeminorm (V := E) (W := E') (Df x)

/-- For a map `f` into a normed space, with the Riemannian norms on the source and the norm of `E'`
on the target, the norm of the differential along `f` is the operator norm of `mvfderiv I f x`,
which is `mfderiv I 𝓘(ℝ, E') f x` composed with `NormedSpace.fromTangentSpace`. -/
theorem mfderivNorm_mfderiv_eq_norm_mvfderiv
    [RiemannianBundle fun x : M ↦ TangentSpace I x] (f : M → E') (x : M) :
    mfderivNorm (J := 𝓘(ℝ, E')) (fun x ↦ normSeminorm ℝ (TangentSpace I x))
      (fun _ ↦ normSeminorm ℝ E') f (fun x ↦ mfderiv I 𝓘(ℝ, E') f x) x = ‖mvfderiv I f x‖ := by
  refine (mfderivNorm_apply x).trans ?_
  rw [← Seminorm.opNorm_normSeminorm]
  -- Read the target through `fromTangentSpace (f x)`, which turns `mfderiv` into `mvfderiv`.
  refine Eq.trans ?_ (Seminorm.opNorm_comp_comp (e := LinearMap.id) Function.surjective_id
    (e' := (NormedSpace.fromTangentSpace (f x)).toLinearMap)
    fun v ↦ (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f x v).symm)
  -- Composing the source norm with `id` and the target norm with `fromTangentSpace` changes
  -- neither of them.
  exact congrArg₂ (fun ν ν' ↦ Seminorm.opNorm ν ν' _) (Seminorm.comp_id _).symm
    (Seminorm.ext fun v ↦ ((Seminorm.comp_apply _ _ v).trans
      (congrArg _ (NormedSpace.fromTangentSpace_apply (f x) v))).symm)

/-- If `Df x` preserves the norms of tangent vectors, as does the differential of a local isometry,
then `‖Df x‖ = 1`, provided `ν x` is not zero. -/
theorem mfderivNorm_eq_one {x : M} (h : ∀ v, ν' (f x) (Df x v) = ν x v) (hν : ∃ v, ν x v ≠ 0) :
    mfderivNorm ν ν' f Df x = 1 :=
  Seminorm.opNorm_eq_of_forall_apply_eq (fun v ↦ by simpa using h v) hν

/-- A nonnegative constant bounding `Df x` for the norms `ν x` and `ν' (f x)` bounds `‖Df x‖`. -/
theorem mfderivNorm_le_bound {x : M} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ν' (f x) (Df x v) ≤ c * ν x v) : mfderivNorm ν ν' f Df x ≤ c :=
  Seminorm.opNorm_le_bound hc h

/-- Multiplying the norms of the source by `r` divides `‖Df‖` by `r`. -/
@[simp]
theorem mfderivNorm_smul_left (r : ℝ≥0) (x : M) :
    mfderivNorm (fun x ↦ r • ν x) ν' f Df x = (r : ℝ)⁻¹ * mfderivNorm ν ν' f Df x :=
  Seminorm.opNorm_smul_left r

/-- Multiplying the norms of the target by `r` multiplies `‖Df‖` by `r`. -/
@[simp]
theorem mfderivNorm_smul_right (r : ℝ≥0) (x : M) :
    mfderivNorm ν (fun y ↦ r • ν' y) f Df x = r * mfderivNorm ν ν' f Df x :=
  Seminorm.opNorm_smul_right r

/-- Postcomposing a family `Df` with linear maps `L x` that preserve the target tangent norms
leaves `‖Df‖` unchanged. -/
theorem mfderivNorm_comp_of_forall_eq {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P]
    {ν'' : ∀ z : P, Seminorm ℝ (TangentSpace K z)} {g : N → P}
    {L : (x : M) → TangentSpace J (f x) →L[ℝ] TangentSpace K (g (f x))}
    {x : M} (hL : ∀ v, ν'' (g (f x)) (L x v) = ν' (f x) v) :
    mfderivNorm ν ν'' (g ∘ f) (fun y ↦ (L y).comp (Df y)) x = mfderivNorm ν ν' f Df x := by
  rw [mfderivNorm_apply, mfderivNorm_apply]
  have hν'' : (ν'' (g (f x))).comp (L x).toLinearMap = ν' (f x) := Seminorm.ext hL
  simpa [hν''] using (Seminorm.opNorm_comp_comp (ν := ν x) (ν' := ν'' (g (f x)))
    (e := LinearMap.id) Function.surjective_id (e' := (L x).toLinearMap)
    (A' := (Df x).toLinearMap) (A := ((L x).comp (Df x)).toLinearMap) fun _ ↦ rfl).symm

/-- `‖Df x‖` does not change when `f` is replaced by a map `g` with `f x = g x` and the tangent
spaces at `f x` and `g x` are identified by `TauCeti.tangentSpaceCast`. -/
theorem mfderivNorm_tangentSpaceCast_comp {g : M → N} {x : M} (h : f x = g x) :
    mfderivNorm ν ν' g (fun x ↦ (tangentSpaceCast J (f x) (g x)).toContinuousLinearMap.comp (Df x))
      x = mfderivNorm ν ν' f Df x := by
  have hcast (v : TangentSpace I x) :
      ν' (g x) (tangentSpaceCast J (f x) (g x) (Df x v)) = ν' (f x) (Df x v) :=
    (apply_eq_of_tangentSpaceCast (fun y w ↦ ν' y w) h rfl).symm
  simp only [mfderivNorm_apply, Seminorm.opNorm_def, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast]

/-- **Restriction to an open subset.** Let the open subset `U` of `M` carry the restrictions of the
norms `ν`. Then the norm of the restriction of `Df` to `U` is the restriction of `‖Df‖`. -/
theorem mfderivNorm_comp_subtype_val (U : TopologicalSpace.Opens M) (x : U) :
    mfderivNorm (fun x : U ↦ (ν x).comp (mfderiv I I ((↑) : U → M) x).toLinearMap) ν'
      (f ∘ ((↑) : U → M)) (fun x ↦ (Df x).comp (mfderiv I I ((↑) : U → M) x)) x =
        mfderivNorm ν ν' f Df x := by
  rw [mfderivNorm_apply, mfderivNorm_apply]
  exact Seminorm.opNorm_comp_comp (ν := ν x) (ν' := ν' (f x)) (e' := LinearMap.id)
    (fun v ↦ ⟨v, Manifold.mfderiv_subtype_val_apply x v⟩) fun _ ↦ rfl

section Chart

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The tangent norm `ν x`, read in the tangent trivialization at `x₀`. -/
noncomputable def chartNorm (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)) (x₀ x : M) :
    Seminorm ℝ E :=
  (ν x).comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap

/-- Evaluation of `TauCeti.chartNorm`. -/
@[simp]
theorem chartNorm_apply (x₀ x : M) (v : E) :
    chartNorm ν x₀ x v = ν x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v) := by rfl

/-- The norm of `Df x` is the operator norm of its expression in tangent trivializations, for the
norms read in these trivializations. -/
theorem mfderivNorm_eq_inCoordinates {x₀ x : M} {y₀ : N}
    (hx : x ∈ (chartAt H x₀).source) (hy : f x ∈ (chartAt H' y₀).source) :
    mfderivNorm ν ν' f Df x = (chartNorm ν x₀ x).opNorm (chartNorm ν' y₀ (f x))
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
        x₀ x y₀ (f x) (Df x)).toLinearMap := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x ∈ (trivializationAt E' (TangentSpace J) y₀).baseSet := by simpa using hy
  rw [chartNorm, chartNorm]
  refine (Seminorm.opNorm_comp_comp (fun v ↦ ⟨_, Trivialization.symmL_continuousLinearMapAt
    (R := ℝ) _ hx' v⟩) fun v ↦ ?_).symm
  exact ContinuousLinearMap.symmL_inCoordinates_apply hy' (Df x) v

/-- The norm of `Df`, read in a source chart, is the operator norm of the chart expression of
`Df`. -/
theorem mfderivNorm_extChartAt_symm {x₀ : M} {y₀ : N} {y : E}
    (hy : y ∈ chartPreimageDomain I J x₀ y₀ f) :
    mfderivNorm ν ν' f Df ((extChartAt I x₀).symm y) =
      (chartNorm ν x₀ ((extChartAt I x₀).symm y)).opNorm
        (chartNorm ν' y₀ (f ((extChartAt I x₀).symm y)))
        (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y).toLinearMap := by
  obtain ⟨hx, hfx⟩ := symm_mem_chartAt_source_of_mem_chartPreimageDomain hy
  rw [mfderivNorm_eq_inCoordinates hx hfx, ← chartTangentHom_chartAt_eq_inCoordinates Df hx hfx,
    (extChartAt I x₀).right_inv (mem_chartPreimageDomain.1 hy).1]

variable (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
include hν hν'

/-- Joint continuity: if the points `g a` of `M` converge to `x₁`, the points `h a` of `N` to `y₁`,
and the linear maps `T a` to `T₀`, then the operator norms for the norms read in the trivializations
at `x₀` and `y₀` converge. -/
theorem tendsto_opNorm_chartNorm {α : Type*} {l : Filter α} {x₀ x₁ : M} {y₀ y₁ : N}
    (hx : x₁ ∈ (chartAt H x₀).source) (hy : y₁ ∈ (chartAt H' y₀).source) {g : α → M} {h : α → N}
    (hg : Tendsto g l (𝓝 x₁)) (hh : Tendsto h l (𝓝 y₁))
    {T : α → E →L[ℝ] E'} {T₀ : E →L[ℝ] E'} (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun a ↦ (chartNorm ν x₀ (g a)).opNorm (chartNorm ν' y₀ (h a)) (T a).toLinearMap) l
      (𝓝 ((chartNorm ν x₀ x₁).opNorm (chartNorm ν' y₀ y₁) T₀.toLinearMap)) := by
  have hx' : x₁ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : y₁ ∈ (trivializationAt E' (TangentSpace J) y₀).baseSet := by simpa using hy
  obtain ⟨c, hc, C, hb⟩ := hν.exists_bounds_of_mem _ hx'
  obtain ⟨_, _, C', hb'⟩ := hν'.exists_bounds_of_mem _ hy'
  exact Seminorm.tendsto_opNorm hc (fun v ↦ (hb v).1) (fun v ↦ (hb' v).2)
    (fun ε hε ↦ hg.eventually (hν.eventually_abs_sub_le_of_mem _ hx' hε))
    (fun ε hε ↦ hh.eventually (hν'.eventually_abs_sub_le_of_mem _ hy' hε)) hT

/-- Near a point where `f` is continuous, the norm of `Df` read in a source chart is comparable
with the norm of the chart expression of `Df`, with constants independent of `Df`. -/
private theorem exists_bounds_mfderivNorm {x₀ x₁ : M} {y₀ : N} (hf : ContinuousAt f x₁)
    (hx : x₁ ∈ (chartAt H x₀).source) (hy : f x₁ ∈ (chartAt H' y₀).source) :
    ∃ c > 0, ∃ C, ∀ᶠ x in 𝓝 x₁, ∀ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      ∀ y ∈ chartPreimageDomain I J x₀ y₀ f, (extChartAt I x₀).symm y = x →
        c * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y‖ ≤
            mfderivNorm ν ν' f Df x ∧
          mfderivNorm ν ν' f Df x ≤
            C * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y‖ := by
  obtain ⟨c, hc, C, h⟩ := hν.eventually_bounds (trivializationAt E (TangentSpace I) x₀)
    (b₀ := x₁) (by simpa using hx)
  obtain ⟨c', hc', C', h'⟩ := hν'.eventually_bounds (trivializationAt E' (TangentSpace J) y₀)
    (b₀ := f x₁) (by simpa using hy)
  refine ⟨c' / (max C 0 + 1), by positivity, max C' 0 / c, ?_⟩
  filter_upwards [h, hf.eventually h'] with x hN hN' Df y hy hyx
  subst hyx
  rw [mfderivNorm_extChartAt_symm hy]
  have hC (v : E) : C * ‖v‖ ≤ (max C 0 + 1) * ‖v‖ := by
    gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC' (w : E') : C' * ‖w‖ ≤ max C' 0 * ‖w‖ := by gcongr; exact le_max_left _ _
  exact ⟨Seminorm.mul_norm_le_opNorm hc (by positivity)
      (fun v ↦ ⟨(hN v).1, (hN v).2.trans (hC v)⟩) hc' (le_max_right _ _)
      fun w ↦ ⟨(hN' w).1, (hN' w).2.trans (hC' w)⟩,
    Seminorm.opNorm_le_mul_norm hc (le_max_right _ _) (fun v ↦ (hN v).1)
      fun w ↦ (hN' w).2.trans (hC' w)⟩

/-- In a source chart, around each point that `f` maps into the chart source at `y₀`, the norm of
`Df` is comparable with the norm of the chart expression of `Df`. -/
theorem exists_isOpen_bounds_mfderivNorm [I.Boundaryless] (hf : Continuous f) {x₀ : M}
    {y₀ : N} {y : E} (hy : y ∈ chartPreimageDomain I J x₀ y₀ f) :
    ∃ V ⊆ chartPreimageDomain I J x₀ y₀ f, IsOpen V ∧ y ∈ V ∧ ∃ c > 0, ∃ C, ∀ z ∈ V,
      c * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df z‖ ≤
          mfderivNorm ν ν' f Df ((extChartAt I x₀).symm z) ∧
        mfderivNorm ν ν' f Df ((extChartAt I x₀).symm z) ≤
          C * ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df z‖ := by
  obtain ⟨hx, hfx⟩ := symm_mem_chartAt_source_of_mem_chartPreimageDomain hy
  obtain ⟨c, hc, C, h⟩ := exists_bounds_mfderivNorm hν hν' hf.continuousAt hx hfx
  obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.1 (inter_mem
    ((isOpen_chartPreimageDomain hf x₀ y₀).mem_nhds hy)
    ((continuousAt_extChartAt_symm'' (mem_chartPreimageDomain.1 hy).1).eventually h))
  exact ⟨V, fun z hz ↦ (hV hz).1, hVo, hyV, c, hc, C, fun z hz ↦ (hV hz).2 Df z (hV hz).1 rfl⟩

/-- **The bound.** For compatible continuous tangent norms, `Df x` is bounded with constant
`‖Df x‖`. -/
theorem apply_le_mfderivNorm_mul (x : M) (v : TangentSpace I x) :
    ν' (f x) (Df x v) ≤ mfderivNorm ν ν' f Df x * ν x v := by
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  have hy := FiberBundle.mem_baseSet_trivializationAt' (F := E') (E := TangentSpace J) (f x)
  obtain ⟨c, hc, C, h⟩ := hν.exists_bounds x
  obtain ⟨_, _, C', h'⟩ := hν'.exists_bounds (f x)
  set T := ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
    x x (f x) (f x) (Df x)
  have hb (w : E) := Seminorm.apply_le_mul_norm_mul (ν := chartNorm ν x x)
    (ν' := chartNorm ν' (f x) (f x)) (A := T) hc (le_max_right C' 0) (fun v ↦ (h v).1)
    (fun w ↦ (h' w).2.trans (by gcongr; exact le_max_left _ _)) w
  refine Seminorm.apply_le_opNorm_mul (c := max C' 0 / c * ‖T‖) (fun v ↦ ?_) v
  -- Read `v` in the trivialization at `x`.
  set w := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v
  have hv : (trivializationAt E (TangentSpace I) x).symmL ℝ x w = v :=
    Trivialization.symmL_continuousLinearMapAt _ hx v
  have hDv : (trivializationAt E' (TangentSpace J) (f x)).symmL ℝ (f x) (T w) = Df x v :=
    (ContinuousLinearMap.symmL_inCoordinates_apply hy (Df x) w).trans (congrArg (Df x) hv)
  simpa only [chartNorm_apply, ContinuousLinearMap.coe_coe, hv, hDv] using hb w

/-- **Postcomposition.** If the linear map `L x` on `T_{f x}N` is bounded by `c` for the norms
`ν' (f x)` and `ν'' (g (f x))`, then `‖L x ∘ Df x‖ ≤ c * ‖Df x‖`. -/
theorem mfderivNorm_comp_le_mul {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P]
    [ChartedSpace H'' P] {ν'' : ∀ z : P, Seminorm ℝ (TangentSpace K z)} {g : N → P}
    {L : (x : M) → TangentSpace J (f x) →L[ℝ] TangentSpace K (g (f x))} {x : M} {c : ℝ≥0}
    (hL : ∀ w, ν'' (g (f x)) (L x w) ≤ c * ν' (f x) w) :
    mfderivNorm ν ν'' (g ∘ f) (fun y ↦ (L y).comp (Df y)) x ≤ c * mfderivNorm ν ν' f Df x :=
  mfderivNorm_le_bound (mul_nonneg c.coe_nonneg (mfderivNorm_nonneg x)) fun v ↦
    (hL _).trans <| by
      rw [mul_assoc]
      gcongr
      exact apply_le_mfderivNorm_mul hν hν' x v

/-- **Comparison.** Let `ν₂` and `ν₂'` be further families of norms on the tangent spaces of `M` and
`N`. If `ν x ≤ a • ν₂ x` and `ν₂' (f x) ≤ b • ν' (f x)`, then `‖Df x‖` for `ν₂` and `ν₂'` is at most
`a * b` times `‖Df x‖` for `ν` and `ν'`. Exchanging the two pairs gives the reverse bound. -/
theorem mfderivNorm_le_mul_mfderivNorm {ν₂ : ∀ x : M, Seminorm ℝ (TangentSpace I x)}
    {ν₂' : ∀ y : N, Seminorm ℝ (TangentSpace J y)} {a b : ℝ≥0} {x : M} (h : ν x ≤ a • ν₂ x)
    (h' : ν₂' (f x) ≤ b • ν' (f x)) :
    mfderivNorm ν₂ ν₂' f Df x ≤ a * b * mfderivNorm ν ν' f Df x :=
  Seminorm.opNorm_le_mul_opNorm h h' (apply_le_mfderivNorm_mul hν hν' x)

/-- **Continuity for `C¹` maps, at a point.** If `f`, possibly between manifolds with boundary, is
`C¹` at `x₀`, then the function `x ↦ ‖mfderiv f x‖` is continuous at `x₀`. -/
theorem _root_.ContMDiffAt.continuousAt_mfderivNorm {x₀ : M} (hf : ContMDiffAt I J 1 f x₀) :
    ContinuousAt (mfderivNorm ν ν' f fun x ↦ mfderiv I J f x) x₀ := by
  have hT : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) x₀) x₀ :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have key := tendsto_opNorm_chartNorm hν hν' (mem_chart_source H x₀) (mem_chart_source H' (f x₀))
    tendsto_id hf.continuousAt hT
  have hev : mfderivNorm ν ν' f (fun x ↦ mfderiv I J f x) =ᶠ[𝓝 x₀] fun x ↦
      (chartNorm ν x₀ x).opNorm (chartNorm ν' (f x₀) (f x))
        (inTangentCoordinates I J id f (mfderiv I J f) x₀ x).toLinearMap := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
      hf.continuousAt.preimage_mem_nhds
        ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀)))] with x hx hy
    simp only [inTangentCoordinates, id]
    exact mfderivNorm_eq_inCoordinates hx hy
  rw [ContinuousAt, hev.eq_of_nhds]
  exact key.congr' hev.symm

/-- **Continuity for `C¹` maps.** For a `C¹` map `f`, possibly between manifolds with boundary,
the function `x ↦ ‖mfderiv f x‖` is continuous. -/
theorem _root_.ContMDiff.continuous_mfderivNorm (hf : ContMDiff I J 1 f) :
    Continuous (mfderivNorm ν ν' f fun x ↦ mfderiv I J f x) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ (hf x₀).continuousAt_mfderivNorm hν hν'

end Chart

section Riemannian

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
  [RiemannianBundle fun y : N ↦ TangentSpace J y]
  [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y]

/-- For continuous Riemannian metrics, the operator norm of the differential of `f` is continuous at
each point where `f` is `C¹`. -/
theorem _root_.ContMDiffAt.continuousAt_norm_mfderiv {x₀ : M} (hf : ContMDiffAt I J 1 f x₀) :
    ContinuousAt (fun x ↦ ‖mfderiv I J f x‖) x₀ :=
  (hf.continuousAt_mfderivNorm (isContinuousTangentNorm_norm I M)
    (isContinuousTangentNorm_norm J N)).congr (.of_forall (mfderivNorm_normSeminorm f _))

/-- For continuous Riemannian metrics, the operator norm of the differential of a `C¹` map is
continuous. -/
theorem _root_.ContMDiff.continuous_norm_mfderiv (hf : ContMDiff I J 1 f) :
    Continuous fun x ↦ ‖mfderiv I J f x‖ :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt_norm_mfderiv

/-- For a continuous Riemannian metric on the source, the operator norm of the differential
`mvfderiv I f` of a map `f` into a normed space is continuous at each point where `f` is `C¹`. The
norm of the target need not come from an inner product. -/
theorem _root_.ContMDiffAt.continuousAt_norm_mvfderiv {f : M → E'} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, E') 1 f x₀) : ContinuousAt (fun x ↦ ‖mvfderiv I f x‖) x₀ :=
  (hf.continuousAt_mfderivNorm (isContinuousTangentNorm_norm I M)
    (isContinuousTangentNorm_modelSpace E')).congr
      (.of_forall (mfderivNorm_mfderiv_eq_norm_mvfderiv f))

/-- For a continuous Riemannian metric on the source, the operator norm of the differential
`mvfderiv I f` of a `C¹` map `f` into a normed space is continuous. -/
theorem _root_.ContMDiff.continuous_norm_mvfderiv {f : M → E'} (hf : ContMDiff I 𝓘(ℝ, E') 1 f) :
    Continuous fun x ↦ ‖mvfderiv I f x‖ :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt_norm_mvfderiv

end Riemannian

end TauCeti
