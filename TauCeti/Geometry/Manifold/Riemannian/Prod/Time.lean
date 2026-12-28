/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.CompTime
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Affine changes of time in families of cylinder metrics

Reading a metric on `M × ℝ` at time `s + c t` on unchanged tangent vectors is continuous
in the metric, the shift and the speed for the chart Cᵏ topology. This includes zero speed,
where the coefficients are frozen. In particular one can compare scalar curvature at small
speeds to scalar curvature at zero speed uniformly over compact families.

In product charts the coefficient functions are precomposed with an affine map. We use
`ContinuousAffineMap.iteratedFDeriv_comp_right` to pull back their derivatives.
-/

public section

open Bundle Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Cylinders" => ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
  (fun q : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) q)

/-- Coordinate derivatives of order `m` under an affine change of time. The linear map
`L` acts on the arguments of the derivative, leaving the two metric slots unchanged. -/
private theorem iteratedFDeriv_chartMetric_compTime (G : Cylinders) (x : M) (t s c : ℝ)
    (m : ℕ) {z : E × ℝ} (hz : z ∈ (extChartAt (I.prod 𝓘(ℝ)) (x, t)).target)
    (L : E × ℝ →L[ℝ] E × ℝ) (hL : ∀ w, L w = (w.1, c * w.2)) :
    iteratedFDeriv ℝ m ((G.compTime (φ := fun τ ↦ s + c * τ)
      (contDiff_const.add (contDiff_const.mul contDiff_id))).toNondegenerateMetric.chartMetric
        (x, t)) z =
      (iteratedFDeriv ℝ m (G.toNondegenerateMetric.chartMetric (x, t))
        (z.1, s + c * z.2)).compContinuousLinearMap fun _ ↦ L := by
  let A : E × ℝ →ᴬ[ℝ] E × ℝ :=
    ContinuousAffineMap.const ℝ _ (0, s) + L.toContinuousAffineMap
  have hA (w) : A w = (w.1, s + c * w.2) := by simp [A, hL]
  let T := (extChartAt (I.prod 𝓘(ℝ)) (x, t)).target
  have ho : IsOpen T := isOpen_extChartAt_target _
  have ht : T = (extChartAt I x).target ×ˢ univ :=
    TauCeti.extChartAt_prod_modelSpace_target (I := I) (x, t)
  have hAz : A z ∈ T := by
    rw [hA, ht]
    exact ⟨(ht.subset hz).1, trivial⟩
  have he : (G.compTime (φ := fun τ ↦ s + c * τ)
      (contDiff_const.add (contDiff_const.mul contDiff_id))).toNondegenerateMetric.chartMetric
        (x, t) =ᶠ[𝓝 z] G.toNondegenerateMetric.chartMetric (x, t) ∘ A := by
    filter_upwards [ho.mem_nhds hz] with w hw
    rw [Function.comp_apply, hA]
    exact chartMetric_compTime _ x t t (ht.subset hw).1 _
  have hd := (G.toNondegenerateMetric.contDiffOn_chartMetric (x, t)).contDiffAt
    (ho.mem_nhds hAz)
  have hlin : A.contLinear = L := by simp [A]
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, A.iteratedFDeriv_comp_right hd (by simp), hlin, hA]

/-- Changing the time variable to `s + c t` in the coefficients of a cylinder metric is
jointly continuous in the metric, shift and speed, for every chart Cᵏ topology. -/
theorem continuous_compTime_affine [LocallyCompactSpace E] (k : ℕ∞)
    {P : Type*} [TopologicalSpace P] {G : P → Cylinders} {s c : P → ℝ}
    (hG : @Continuous _ _ _ (chartCkTopology k) G) (hs : Continuous s) (hc : Continuous c) :
    @Continuous _ _ _ (chartCkTopology k) (fun p ↦ (G p).compTime
      (φ := fun τ ↦ s p + c p * τ) (contDiff_const.add (contDiff_const.mul contDiff_id))) := by
  -- Cache the nested operator norms as in Prod.Topology for typeclass search.
  let _ : NormedAddCommGroup (E × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  rw [continuous_chartCk_iff] at hG ⊢
  rintro ⟨x, t⟩ m hm
  let T := (extChartAt (I.prod 𝓘(ℝ)) (x, t)).target
  have ht : T = (extChartAt I x).target ×ˢ univ :=
    TauCeti.extChartAt_prod_modelSpace_target (I := I) (x, t)
  let A (q : P × T) : E × ℝ := (q.2.val.1, s q.1 + c q.1 * q.2.val.2)
  have ha (q : P × T) : A q ∈ T := ht.symm.subset ⟨(ht.subset q.2.property).1, trivial⟩
  have hA : Continuous A := by unfold A; fun_prop
  let L (p : P) := ContinuousLinearMap.id ℝ (E × ℝ) + (c p - 1) •
    (ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ)
  have hL : Continuous L := by unfold L; fun_prop
  have he (p : P) (w : E × ℝ) : L p w = (w.1, c p * w.2) := by
    ext <;> simp [L]
    ring
  have hd := (hG (x, t) m hm).comp (continuous_fst.prodMk (hA.subtype_mk ha))
  let B := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m ↦ E × ℝ) (fun _ ↦ E × ℝ) (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)
  have hB := B.cont.comp (continuous_pi fun _ ↦ hL.comp (continuous_fst (Y := T)))
  refine (hB.clm_apply hd).congr fun q ↦ ?_
  refine Eq.trans ?_ (iteratedFDeriv_chartMetric_compTime (G q.1) x t (s q.1) (c q.1) m
    q.2.property (L q.1) (he q.1)).symm
  exact ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply ℝ
    (fun _ : Fin m ↦ E × ℝ) (fun _ ↦ E × ℝ) _ (fun _ ↦ L q.1) _

end Bundle.ContMDiffRiemannianMetric
