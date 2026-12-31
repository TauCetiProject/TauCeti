/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.Lipschitz
public import TauCeti.Geometry.Manifold.Riemannian.UniformCharts
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.LinearizedChart
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Uniform linearized chart bounds for diffeomorphisms on compact invariant sets

For a `C¹` diffeomorphism `f` preserving a compact subset `Λ` of `I.interior M` on a manifold `M`
equipped with uniform charts `A : TauCeti.Manifold.UniformCharts g Λ`, there is a finite-range
family of chart centres `A.center : Λ → M` satisfying `Diffeomorph.HasTangentChartUniformBounds`:

* a uniform admissible-displacement and bi-Lipschitz radius against the ambient extended distance
  `edist`;
* uniform `C¹` derivative bounds for `f` and `f.symm` read in linearized charts.

`TauCeti.exists_tangentChart_uniform_bounds` allows tangent norms to be measured by any continuous
Riemannian metric `g` on the tangent bundle (defaulting to the ambient metric).

## Main definitions

* `Diffeomorph.HasTangentChartUniformBounds`: packages the uniform finite chart cover, `C¹`
  derivative bounds for `f` and `f.symm`, and bi-Lipschitz estimates against `edist`.

## Main results

* `Diffeomorph.HasTangentChartUniformBounds.symm`: passing to `f.symm` preserves the uniform
  bounds with the same centres, radii, and constants.
* `Diffeomorph.HasTangentChartUniformBounds.dist_biLipschitz` and
  `Diffeomorph.HasTangentChartUniformBounds.inv_mem_ball_of_dist_lt`: real-distance corollaries
  on a pseudometric space.
* `TauCeti.Manifold.UniformCharts.hasTangentChartUniformBounds`: derives uniform linearized chart
  bounds directly from `TauCeti.Manifold.UniformCharts`.
* `TauCeti.exists_tangentChart_uniform_bounds_of_locallyBiLipschitz`: existence of uniform
  linearized chart bounds for any extended pseudometric satisfying
  `I.LocallyBiLipschitzExtChart M`.
* `TauCeti.exists_tangentChart_uniform_bounds`: existence of a uniform finite chart cover for any
  extended pseudometric agreeing with `Manifold.riemannianEDist I` at distances below a positive
  threshold and any continuous Riemannian metric on the tangent bundle (defaulting to the ambient
  Riemannian metric).
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace Diffeomorph

/-- Uniform linearized chart bounds for a `C¹` diffeomorphism `f` preserving a subset `Λ`:
a finite-range family of chart centres `p : Λ → M`, positive radii `r_ch`, `r_dist`, constants
`L, B ≥ 1`, uniform `C¹` derivative-variation bounds for `f` and `f.symm` in linearized charts,
and uniform `L`-bi-Lipschitz comparisons against `edist`. -/
structure HasTangentChartUniformBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hfΛ : ⇑f '' Λ = Λ)
    (p : Λ → M) (r_ch r_dist L B : ℝ) : Prop where
  /-- The family of chart centres takes only finitely many values. -/
  finite_range : (range p).Finite
  /-- The chart radius is positive. -/
  r_ch_pos : 0 < r_ch
  /-- The bi-Lipschitz radius is positive. -/
  r_dist_pos : 0 < r_dist
  /-- The bi-Lipschitz constant is at least `1`. -/
  one_le_L : 1 ≤ L
  /-- The derivative bound is at least `1`. -/
  one_le_B : 1 ≤ B
  /-- Every point of `Λ` lies in the source of its assigned extended chart. -/
  mem_source : ∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source
  /-- Every tangent displacement in `ball 0 r_ch` is admissible in its assigned chart. -/
  mem_tangentChartDomain :
    ∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch, v ∈ I.tangentChartDomain (p x) x
  /-- Uniform operator-norm bounds on `mfderiv I I f` and `mfderiv I I f.symm` over `Λ`. -/
  norm_mfderiv_le : ∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B
  /-- Uniform `C¹` regularity, ball mapping, compatibility, and derivative-variation bounds for
  both `f` and `f.symm` read in linearized charts. -/
  exists_c1_radius : ∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
    let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
    let f'x : Λ := ⟨f.symm x, (f.image_eq_preimage_symm Λ ▸ hfΛ).ge x.property⟩
    let F := I.tangentChartInv (p fx) (f x) ∘ f ∘ I.tangentChart (p x) x
    let Finv := I.tangentChartInv (p f'x) (f.symm x) ∘ f.symm ∘ I.tangentChart (p x) x
    ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
    MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
    (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
      I.tangentChart (p fx) (f x) (F v) = f (I.tangentChart (p x) x v)) ∧
    (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
      I.tangentChart (p f'x) (f.symm x) (Finv w) = f.symm (I.tangentChart (p x) x w)) ∧
    (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
    (∀ w ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)
  /-- Uniform `L`-bi-Lipschitz comparison for `I.tangentChart` on `ball 0 r_dist`. -/
  edist_biLipschitz : ∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
    ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
      ENNReal.ofReal (L⁻¹ * ‖v - w‖) ≤
        edist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ∧
      edist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ≤
        ENNReal.ofReal (L * ‖v - w‖)
  /-- Nearby points lie in the chart source and map into `ball 0 r_dist` under
  `I.tangentChartInv`. -/
  inv_mem_ball_of_edist_lt : ∀ x : Λ, ∀ y : M, edist (x : M) y < ENNReal.ofReal (r_dist / L) →
    y ∈ (extChartAt I (p x)).source ∧
    I.tangentChartInv (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist

/-- Passing to the inverse diffeomorphism `f.symm` preserves uniform linearized chart bounds with
the same centres, radii, and constants. -/
theorem HasTangentChartUniformBounds.symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} {hfΛ : ⇑f '' Λ = Λ}
    {p : Λ → M} {r_ch r_dist L B : ℝ}
    (h : f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B) :
    f.symm.HasTangentChartUniformBounds
      (show ⇑f.symm '' Λ = Λ by rw [← hfΛ, ← Set.image_comp]; simp [hfΛ])
      p r_ch r_dist L B where
  finite_range := h.finite_range
  r_ch_pos := h.r_ch_pos
  r_dist_pos := h.r_dist_pos
  one_le_L := h.one_le_L
  one_le_B := h.one_le_B
  mem_source := h.mem_source
  mem_tangentChartDomain := h.mem_tangentChartDomain
  norm_mfderiv_le x := (h.norm_mfderiv_le x).symm
  exists_c1_radius δ hδ := by
    obtain ⟨r, hr, hrad⟩ := h.exists_c1_radius δ hδ
    refine ⟨r, hr, fun x ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrad x
    exact ⟨h2, h1, h4, h3, h6, h5, h8, h7⟩
  edist_biLipschitz := h.edist_biLipschitz
  inv_mem_ball_of_edist_lt := h.inv_mem_ball_of_edist_lt

/-- Real-distance `L`-bi-Lipschitz comparison derived from
`Diffeomorph.HasTangentChartUniformBounds.edist_biLipschitz` on a pseudometric space. -/
theorem HasTangentChartUniformBounds.dist_biLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} {hfΛ : ⇑f '' Λ = Λ}
    {p : Λ → M} {r_ch r_dist L B : ℝ}
    (h : f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B)
    (x : Λ) {v w : TangentSpace I (x : M)}
    (hv : v ∈ ball (0 : TangentSpace I (x : M)) r_dist)
    (hw : w ∈ ball (0 : TangentSpace I (x : M)) r_dist) :
    L⁻¹ * ‖v - w‖ ≤ dist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ∧
    dist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ≤ L * ‖v - w‖ := by
  have hLpos : 0 < L := zero_lt_one.trans_le h.one_le_L
  obtain ⟨hlo, hup⟩ := h.edist_biLipschitz x v hv w hw
  rw [edist_dist] at hlo hup
  exact ⟨(ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hlo,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hup⟩

/-- Real-distance version of `Diffeomorph.HasTangentChartUniformBounds.inv_mem_ball_of_edist_lt`
on a pseudometric space. -/
theorem HasTangentChartUniformBounds.inv_mem_ball_of_dist_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} {hfΛ : ⇑f '' Λ = Λ}
    {p : Λ → M} {r_ch r_dist L B : ℝ}
    (h : f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B)
    (x : Λ) {y : M} (hxy : dist (x : M) y < r_dist / L) :
    y ∈ (extChartAt I (p x)).source ∧
    I.tangentChartInv (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist := by
  have hLpos : 0 < L := zero_lt_one.trans_le h.one_le_L
  refine h.inv_mem_ball_of_edist_lt x y ?_
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos h.r_dist_pos hLpos)).2 hxy

end Diffeomorph

namespace TauCeti

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private theorem norm_trivializationAt_le_of_uniformCharts
    {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {Λ : Set M} (A : Manifold.UniformCharts g Λ) (x : Λ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let M₀ : ℝ := max 1 (A.K : ℝ)
    ‖(trivializationAt E (TangentSpace I) (A.center x)).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
    ‖(trivializationAt E (TangentSpace I) (A.center x)).symmL ℝ x‖ ≤ M₀ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) (A.center x)
  have hsrc : (x : M) ∈ (chartAt H (A.center x)).source := by
    rw [← extChartAt_source I]; exact A.mem_source x
  have hbase : (x : M) ∈ e.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hsrc
  have hnorm (v : TangentSpace I (x : M)) : √(g.inner x v v) = ‖v‖ :=
    (RiemannianMetric.norm_eq_sqrt_inner g.toRiemannianMetric x v).symm
  have hM₀_nn : (0 : ℝ) ≤ max 1 (A.K : ℝ) := zero_le_one.trans (le_max_left _ _)
  have hK_le : (A.K : ℝ) ≤ max 1 (A.K : ℝ) := le_max_right _ _
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hM₀_nn fun v ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ hM₀_nn fun w ↦ ?_⟩
  · have h1 := A.norm_mvfderiv_le x v
    rw [hnorm] at h1
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
    exact h1.trans (by gcongr)
  · have h1 := A.sqrt_inner_le x (e.symmL ℝ x w)
    have htr : mvfderiv I (extChartAt I (A.center x)) x (e.symmL ℝ x w) = w := by
      have h := e.continuousLinearMapAt_symmL (R := ℝ) hbase w
      rwa [TangentBundle.continuousLinearMapAt_trivializationAt hsrc] at h
    rw [hnorm, htr] at h1
    exact h1.trans (by gcongr)

private theorem norm_fderiv_tangentChart_sub_le_of_uniformCharts
    {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {Λ : Set M} (A : Manifold.UniformCharts g Λ) {h : M → M} {x hx : Λ} (hhx : h x = hx)
    {v : TangentSpace I (x : M)} {δ : ℝ}
    (h0 : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      fderiv ℝ (I.tangentChartInv (A.center hx) (h x) ∘ h ∘ I.tangentChart (A.center x) x) 0 =
        mfderiv I I h x)
    (hdiff : ‖fderiv ℝ (extChartAt I (A.center hx) ∘ h ∘ (extChartAt I (A.center x)).symm)
        (extChartAt I (A.center x) x +
          (trivializationAt E (TangentSpace I) (A.center x)).continuousLinearMapAt ℝ x v) -
      fderiv ℝ (extChartAt I (A.center hx) ∘ h ∘ (extChartAt I (A.center x)).symm)
        (extChartAt I (A.center x) x)‖ ≤ δ / (max 1 (A.K : ℝ) * max 1 (A.K : ℝ))) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ‖fderiv ℝ (I.tangentChartInv (A.center hx) (h x) ∘ h ∘ I.tangentChart (A.center x) x) v -
      mfderiv I I h x‖ ≤ δ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let M₀ : ℝ := max 1 (A.K : ℝ)
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  let Ap := (trivializationAt E (TangentSpace I) (A.center x)).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) (A.center hx)).symmL ℝ (h x)
  have hAp : ‖Ap‖ ≤ M₀ := (norm_trivializationAt_le_of_uniformCharts A x).1
  have hBq : ‖Bq‖ ≤ M₀ := by
    dsimp only [Bq, M₀]; rw [hhx]; exact (norm_trivializationAt_le_of_uniformCharts A hx).2
  have hδnn : 0 ≤ δ / (M₀ * M₀) := (norm_nonneg _).trans hdiff
  rw [TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart, ← h0,
    TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart]
  simp only [map_zero, add_zero, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  calc ‖Bq ∘L _ ∘L Ap‖ ≤ ‖Bq‖ * ‖_‖ * ‖Ap‖ := ContinuousLinearMap.opNorm_comp_comp_le Bq _ Ap
    _ ≤ M₀ * (δ / (M₀ * M₀)) * M₀ := by gcongr
    _ = δ := by field_simp

private theorem exists_tangentChart_c1_radius_of_uniformCharts
    {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {Λ : Set M} (A : Manifold.UniformCharts g Λ)
    {h : M → M} (hh : ContMDiff I I 1 h) (hΛ : IsCompact Λ) (hmaps : MapsTo h Λ Λ)
    {r_ch δ : ℝ} (hr_ch : 0 < r_ch) (hδ : 0 < δ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
      let hx : Λ := ⟨h x, hmaps x.property⟩
      let G := I.tangentChartInv (A.center hx) (h x) ∘ h ∘ I.tangentChart (A.center x) x
      ContDiffOn ℝ 1 G (ball 0 r) ∧
      MapsTo G (ball 0 r) (ball 0 r_ch) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
        I.tangentChart (A.center hx) (h x) (G v) = h (I.tangentChart (A.center x) x v)) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ G v - mfderiv I I h x‖ ≤ δ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let M₀ : ℝ := max 1 (A.K : ℝ)
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨η, hnear, hη⟩ :=
    ((A.eventually_norm_fderiv_writtenInCharts_sub_lt hh hΛ hmaps
      (lt_min (show 0 < δ / (M₀ * M₀) by positivity) (div_pos hr_ch hM₀pos))).and
      self_mem_nhdsWithin).exists
  refine ⟨min r_ch (η / M₀), ⟨lt_min hr_ch (div_pos hη hM₀pos), min_le_left _ _⟩, fun x ↦ ?_⟩
  let hx : Λ := ⟨h x, hmaps x.property⟩
  let Ap := (trivializationAt E (TangentSpace I) (A.center x)).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) (A.center hx)).symmL ℝ (h x)
  have hAp : ‖Ap‖ ≤ M₀ := (norm_trivializationAt_le_of_uniformCharts A x).1
  have hBq : ‖Bq‖ ≤ M₀ := (norm_trivializationAt_le_of_uniformCharts A hx).2
  have hmem {v : TangentSpace I (x : M)} (hv : v ∈ ball (0 : TangentSpace I (x : M))
      (min r_ch (η / M₀))) : extChartAt I (A.center x) x + Ap v ∈
      ball (extChartAt I (A.center x) x) η := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, map_zero] using
      Ap.mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀pos.le⟩) hAp 0 η
        (ball_subset_ball (min_le_right _ _) hv)
  have h0 := (hh x).continuousAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero
    (A.mem_source x) (A.isInteriorPoint x) (A.mem_source hx)
  refine ⟨fun v hv ↦ by
      rw [TauCeti.tangentChartInv_comp_comp_tangentChart_eq]
      exact (Bq.contDiff.contDiffAt.comp v
        (((hnear x _ (hmem hv)).2.2.1.comp v
          (contDiffAt_const.add Ap.contDiff.contDiffAt)).sub contDiffAt_const)).contDiffWithinAt,
    fun v hv ↦ by
      simp only [Function.comp_apply, ModelWithCorners.tangentChartInv_def,
        ModelWithCorners.tangentChart_def]
      have hmap := Bq.mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀pos.le⟩) hBq 0 r_ch
      rw [map_zero] at hmap
      exact hmap (mem_ball_zero_iff.2 <|
        (hnear x _ (hmem hv)).2.2.2.1.trans_le (min_le_right _ _)),
    fun v hv ↦ I.tangentChart_tangentChartInv
      (extChartAt_source I (A.center hx) ▸ A.mem_source hx)
      (extChartAt_source I (A.center hx) ▸ (by
        simp only [Function.comp_apply, ModelWithCorners.tangentChart_def]
        exact (hnear x _ (hmem hv)).2.1)),
    fun v hv ↦ norm_fderiv_tangentChart_sub_le_of_uniformCharts A rfl h0
      ((hnear x _ (hmem hv)).2.2.2.2.le.trans (min_le_left _ _))⟩

private theorem biLipschitz_of_uniformCharts
    {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {Λ : Set M} (A : Manifold.UniformCharts g Λ) (x : Λ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let M₀ : ℝ := max 1 (A.K : ℝ)
    let r₀ : ℝ := A.radius / M₀
    let L : ℝ := M₀ * M₀
    ∀ v ∈ ball (0 : TangentSpace I (x : M)) r₀, ∀ w ∈ ball (0 : TangentSpace I (x : M)) r₀,
      ENNReal.ofReal (L⁻¹ * ‖v - w‖) ≤
        edist (I.tangentChart (A.center x) x v) (I.tangentChart (A.center x) x w) ∧
      edist (I.tangentChart (A.center x) x v) (I.tangentChart (A.center x) x w) ≤
        ENNReal.ofReal (L * ‖v - w‖) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let M₀ : ℝ := max 1 (A.K : ℝ)
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hK_le : (A.K : ℝ≥0∞) ≤ ENNReal.ofReal M₀ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hM₀pos.le]
    exact_mod_cast le_max_right (1 : ℝ) (A.K : ℝ)
  let e := trivializationAt E (TangentSpace I) (A.center x)
  have hbase : (x : M) ∈ e.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]; exact A.mem_source x
  obtain ⟨hAp, hBq⟩ := norm_trivializationAt_le_of_uniformCharts A x
  intro M₀' r₀' L' v hv w hw
  set av := extChartAt I (A.center x) x + e.continuousLinearMapAt ℝ x v
  set aw := extChartAt I (A.center x) x + e.continuousLinearMapAt ℝ x w
  have hball {u : TangentSpace I (x : M)} (hu : u ∈ ball (0 : TangentSpace I (x : M))
      (A.radius / M₀)) : extChartAt I (A.center x) x + e.continuousLinearMapAt ℝ x u ∈
      ball (extChartAt I (A.center x) x) A.radius := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, map_zero] using
      (e.continuousLinearMapAt ℝ x).mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀pos.le⟩)
        hAp 0 A.radius hu
  have hdiff : av - aw = e.continuousLinearMapAt ℝ x (v - w) := by
    simp only [av, aw, add_sub_add_left_eq_sub, map_sub]
  have hnorm_edist : edist av aw = ENNReal.ofReal ‖av - aw‖ := by rw [edist_dist, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · have hvw : ‖v - w‖ ≤ M₀ * ‖av - aw‖ := by
      calc ‖v - w‖ = ‖e.symmL ℝ x (av - aw)‖ := by rw [hdiff, e.symmL_continuousLinearMapAt hbase]
        _ ≤ M₀ * ‖av - aw‖ := (e.symmL ℝ x).le_of_opNorm_le hBq _
    rw [ENNReal.ofReal_mul' (norm_nonneg _), ENNReal.ofReal_inv_of_pos (mul_pos hM₀pos hM₀pos),
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 (mul_pos hM₀pos hM₀pos)).ne'
        ENNReal.ofReal_ne_top]
    have h2 := (A.edist_le x av (hball hv) aw (hball hw)).trans (mul_le_mul' hK_le le_rfl)
    rw [hnorm_edist] at h2
    calc ENNReal.ofReal ‖v - w‖ ≤ ENNReal.ofReal (M₀ * ‖av - aw‖) := ENNReal.ofReal_le_ofReal hvw
      _ = ENNReal.ofReal M₀ * ENNReal.ofReal ‖av - aw‖ := ENNReal.ofReal_mul hM₀pos.le
      _ ≤ ENNReal.ofReal M₀ * (ENNReal.ofReal M₀ *
            edist (I.tangentChart (A.center x) x v) (I.tangentChart (A.center x) x w)) := by
          rw [ModelWithCorners.tangentChart_def, ModelWithCorners.tangentChart_def]; gcongr
      _ = ENNReal.ofReal (M₀ * M₀) *
            edist (I.tangentChart (A.center x) x v) (I.tangentChart (A.center x) x w) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM₀pos.le]
  · have h1 := (A.edist_symm_le x av (hball hv) aw (hball hw)).trans (mul_le_mul' hK_le le_rfl)
    rw [hnorm_edist, ← ENNReal.ofReal_mul hM₀pos.le] at h1
    rw [ModelWithCorners.tangentChart_def, ModelWithCorners.tangentChart_def]
    exact h1.trans <| ENNReal.ofReal_le_ofReal <| by
      calc M₀ * ‖av - aw‖ ≤ M₀ * (M₀ * ‖v - w‖) := by
            gcongr; rw [hdiff]; exact (e.continuousLinearMapAt ℝ x).le_of_opNorm_le hAp _
        _ = M₀ * M₀ * ‖v - w‖ := by ring

private theorem tangentChartInv_mem_ball_of_uniformCharts
    {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {Λ : Set M} (A : Manifold.UniformCharts g Λ) (x : Λ) {y : M}
    (hxy : edist (x : M) y <
      ENNReal.ofReal (A.radius / max 1 (A.K : ℝ) / (max 1 (A.K : ℝ) * max 1 (A.K : ℝ)))) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    y ∈ (extChartAt I (A.center x)).source ∧
    I.tangentChartInv (A.center x) x y ∈ ball (0 : TangentSpace I (x : M))
      (A.radius / max 1 (A.K : ℝ)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let M₀ : ℝ := max 1 (A.K : ℝ)
  have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le hM₀1
  have hK_le : (A.K : ℝ≥0∞) ≤ ENNReal.ofReal M₀ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hM₀pos.le]
    exact_mod_cast le_max_right (1 : ℝ) (A.K : ℝ)
  let r₀ : ℝ := A.radius / M₀
  have hr₀pos : 0 < r₀ := div_pos A.radius_pos hM₀pos
  let L : ℝ := M₀ * M₀
  have hL1 : 1 ≤ L := by nlinarith
  have hlt : edist (x : M) y < ENNReal.ofReal A.radius :=
    hxy.trans_le (ENNReal.ofReal_le_ofReal <|
      (div_le_self hr₀pos.le hL1).trans (div_le_self A.radius_pos.le hM₀1))
  obtain ⟨hysrc, hedist⟩ := A.edist_extChartAt_le x y hlt
  have hnorm_lt : ‖extChartAt I (A.center x) y - extChartAt I (A.center x) x‖ < r₀ / M₀ := by
    have h1 : ENNReal.ofReal ‖extChartAt I (A.center x) y - extChartAt I (A.center x) x‖ <
        ENNReal.ofReal (r₀ / M₀) := by
      calc ENNReal.ofReal ‖extChartAt I (A.center x) y - extChartAt I (A.center x) x‖
          = edist (extChartAt I (A.center x) x) (extChartAt I (A.center x) y) := by
              rw [edist_dist, dist_eq_norm, norm_sub_rev]
        _ ≤ (A.K : ℝ≥0∞) * edist (x : M) y := hedist
        _ ≤ ENNReal.ofReal M₀ * edist (x : M) y := by gcongr
        _ < ENNReal.ofReal M₀ * ENNReal.ofReal (r₀ / L) :=
            ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hM₀pos).ne' ENNReal.ofReal_ne_top hxy
        _ = ENNReal.ofReal (M₀ * (r₀ / L)) := (ENNReal.ofReal_mul hM₀pos.le).symm
        _ = ENNReal.ofReal (r₀ / M₀) := by congr 1; dsimp only [L]; field_simp
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hr₀pos hM₀pos)).1 h1
  refine ⟨hysrc, mem_ball_zero_iff.2 ?_⟩
  rw [ModelWithCorners.tangentChartInv_def]
  calc ‖(trivializationAt E (TangentSpace I) (A.center x)).symmL ℝ x
          (extChartAt I (A.center x) y - extChartAt I (A.center x) x)‖
      ≤ M₀ * ‖extChartAt I (A.center x) y - extChartAt I (A.center x) x‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (norm_trivializationAt_le_of_uniformCharts A x).2 _
    _ < M₀ * (r₀ / M₀) := mul_lt_mul_of_pos_left hnorm_lt hM₀pos
    _ = r₀ := mul_div_cancel₀ r₀ hM₀pos.ne'

/-- Derive `Diffeomorph.HasTangentChartUniformBounds` directly from
`TauCeti.Manifold.UniformCharts`, using the same chart centres `A.center`. -/
theorem Manifold.UniformCharts.hasTangentChartUniformBounds
    {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {Λ : Set M} (A : Manifold.UniformCharts g Λ)
    (f : M ≃ₘ^1⟮I, I⟯ M) (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ A.center r_ch r_dist L B := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let M₀ : ℝ := max 1 (A.K : ℝ)
  have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le hM₀1
  let r₀ : ℝ := A.radius / M₀
  have hr₀pos : 0 < r₀ := div_pos A.radius_pos hM₀pos
  have hmaps_f : MapsTo f Λ Λ := fun _ hx ↦ hfΛ.subset (mem_image_of_mem f hx)
  have hmaps_fi : MapsTo f.symm Λ Λ := fun _ hx ↦ (f.image_eq_preimage_symm Λ ▸ hfΛ).ge hx
  obtain ⟨Bf, _, hBf⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun _ _ ↦ f.contMDiff.contMDiffAt
  obtain ⟨Bfi, _, hBfi⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun _ _ ↦ f.symm.contMDiff.contMDiffAt
  refine ⟨r₀, r₀, M₀ * M₀, max 1 (max Bf Bfi),
    A.finite_range_center, hr₀pos, hr₀pos, by nlinarith, le_max_left _ _, A.mem_source,
    fun x v hv ↦ I.mem_tangentChartDomain.2 <| A.ball_subset_target x <| by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, map_zero] using
        ((trivializationAt E (TangentSpace I) (A.center x)).continuousLinearMapAt ℝ x)
          |>.mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀pos.le⟩)
          (norm_trivializationAt_le_of_uniformCharts A x).1 0 A.radius hv,
    fun x ↦ ⟨(hBf x x.property).trans ((le_max_left Bf Bfi).trans (le_max_right 1 _)),
      (hBfi x x.property).trans ((le_max_right Bf Bfi).trans (le_max_right 1 _))⟩,
    fun δ hδ ↦ by
      obtain ⟨rf, hrf, hradf⟩ :=
        exists_tangentChart_c1_radius_of_uniformCharts A f.contMDiff hΛ hmaps_f hr₀pos hδ
      obtain ⟨rfi, hrfi, hradfi⟩ :=
        exists_tangentChart_c1_radius_of_uniformCharts A f.symm.contMDiff hΛ hmaps_fi hr₀pos hδ
      refine ⟨min rf rfi, ⟨lt_min hrf.1 hrfi.1, (min_le_left _ _).trans hrf.2⟩, fun x ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hradf x; obtain ⟨h5, h6, h7, h8⟩ := hradfi x
      exact ⟨h1.mono (ball_subset_ball (min_le_left _ _)),
        h5.mono (ball_subset_ball (min_le_right _ _)),
        h2.mono_left (ball_subset_ball (min_le_left _ _)),
        h6.mono_left (ball_subset_ball (min_le_right _ _)),
        fun v hv ↦ h3 v (ball_subset_ball (min_le_left _ _) hv),
        fun w hw ↦ h7 w (ball_subset_ball (min_le_right _ _) hw),
        fun v hv ↦ h4 v (ball_subset_ball (min_le_left _ _) hv),
        fun w hw ↦ h8 w (ball_subset_ball (min_le_right _ _) hw)⟩,
    biLipschitz_of_uniformCharts A, fun x _ hxy ↦
      tangentChartInv_mem_ball_of_uniformCharts A x hxy⟩

/-- **Uniform linearized chart bounds from local bi-Lipschitz chart comparison.** For a `C¹`
diffeomorphism `f` preserving a compact set `Λ ⊆ I.interior M` on a manifold equipped with a
continuous Riemannian tangent bundle and an extended pseudometric satisfying
`I.LocallyBiLipschitzExtChart M`, `Diffeomorph.HasTangentChartUniformBounds` holds. -/
theorem exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    [hR : RiemannianBundle (TangentSpace I : M → Type _)]
    [hcont : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hloc : I.LocallyBiLipschitzExtChart M)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hΛint : Λ ⊆ I.interior M)
    (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B := by
  let g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    hR.g.toContinuousRiemannianMetric hcont
  obtain ⟨A⟩ := Manifold.nonempty_uniformCharts_of_locallyBiLipschitz hloc g hΛ hΛint
  obtain ⟨r_ch, r_dist, L, B, h⟩ := A.hasTangentChartUniformBounds f hΛ hfΛ
  have hReq : (⟨g.toRiemannianMetric⟩ : RiemannianBundle (TangentSpace I : M → Type _)) = hR := by
    cases hR; simp [g]
  exact ⟨A.center, r_ch, r_dist, L, B, by rwa [← hReq]⟩

/-- **Uniform linearized chart bounds over a compact invariant set.** For a `C¹` diffeomorphism `f`
preserving a compact set `Λ ⊆ I.interior M` on a manifold equipped with a continuous Riemannian
metric and an extended pseudometric agreeing with `Manifold.riemannianEDist I` at distances `< ε`,
`Diffeomorph.HasTangentChartUniformBounds` holds for any continuous Riemannian metric `g` on the
tangent bundle (defaulting to the ambient metric), with tangent-space norms measured by `g` and
manifold distances measured by the ambient `edist`. -/
theorem exists_tangentChart_uniform_bounds
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hd : ∀ x y : M, edist x y < ε → edist x y = Manifold.riemannianEDist I x y)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hΛint : Λ ⊆ I.interior M)
    (hfΛ : ⇑f '' Λ = Λ)
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      RiemannianBundle.g.toContinuousRiemannianMetric inferInstance) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B := by
  obtain ⟨A⟩ := Manifold.nonempty_uniformCharts_of_locallyBiLipschitz
    (Manifold.locallyBiLipschitzExtChart_of_edist (I := I) hε hd) g hΛ hΛint
  obtain ⟨r_ch, r_dist, L, B, h⟩ := A.hasTangentChartUniformBounds f hΛ hfΛ
  exact ⟨A.center, r_ch, r_dist, L, B, h⟩

end UniformBounds

end TauCeti
