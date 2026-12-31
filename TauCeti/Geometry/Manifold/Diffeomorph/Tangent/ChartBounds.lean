/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.LinearizedChart.Bounds
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.FiberNorm

/-!
# Uniform linearized chart bounds for diffeomorphisms on compact invariant sets

For a `C¹` diffeomorphism `f` preserving a compact set `Λ` on a boundaryless manifold `M` equipped
with a continuous Riemannian metric and a pseudometric agreeing with `Manifold.riemannianEDist I` at
distances `< 1`, refining a finite subcover of `Λ` by extended chart sources into compact pieces
yields a finite-range family of chart centres `p : Λ → M` satisfying
`Diffeomorph.HasTangentChartUniformBounds`:

* a uniform admissible-displacement and bi-Lipschitz radius against the ambient distance;
* uniform `C¹` derivative bounds for `f` and `f.symm` read in linearized charts;
* optional replacement of the tangent-bundle metric by any other continuous Riemannian metric `g`.

## Main definitions

* `Diffeomorph.HasTangentChartUniformBounds`: packages the uniform finite chart cover, `C¹`
  derivative bounds for `f` and `f.symm`, and bi-Lipschitz estimates against `dist`.

## Main results

* `Diffeomorph.HasTangentChartUniformBounds.symm`: passing to `f.symm` preserves the uniform
  bounds with the same centres, radii, and constants.
* `TauCeti.exists_tangentChart_uniform_bounds_of_locallyBiLipschitz`: existence of uniform
  linearized chart bounds for any pseudometric satisfying `I.LocallyBiLipschitzExtChart M`.
* `TauCeti.exists_tangentChart_uniform_bounds`: existence of a uniform finite chart cover for any
  pseudometric agreeing with `Manifold.riemannianEDist I` at distances `< 1` and any continuous
  Riemannian metric on the tangent bundle (defaulting to the ambient Riemannian metric).
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff Manifold Topology

namespace Diffeomorph

/-- Uniform linearized chart bounds for a `C¹` diffeomorphism `f` preserving a subset `Λ`:
a finite-range family of chart centres `p : Λ → M`, positive radii `r_ch`, `r_dist`, constants
`L, B ≥ 1`, uniform `C¹` derivative-variation bounds for `f` and `f.symm` in linearized charts,
and uniform `L`-bi-Lipschitz comparisons against `dist`. -/
structure HasTangentChartUniformBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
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
  biLipschitz : ∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
    ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
      L⁻¹ * ‖v - w‖ ≤ dist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ∧
      dist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ≤ L * ‖v - w‖
  /-- Nearby points lie in the chart source and map into `ball 0 r_dist` under
  `I.tangentChartInv`. -/
  inv_mem_ball : ∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
    y ∈ (extChartAt I (p x)).source ∧
    I.tangentChartInv (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist

/-- Passing to the inverse diffeomorphism `f.symm` preserves uniform linearized chart bounds with
the same centres, radii, and constants. -/
theorem HasTangentChartUniformBounds.symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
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
  biLipschitz := h.biLipschitz
  inv_mem_ball := h.inv_mem_ball

end Diffeomorph

namespace TauCeti

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

private theorem exists_uniform_c1_radius
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (hfΛ : ⇑f '' Λ = Λ)
    {t : Finset M} {K : M → Set M}
    (hKcomp : ∀ c ∈ t, IsCompact (K c))
    (hKsub : ∀ c ∈ t, K c ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ K (p x))
    {M₀ r_ch B : ℝ} (hM₀pos : 0 < M₀) (hr_ch_pos : 0 < r_ch) (hB1 : 1 ≤ B)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ K c,
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀)
    (hBf : ∀ x : Λ, ‖mfderiv I I f x‖ ≤ B)
    (hBfi : ∀ x : Λ, ‖mfderiv I I f.symm x‖ ≤ B) :
    ∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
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
      (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
        ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ) := by
  intro δ hδ
  have : T1Space M := I.t1Space M
  have hmaps_f : MapsTo f Λ Λ := fun _ hx ↦ hfΛ.subset (mem_image_of_mem f hx)
  have hmaps_fi : MapsTo f.symm Λ Λ := fun _ hx ↦ (f.image_eq_preimage_symm Λ ▸ hfΛ).ge hx
  obtain ⟨rf, hrfpos, hrf⟩ := exists_uniform_tangentChart_c1_radius hmaps_f hKcomp hKsub
    (fun _ _ _ _ ↦ f.contMDiff.contMDiffAt) hp_mem hp_in hM₀pos hM₀bd hδ
  obtain ⟨rfi, hrfipos, hrfi⟩ := exists_uniform_tangentChart_c1_radius hmaps_fi hKcomp hKsub
    (fun _ _ _ _ ↦ f.symm.contMDiff.contMDiffAt) hp_mem hp_in hM₀pos hM₀bd hδ
  let r := min r_ch (min rf (min rfi (r_ch / (B + δ))))
  have hrpos : 0 < r := lt_min hr_ch_pos (lt_min hrfpos (lt_min hrfipos (by positivity)))
  have hrf_le : r ≤ rf := (min_le_right _ _).trans (min_le_left _ _)
  have hrfi_le : r ≤ rfi := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_rch : r ≤ r_ch / (B + δ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, ⟨hrpos, min_le_left _ _⟩, fun x ↦ ?_⟩
  obtain ⟨hcd_f, hinv_f, hfd_f⟩ := hrf x
  obtain ⟨hcd_fi, hinv_fi, hfd_fi⟩ := hrfi x
  exact ⟨hcd_f.mono (ball_subset_ball hrf_le), hcd_fi.mono (ball_subset_ball hrfi_le),
    mapsTo_tangentChart_of_fderiv_bound hr_rch (hKsub (p x) (hp_mem x) (hp_in x)) (hBf x)
      ((hcd_f.mono (ball_subset_ball hrf_le)).differentiableOn one_ne_zero)
      (fun v hv ↦ hfd_f v (ball_subset_ball hrf_le hv)),
    mapsTo_tangentChart_of_fderiv_bound hr_rch (hKsub (p x) (hp_mem x) (hp_in x)) (hBfi x)
      ((hcd_fi.mono (ball_subset_ball hrfi_le)).differentiableOn one_ne_zero)
      (fun w hw ↦ hfd_fi w (ball_subset_ball hrfi_le hw)),
    fun v hv ↦ hinv_f v (ball_subset_ball hrf_le hv),
    fun w hw ↦ hinv_fi w (ball_subset_ball hrfi_le hw),
    fun v hv ↦ hfd_f v (ball_subset_ball hrf_le hv),
    fun w hw ↦ hfd_fi w (ball_subset_ball hrfi_le hw)⟩

/-- **Uniform linearized chart bounds from local bi-Lipschitz chart comparison.** For a `C¹`
diffeomorphism `f` preserving a compact set `Λ` on a boundaryless manifold equipped with a
continuous Riemannian tangent bundle and a pseudometric satisfying `I.LocallyBiLipschitzExtChart M`,
`Diffeomorph.HasTangentChartUniformBounds` holds. -/
theorem exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hloc : I.LocallyBiLipschitzExtChart M)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B := by
  have : T1Space M := I.t1Space M
  obtain ⟨t, ht⟩ := hΛ.elim_finite_subcover (fun c : M ↦ (extChartAt I c).source)
    (fun c ↦ isOpen_extChartAt_source c) fun c _ ↦ mem_iUnion.2 ⟨c, mem_extChartAt_source c⟩
  obtain ⟨K, hKcomp, hKsub, hΛeq⟩ := hΛ.finite_compact_cover t
    (fun c : M ↦ (extChartAt I c).source) (fun c _ ↦ isOpen_extChartAt_source c) ht
  choose p hp_mem hp_in using fun x : Λ ↦
    mem_iUnion₂.1 (show (x : M) ∈ ⋃ i ∈ t, K i by rw [← hΛeq]; exact x.property)
  choose M_c _ hM_cbd using fun c : t ↦
    (hKcomp c.val).exists_trivialization_norm_bounds
      (isContinuousFiberNorm_norm E (TangentSpace I))
      (trivializationAt E (TangentSpace I) c.val)
      (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
        exact hKsub c.val)
  obtain ⟨M₀', hM₀'⟩ := _root_.Finite.exists_le M_c
  let M₀ : ℝ := max 1 M₀'
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hM₀bd (c : M) (hc : c ∈ t) (x : M) (hx : x ∈ K c) :=
    And.intro ((hM_cbd ⟨c, hc⟩ x hx).1.trans ((hM₀' ⟨c, hc⟩).trans (le_max_right (1 : ℝ) _)))
      ((hM_cbd ⟨c, hc⟩ x hx).2.trans ((hM₀' ⟨c, hc⟩).trans (le_max_right (1 : ℝ) _)))
  obtain ⟨r₀, L, hr₀pos, hL1, htarget, hbi, hinv⟩ :=
    exists_uniform_tangentChart_biLipschitz hloc (fun c _ ↦ hKcomp c) (fun c _ ↦ hKsub c)
      hp_mem hp_in hM₀pos hM₀bd
  obtain ⟨Bf, _, hBf⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun _ _ ↦ f.contMDiff.contMDiffAt
  obtain ⟨Bfi, _, hBfi⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun _ _ ↦ f.symm.contMDiff.contMDiffAt
  let B : ℝ := max 1 (max Bf Bfi)
  have hBbd (x : Λ) : ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B :=
    ⟨(hBf x x.property).trans ((le_max_left Bf Bfi).trans (le_max_right 1 _)),
     (hBfi x x.property).trans ((le_max_right Bf Bfi).trans (le_max_right 1 _))⟩
  exact ⟨p, r₀, r₀, L, B,
    ⟨t.finite_toSet.subset (range_subset_iff.2 hp_mem), hr₀pos, hr₀pos, hL1, le_max_left _ _,
      fun x ↦ hKsub (p x) (hp_in x), htarget, hBbd,
      exists_uniform_c1_radius hfΛ (fun c _ ↦ hKcomp c) (fun c _ ↦ hKsub c) hp_mem hp_in hM₀pos
        hr₀pos (le_max_left _ _) hM₀bd (fun x ↦ (hBbd x).1) (fun x ↦ (hBbd x).2),
      hbi, hinv⟩⟩

/-- **Uniform linearized chart bounds over a compact invariant set.** For a `C¹` diffeomorphism `f`
preserving a compact set `Λ` on a boundaryless manifold equipped with a continuous Riemannian
metric and a pseudometric agreeing with `Manifold.riemannianEDist I` at distances `< 1`,
`Diffeomorph.HasTangentChartUniformBounds` holds for any continuous Riemannian metric `g` on the
tangent bundle (defaulting to the ambient metric), with tangent-space norms measured by `g` and
manifold distances measured by the ambient `dist`. -/
theorem exists_tangentChart_uniform_bounds
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, dist x y < 1 → edist x y = Manifold.riemannianEDist I x y)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ)
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      RiemannianBundle.g.toContinuousRiemannianMetric inferInstance) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B := by
  have hloc : I.LocallyBiLipschitzExtChart M :=
    fun _ _ hq ↦
      let ⟨W, hWo, hqW, hWs, C, hC1, hbi⟩ :=
        Manifold.exists_open_biLipschitz_extChartAt_dist (I := I) hd hq
      ⟨W, hWo, hqW, hWs, C, zero_lt_one.trans_le hC1, hbi⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact exists_tangentChart_uniform_bounds_of_locallyBiLipschitz hloc f hΛ hfΛ

end UniformBounds

end TauCeti
