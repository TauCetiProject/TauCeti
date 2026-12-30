/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.LinearizedChart.Bounds
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Order
import TauCeti.Data.Fintype.Lattice
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.FiberNorm

/-!
# Uniform linearized chart bounds for diffeomorphisms on compact invariant sets

For a `C¹` diffeomorphism `f` preserving a compact set `Λ` on a boundaryless manifold `M` equipped
with a continuous Riemannian metric and a metric truncating `Manifold.riemannianEDist I` at `1`,
covering `Λ` by finitely many open balls whose closures lie in extended chart sources yields a
finite-range family of chart centres `p : Λ → M` satisfying
`Diffeomorph.HasTangentChartUniformBounds`:

* a uniform admissible-displacement and bi-Lipschitz radius against the ambient truncated distance;
* uniform `C¹` derivative bounds for `f` and `f.symm` read in linearized charts;
* optional replacement of the tangent-bundle metric by any other continuous Riemannian metric `g`.

## Main definitions

* `Diffeomorph.HasTangentChartUniformBounds`: packages the uniform finite chart cover, `C¹`
  derivative bounds for `f` and `f.symm`, and bi-Lipschitz estimates against `dist`.

## Main results

* `TauCeti.exists_tangentChart_uniform_bounds`: existence of a uniform finite chart cover with
  respect to any continuous Riemannian metric on the tangent bundle (defaulting to the ambient
  Riemannian metric).
-/

public section

noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Diffeomorph

/-- Uniform linearized chart bounds for a `C¹` diffeomorphism `f` preserving a subset `Λ`:
a finite-range family of chart centres `p : Λ → M`, positive radii `r_ch`, `r_dist`, constants
`L, B ≥ 1`, uniform `C¹` derivative-variation bounds for `f` and `f.symm` in linearized charts,
and uniform `L`-bi-Lipschitz comparisons against `dist`. -/
structure HasTangentChartUniformBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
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

end Diffeomorph

namespace TauCeti

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Local bi-Lipschitz equivalence between extended charts and the manifold metric `dist`.
This property depends only on the manifold metric and not on the tangent-bundle inner product. -/
private abbrev LocallyBiLipschitzExtChart : Prop :=
  ∀ p q : M, q ∈ (extChartAt I p).source →
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖

variable {I M}

omit [I.Boundaryless] in
private theorem mapsTo_tangentChart_of_fderiv_bound
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {p q x : M} {g : M → M} {r r_ch B δ : ℝ} (hrpos : 0 < r) (hBpos : 0 < B + δ)
    (hr_le : r ≤ r_ch / (B + δ)) (hx : x ∈ (extChartAt I p).source)
    (hB : ‖mfderiv I I g x‖ ≤ B)
    (hcd : ContDiffOn ℝ 1 (I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) (ball 0 r))
    (hfd : ∀ v ∈ ball (0 : TangentSpace I x) r,
      ‖fderiv ℝ (I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) v - mfderiv I I g x‖ ≤ δ) :
    MapsTo (I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) (ball 0 r) (ball 0 r_ch) := by
  intro v hv
  rw [mem_ball_zero_iff]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := ball (0 : TangentSpace I x) r)
    (f := I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x)
    (fun z hz ↦ (hcd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz))
    (C := B + δ) (fun z hz ↦ by
      have := hfd z hz
      linarith [norm_le_norm_add_norm_sub'
        (fderiv ℝ (I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) z) (mfderiv I I g x),
        norm_sub_rev (mfderiv I I g x)
          (fderiv ℝ (I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) z)])
    (convex_ball _ _) (mem_ball_self hrpos) hv
  have hz0 : (I.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 = 0 := by
    simp [I.tangentChart_zero (show x ∈ (chartAt H p).source by rwa [← extChartAt_source I])]
  rw [hz0, sub_zero, sub_zero] at hmv
  exact hmv.trans_lt <| (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hBpos).trans_le <|
    (mul_le_mul_of_nonneg_left hr_le hBpos.le).trans_eq (mul_div_cancel₀ _ hBpos.ne')

private theorem exists_uniform_c1_radius_one
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {g : M → M} (hg : ContMDiff I I 1 g) {Λ : Set M} (hgΛ : MapsTo g Λ Λ)
    {t : Finset M} {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ : ℝ} (hM₀pos : 0 < M₀)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x : Λ,
      let gx : Λ := ⟨g x, hgΛ x.property⟩
      let G := I.tangentChartInv (p gx) (g x) ∘ g ∘ I.tangentChart (p x) x
      ContDiffOn ℝ 1 G (ball 0 r) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
        I.tangentChart (p gx) (g x) (G v) = g (I.tangentChart (p x) x v)) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ G v - mfderiv I I g x‖ ≤ δ) := by
  have hKpair (q : t × t) :=
    (hUcomp q.1.val).inter_right ((hUcomp q.2.val).isClosed.preimage hg.continuous)
  choose rg hrgpos hrg using fun q : t × t ↦
    (hKpair q).exists_tangentChart_c1_bound hg.contMDiffOn
      (inter_subset_left.trans (hUsub q.1.val)) (fun _ hx ↦ hUsub q.2.val hx.2) hM₀pos
      (fun x hx ↦ (hM₀bd q.1.val q.1.property x hx.1).1)
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hM₀bd q.2.val q.2.property (g x) hx.2).2) hδ
  obtain ⟨r, hrpos, hrle⟩ := Finite.exists_pos_forall_le_of_pos rg
  refine ⟨r, hrpos, fun x ↦ ?_⟩
  let gx : Λ := ⟨g x, hgΛ x.property⟩
  have hle : r ≤ rg (⟨p x, hp_mem x⟩, ⟨p gx, hp_mem gx⟩) := hrle _ (hrgpos _)
  obtain ⟨hsrc, hcd, hfd⟩ :=
    hrg (⟨p x, hp_mem x⟩, ⟨p gx, hp_mem gx⟩) x ⟨subset_closure (hp_in x), subset_closure (hp_in gx)⟩
  exact ⟨hcd.mono (ball_subset_ball hle),
    fun v hv ↦ I.tangentChart_tangentChartInv
      (extChartAt_source I (p gx) ▸ hUsub (p gx) (subset_closure (hp_in gx)))
      (extChartAt_source I (p gx) ▸ hsrc v (ball_subset_ball hle hv)),
    fun v hv ↦ hfd v (ball_subset_ball hle hv)⟩

private theorem exists_uniform_c1_radius
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (hfΛ : ⇑f '' Λ = Λ)
    {t : Finset M} {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ r_ch B : ℝ} (hM₀pos : 0 < M₀) (hr_ch_pos : 0 < r_ch) (hB1 : 1 ≤ B)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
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
  have hmaps_f : MapsTo f Λ Λ := fun _ hx ↦ hfΛ.subset (mem_image_of_mem f hx)
  have hmaps_fi : MapsTo f.symm Λ Λ := fun _ hx ↦ (f.image_eq_preimage_symm Λ ▸ hfΛ).ge hx
  obtain ⟨rf, hrfpos, hrf⟩ := exists_uniform_c1_radius_one f.contMDiff hmaps_f hUcomp hUsub
    hp_mem hp_in hM₀pos hM₀bd hδ
  obtain ⟨rfi, hrfipos, hrfi⟩ := exists_uniform_c1_radius_one f.symm.contMDiff hmaps_fi hUcomp
    hUsub hp_mem hp_in hM₀pos hM₀bd hδ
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
    mapsTo_tangentChart_of_fderiv_bound hrpos (by linarith) hr_rch
      (hUsub (p x) (subset_closure (hp_in x))) (hBf x)
      (hcd_f.mono (ball_subset_ball hrf_le)) (fun v hv ↦ hfd_f v (ball_subset_ball hrf_le hv)),
    mapsTo_tangentChart_of_fderiv_bound hrpos (by linarith) hr_rch
      (hUsub (p x) (subset_closure (hp_in x))) (hBfi x)
      (hcd_fi.mono (ball_subset_ball hrfi_le)) (fun w hw ↦ hfd_fi w (ball_subset_ball hrfi_le hw)),
    fun v hv ↦ hinv_f v (ball_subset_ball hrf_le hv),
    fun w hw ↦ hinv_fi w (ball_subset_ball hrfi_le hw),
    fun v hv ↦ hfd_f v (ball_subset_ball hrf_le hv),
    fun w hw ↦ hfd_fi w (ball_subset_ball hrfi_le hw)⟩

omit [I.Boundaryless] in
private theorem tangentChartInv_mem_ball_of_le_of_le
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x y : M} {r_dist L r_c L_c : ℝ}
    (hL_c1 : 1 ≤ L_c) (hr_c : 0 < r_c) (hr_le : r_dist ≤ r_c) (hL_le : L_c ≤ L)
    (hx : x ∈ (extChartAt I p).source)
    (hbl_fwd : ∀ v ∈ ball (0 : TangentSpace I x) r_c, ∀ w ∈ ball (0 : TangentSpace I x) r_c,
      L_c⁻¹ * ‖v - w‖ ≤ dist (I.tangentChart p x v) (I.tangentChart p x w))
    (hbl_inv : ∀ z : M, dist x z < r_c / L_c →
      z ∈ (extChartAt I p).source ∧ I.tangentChartInv p x z ∈ ball (0 : TangentSpace I x) r_c)
    (hxy : dist x y < r_dist / L) :
    y ∈ (extChartAt I p).source ∧ I.tangentChartInv p x y ∈ ball (0 : TangentSpace I x) r_dist := by
  have hdiv : r_dist / L ≤ r_c / L_c := div_le_div₀ hr_c.le hr_le (by linarith) hL_le
  obtain ⟨hmem, hball⟩ := hbl_inv y (hxy.trans_le hdiv)
  refine ⟨hmem, mem_ball_zero_iff.2 ?_⟩
  have hfw := hbl_fwd (I.tangentChartInv p x y) hball 0 (mem_ball_self hr_c)
  have hx' : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  have hmem' : y ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  rw [sub_zero, I.tangentChart_tangentChartInv hx' hmem', I.tangentChart_zero hx', dist_comm] at hfw
  have hnorm : ‖I.tangentChartInv p x y‖ ≤ L_c * dist x y := by
    rwa [inv_mul_le_iff₀ (by linarith)] at hfw
  exact (hnorm.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)).trans_lt <|
    (mul_lt_mul_of_pos_left hxy (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith))

private theorem exists_uniform_biLipschitz_cover
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    {Λ : Set M} {t : Finset M} {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ : ℝ} (hM₀pos : 0 < M₀)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀) :
    ∃ r₀ L : ℝ, 0 < r₀ ∧ 1 ≤ L ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r₀, v ∈ I.tangentChartDomain (p x) x) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r₀,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r₀,
          L⁻¹ * ‖v - w‖ ≤ dist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ∧
          dist (I.tangentChart (p x) x v) (I.tangentChart (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r₀ / L →
        y ∈ (extChartAt I (p x)).source ∧
        I.tangentChartInv (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r₀) := by
  choose r_bl hr_blpos L_c hL_c1 htarget hbl_fwd hbl_inv using fun c : t ↦
    (hUcomp c.val).exists_tangentChart_biLipschitz (hUsub c.val)
      (fun q hq ↦ hloc c.val q (hUsub c.val hq)) hM₀pos
      (fun x hx ↦ hM₀bd c.val c.property x hx)
  obtain ⟨r₀, hr₀pos, hr₀le⟩ := Finite.exists_pos_forall_le_of_pos r_bl
  obtain ⟨L', hL'⟩ := _root_.Finite.exists_le L_c
  let L : ℝ := max 1 L'
  refine ⟨r₀, L, hr₀pos, le_max_left _ _,
    fun x v hv ↦ htarget ⟨p x, hp_mem x⟩ x (subset_closure (hp_in x)) v
      (ball_subset_ball (hr₀le _ (hr_blpos _)) hv),
    fun x v hv w hw ↦ by
      let c : t := ⟨p x, hp_mem x⟩
      have hle_L : L_c c ≤ L := (hL' c).trans (le_max_right _ _)
      have hbi := hbl_fwd c x (subset_closure (hp_in x))
        v (ball_subset_ball (hr₀le c (hr_blpos c)) hv)
        w (ball_subset_ball (hr₀le c (hr_blpos c)) hw)
      exact ⟨(mul_le_mul_of_nonneg_right
          (inv_anti₀ (by linarith [hL_c1 c]) hle_L) (norm_nonneg _)).trans hbi.1,
        hbi.2.trans (mul_le_mul_of_nonneg_right hle_L (norm_nonneg _))⟩,
    fun x y hxy ↦ by
      let c : t := ⟨p x, hp_mem x⟩
      exact tangentChartInv_mem_ball_of_le_of_le (hL_c1 c) (hr_blpos c)
        (hr₀le c (hr_blpos c)) ((hL' c).trans (le_max_right _ _))
        (hUsub (p x) (subset_closure (hp_in x)))
        (fun v hv w hw ↦ (hbl_fwd c x (subset_closure (hp_in x)) v hv w hw).1)
        (hbl_inv c x (subset_closure (hp_in x))) hxy⟩

private theorem exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B := by
  -- Cover `Λ` by finitely many open sets whose closures in `Λ` are compact inside chart sources.
  choose ρ hρpos hρsub using fun c : M ↦
    Metric.isOpen_iff.1 (isOpen_extChartAt_source (I := I) c) c (mem_extChartAt_source (I := I) c)
  let W (c : M) : Set M := ball c (ρ c / 2)
  obtain ⟨t, ht⟩ := hΛ.elim_finite_subcover W (fun _ ↦ isOpen_ball) fun c _ ↦
    mem_iUnion.2 ⟨c, mem_ball_self (half_pos (hρpos c))⟩
  let U (c : M) : Set M := Λ ∩ W c
  have hUcomp (c : M) : IsCompact (closure (U c)) :=
    hΛ.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_left hΛ.isClosed)
  have hUsub (c : M) : closure (U c) ⊆ (extChartAt I c).source :=
    ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall).trans
      ((closedBall_subset_ball (half_lt_self (hρpos c))).trans (hρsub c))
  choose p hp_mem hp_W using fun x : Λ ↦ mem_iUnion₂.1 (ht x.property)
  have hp_in (x : Λ) : (x : M) ∈ U (p x) := ⟨x.property, hp_W x⟩
  -- Uniform operator-norm bound on the trivializations over the finite cover.
  choose M_c _ hM_cbd using fun c : t ↦
    (hUcomp c.val).exists_trivialization_norm_bounds (trivializationAt E (TangentSpace I) c.val)
      (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
        exact hUsub c.val)
  obtain ⟨M₀', hM₀'⟩ := _root_.Finite.exists_le M_c
  let M₀ : ℝ := max 1 M₀'
  have hM₀pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hM₀bd (c : M) (hc : c ∈ t) (x : M) (hx : x ∈ closure (U c)) :=
    And.intro ((hM_cbd ⟨c, hc⟩ x hx).1.trans ((hM₀' ⟨c, hc⟩).trans (le_max_right (1 : ℝ) _)))
      ((hM_cbd ⟨c, hc⟩ x hx).2.trans ((hM₀' ⟨c, hc⟩).trans (le_max_right (1 : ℝ) _)))
  -- Uniform target-membership and bi-Lipschitz radius, and derivative bound on `Λ`.
  obtain ⟨r₀, L, hr₀pos, hL1, htarget, hbi, hinv⟩ :=
    exists_uniform_biLipschitz_cover hloc hUcomp hUsub hp_mem hp_in hM₀pos hM₀bd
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
      fun x ↦ hUsub (p x) (subset_closure (hp_in x)), htarget, hBbd,
      exists_uniform_c1_radius hfΛ hUcomp hUsub hp_mem hp_in hM₀pos hr₀pos
        (le_max_left _ _) hM₀bd (fun x ↦ (hBbd x).1) (fun x ↦ (hBbd x).2),
      hbi, hinv⟩⟩

/-- **Uniform linearized chart bounds over a compact invariant set.** For a `C¹` diffeomorphism `f`
preserving a compact set `Λ` on a boundaryless manifold equipped with a continuous Riemannian
metric and the truncated Riemannian distance `min 1 ρ`, `Diffeomorph.HasTangentChartUniformBounds`
holds for any continuous Riemannian metric `g` on the tangent bundle (defaulting to the ambient
metric), with tangent-space norms measured by `g` and manifold distances measured by the ambient
`dist`. -/
theorem exists_tangentChart_uniform_bounds
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y))
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ)
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      RiemannianBundle.g.toContinuousRiemannianMetric inferInstance) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      f.HasTangentChartUniformBounds hfΛ p r_ch r_dist L B := by
  have hloc : LocallyBiLipschitzExtChart I M :=
    fun _ _ hq ↦
      let ⟨W, hWo, hqW, hWs, C, hC1, hbi⟩ :=
        Manifold.exists_open_biLipschitz_extChartAt_dist (I := I) hd hq
      ⟨W, hWo, hqW, hWs, C, zero_lt_one.trans_le hC1, hbi⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact exists_tangentChart_uniform_bounds_of_locallyBiLipschitz hloc f hΛ hfΛ

end UniformBounds

end TauCeti
