/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.LinearizedChart.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Data.Fintype.Lattice
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Uniform bounds for linearized extended charts on compact sets

Given a compact subset `K` of an extended chart source on a boundaryless real `C¹` manifold with a
Riemannian bundle, this file establishes standalone uniform estimates for linearized extended charts
and finite compact covers:

* `IsCompact.exists_tangentChart_c1_bound`: uniform `C¹` derivative-variation bounds for a map
  `g : M → M'` that is `C¹` at every point of `K`, read in prescribed linearized charts over `K`.
* `TauCeti.mapsTo_tangentChart_of_fderiv_bound`: ball-mapping bound from a derivative-variation
  bound in linearized charts.
* `ModelWithCorners.LocallyBiLipschitzExtChart`: local bi-Lipschitz equivalence between extended
  charts and the manifold pseudometric.
* `IsCompact.exists_tangentChart_biLipschitz`: uniform admissible-displacement radius and
  bi-Lipschitz comparisons between `I.tangentChart` / `I.tangentChartInv` and a pseudometric
  locally bi-Lipschitz to `extChartAt I p` on `K`.
* `TauCeti.tangentChartInv_mem_ball_of_le_of_le`: monotonicity of the inverse bi-Lipschitz ball
  inclusion in the radius and constant.
* `TauCeti.exists_uniform_tangentChart_c1_radius`: uniform `C¹` radius over a finite compact cover.
* `TauCeti.exists_uniform_tangentChart_biLipschitz`: uniform admissible-displacement and
  bi-Lipschitz bounds over a finite compact cover.
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff Manifold Topology

/-- Local bi-Lipschitz equivalence between extended charts and the manifold pseudometric `dist`.
This property depends only on the manifold pseudometric and not on any tangent-bundle norm. -/
abbrev ModelWithCorners.LocallyBiLipschitzExtChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [PseudoMetricSpace M] [ChartedSpace H M] : Prop :=
  ∀ p q : M, q ∈ (extChartAt I p).source →
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖

section C1Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [RiemannianBundle (TangentSpace I' : M' → Type _)]

private theorem norm_fderiv_tangentChart_sub_le {p : M} {q : M'} {x : M} {g : M → M'}
    {v : TangentSpace I x} {M₀ δ : ℝ} (hM₀ : 0 < M₀) (hδ : 0 ≤ δ)
    (hGv : DifferentiableAt ℝ (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v))
    (hG0 : DifferentiableAt ℝ (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0))
    (h0eq : fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 = mfderiv I I' g x)
    (hAp : ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀)
    (hBq : ‖(trivializationAt E' (TangentSpace I') q).symmL ℝ (g x)‖ ≤ M₀)
    (hdiff : ‖fderiv ℝ (extChartAt I' q ∘ g ∘ (extChartAt I p).symm)
        (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) -
      fderiv ℝ (extChartAt I' q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x)‖ ≤ δ / (M₀ * M₀)) :
    ‖fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) v - mfderiv I I' g x‖ ≤ δ := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E' (TangentSpace I') q).symmL ℝ (g x)
  let G := extChartAt I' q ∘ g ∘ (extChartAt I p).symm
  rw [TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt p q x hGv, ← h0eq,
    TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt p q x hG0]
  simp only [map_zero, add_zero]
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  calc ‖Bq ∘L (fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)) ∘L Ap‖
      ≤ ‖Bq‖ * ‖fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)‖ * ‖Ap‖ :=
        ContinuousLinearMap.opNorm_comp_comp_le Bq _ Ap
    _ ≤ M₀ * (δ / (M₀ * M₀)) * M₀ := by gcongr
    _ = δ := by field_simp

/-- Uniform `C¹` derivative-variation bound for a map `g : M → M'` that is `C¹` at every point of
a compact set `K ⊆ (extChartAt I p).source`, read in prescribed linearized charts over `K` and
assuming `[I.Boundaryless]` on the source. -/
theorem IsCompact.exists_tangentChart_c1_bound [I.Boundaryless]
    {p : M} {q : M'} {g : M → M'} {K : Set M} (hK : IsCompact K)
    (hg : ∀ x ∈ K, ContMDiffAt I I' 1 g x)
    (hKp : K ⊆ (extChartAt I p).source) (hKq : MapsTo g K (extChartAt I' q).source)
    {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hbdp : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀)
    (hbdq : ∀ y ∈ g '' K, ‖(trivializationAt E' (TangentSpace I') q).symmL ℝ y‖ ≤ M₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ K,
      (∀ v ∈ ball (0 : TangentSpace I x) r, g (I.tangentChart p x v) ∈ (extChartAt I' q).source) ∧
      ContDiffOn ℝ 1 (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) (ball 0 r) ∧
      ∀ v ∈ ball (0 : TangentSpace I x) r,
        ‖fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) v -
          mfderiv I I' g x‖ ≤ δ := by
  let G := extChartAt I' q ∘ g ∘ (extChartAt I p).symm
  let U : Set E := interior {z ∈ (extChartAt I p).target |
    ContDiffAt ℝ 1 G z ∧ g ((extChartAt I p).symm z) ∈ (extChartAt I' q).source}
  have hGU : ContDiffOn ℝ 1 G U := fun _ hz ↦ (interior_subset hz).2.1.contDiffWithinAt
  have hKimg := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKp)
  have hKsub : extChartAt I p '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hxt : extChartAt I p x ∈ (extChartAt I p).target := (extChartAt I p).map_source (hKp hx)
    have hl : (extChartAt I p).symm (extChartAt I p x) = x := (extChartAt I p).left_inv (hKp hx)
    have hcdG : ContDiffAt ℝ 1 G (extChartAt I p x) :=
      ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm (hl.symm ▸ hg x hx)
        (by rw [(isOpen_extChartAt_target p).interior_eq]; exact hxt) (hl.symm ▸ hKq hx)
    have hsymm : ContinuousAt (g ∘ (extChartAt I p).symm) (extChartAt I p x) :=
      (hg x hx).continuousAt.comp_of_eq
        ((continuousOn_extChartAt_symm p).continuousAt
          ((isOpen_extChartAt_target p).mem_nhds hxt)) hl
    exact mem_interior_iff_mem_nhds.2 <| Filter.inter_mem
      ((isOpen_extChartAt_target p).mem_nhds hxt)
      (Filter.inter_mem (hcdG.eventually (by simp))
        (hsymm.eventually ((isOpen_extChartAt_source q).mem_nhds
          (by simpa only [Function.comp_apply, hl] using hKq hx))))
  have hfdU : ContinuousOn (fderiv ℝ G) U :=
    hGU.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
  obtain ⟨η, hη, hnear⟩ := hKimg.exists_pos_forall_mem_and_dist_lt
    (isOpen_interior.mem_nhdsSet.2 hKsub)
    (fun y hy ↦ hfdU.continuousAt (isOpen_interior.mem_nhds (hKsub hy)))
    (show 0 < δ / (M₀ * M₀) by positivity)
  refine ⟨η / M₀, div_pos hη hM₀, fun x hx ↦ ?_⟩
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have hstep {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) (η / M₀)) :
      extChartAt I p x + Ap v ∈ U ∧
        dist (fderiv ℝ G (extChartAt I p x + Ap v)) (fderiv ℝ G (extChartAt I p x)) <
          δ / (M₀ * M₀) :=
    hnear (extChartAt I p x) (mem_image_of_mem _ hx) (extChartAt I p x + Ap v)
      (by simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, map_zero] using
        Ap.mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀.le⟩) (hbdp x hx) 0 η hv)
  refine ⟨fun _ hv ↦ by
      rw [ModelWithCorners.tangentChart_def]; exact (interior_subset (hstep hv).1).2.2,
    by rw [TauCeti.tangentChartInv_comp_comp_tangentChart_eq]
       exact ((trivializationAt E' (TangentSpace I') q).symmL ℝ (g x)).contDiff.comp_contDiffOn
         ((hGU.comp (contDiff_const.add Ap.contDiff).contDiffOn
           fun _ hv ↦ (hstep hv).1).sub contDiffOn_const),
    fun v hv ↦ norm_fderiv_tangentChart_sub_le hM₀ hδ.le
      ((hGU.contDiffAt (isOpen_interior.mem_nhds (hstep hv).1)).differentiableAt one_ne_zero)
      (by simpa only [map_zero, add_zero] using
        (hGU.contDiffAt
          (isOpen_interior.mem_nhds (hKsub (mem_image_of_mem _ hx)))).differentiableAt one_ne_zero)
      ((hg x hx).continuousAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero (hKp hx) (hKq hx))
      (hbdp x hx) (hbdq (g x) (mem_image_of_mem g hx))
      (by rw [← dist_eq_norm]; exact (hstep hv).2.le)⟩

/-- A map `g : M → M'` read in linearized charts maps `ball 0 r` into `ball 0 r_ch` when its
derivative differs from `mfderiv I I' g x` by at most `δ`, `‖mfderiv I I' g x‖ ≤ B`, and
`r ≤ r_ch / (B + δ)`. -/
theorem TauCeti.mapsTo_tangentChart_of_fderiv_bound
    {p x : M} {q : M'} {g : M → M'} {r r_ch B δ : ℝ}
    (hr_le : r ≤ r_ch / (B + δ)) (hx : x ∈ (extChartAt I p).source)
    (hB : ‖mfderiv I I' g x‖ ≤ B)
    (hd : DifferentiableOn ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) (ball 0 r))
    (hfd : ∀ v ∈ ball (0 : TangentSpace I x) r,
      ‖fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) v - mfderiv I I' g x‖ ≤ δ) :
    MapsTo (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) (ball 0 r) (ball 0 r_ch) := by
  intro v hv
  have hrpos : 0 < r := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have hBnn : 0 ≤ B + δ := by
    have h0 := hfd 0 (mem_ball_self hrpos)
    linarith [norm_nonneg (fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0),
      norm_le_norm_add_norm_sub'
        (fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0) (mfderiv I I' g x),
      norm_sub_rev (mfderiv I I' g x)
        (fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0)]
  have hBpos : 0 < B + δ := hBnn.lt_of_ne' fun h0 ↦ by
    rw [h0, div_zero] at hr_le; linarith
  rw [mem_ball_zero_iff]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := ball (0 : TangentSpace I x) r)
    (f := I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x)
    (fun z hz ↦ hd.differentiableAt (isOpen_ball.mem_nhds hz))
    (C := B + δ) (fun z hz ↦ by
      have := hfd z hz
      linarith [norm_le_norm_add_norm_sub'
        (fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) z) (mfderiv I I' g x),
        norm_sub_rev (mfderiv I I' g x)
          (fderiv ℝ (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) z)])
    (convex_ball _ _) (mem_ball_self hrpos) hv
  have hz0 : (I'.tangentChartInv q (g x) ∘ g ∘ I.tangentChart p x) 0 = 0 := by
    simp [I.tangentChart_zero (show x ∈ (chartAt H p).source by rwa [← extChartAt_source I])]
  rw [hz0, sub_zero, sub_zero] at hmv
  exact hmv.trans_lt <| (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hBpos).trans_le <|
    (mul_le_mul_of_nonneg_left hr_le hBpos.le).trans_eq (mul_div_cancel₀ _ hBpos.ne')

end C1Pair

section BiLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

private theorem tangentChart_biLipschitz_fwd_step {p x : M} {W : Set M} {M₀ C₀ Cq L : ℝ}
    (hM₀pos : 0 < M₀) (hCpos : 0 < Cq) (hCq : Cq ≤ C₀) (hL : C₀ * M₀ ≤ L)
    (hx : x ∈ (extChartAt I p).source) (hWsub : W ⊆ (extChartAt I p).source)
    (hbd : ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀)
    (hWbi : ∀ y ∈ W, ∀ z ∈ W, Cq⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
      dist y z ≤ Cq * ‖extChartAt I p y - extChartAt I p z‖)
    {v w : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      extChartAt I p '' W)
    (hw : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x w ∈
      extChartAt I p '' W) :
    L⁻¹ * ‖v - w‖ ≤ dist (I.tangentChart p x v) (I.tangentChart p x w) ∧
    dist (I.tangentChart p x v) (I.tangentChart p x w) ≤ L * ‖v - w‖ := by
  have hC₀pos : 0 < C₀ := hCpos.trans_le hCq
  obtain ⟨yv, hyvW, hyv_eq⟩ := hv
  obtain ⟨yw, hywW, hyw_eq⟩ := hw
  have hdiff : extChartAt I p yv - extChartAt I p yw =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x (v - w) := by
    rw [hyv_eq, hyw_eq, add_sub_add_left_eq_sub, map_sub]
  have hnorm_up : ‖extChartAt I p yv - extChartAt I p yw‖ ≤ M₀ * ‖v - w‖ := by
    rw [hdiff]; exact ContinuousLinearMap.le_of_opNorm_le _ hbd.1 (v - w)
  have hnorm_lo : M₀⁻¹ * ‖v - w‖ ≤ ‖extChartAt I p yv - extChartAt I p yw‖ := by
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) p ▸ extChartAt_source I p ▸ hx
    have hsymm_eq : (trivializationAt E (TangentSpace I) p).symmL ℝ x
        (extChartAt I p yv - extChartAt I p yw) = v - w := by
      rw [hdiff]; exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hxbase _
    rw [inv_mul_le_iff₀ hM₀pos, ← hsymm_eq]
    exact ContinuousLinearMap.le_of_opNorm_le _ hbd.2 _
  obtain ⟨hlo, hup⟩ := hWbi yv hyvW yw hywW
  rw [ModelWithCorners.tangentChart_def, ← hyv_eq, (extChartAt I p).left_inv (hWsub hyvW),
    ModelWithCorners.tangentChart_def, ← hyw_eq, (extChartAt I p).left_inv (hWsub hywW)]
  refine ⟨?_, ?_⟩
  · calc L⁻¹ * ‖v - w‖ ≤ (C₀ * M₀)⁻¹ * ‖v - w‖ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hC₀pos hM₀pos) hL) (norm_nonneg _)
      _ = C₀⁻¹ * (M₀⁻¹ * ‖v - w‖) := by rw [mul_inv_rev]; ring
      _ ≤ Cq⁻¹ * ‖extChartAt I p yv - extChartAt I p yw‖ :=
          mul_le_mul (inv_anti₀ hCpos hCq) hnorm_lo (by positivity) (by positivity)
      _ ≤ dist yv yw := hlo
  · calc dist yv yw ≤ Cq * ‖extChartAt I p yv - extChartAt I p yw‖ := hup
      _ ≤ C₀ * (M₀ * ‖v - w‖) := mul_le_mul hCq hnorm_up (norm_nonneg _) hC₀pos.le
      _ ≤ L * ‖v - w‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

private theorem tangentChartInv_mem_ball_of_biLipschitz {p x y : M} {W : Set M}
    {M₀ C₀ Cq L r : ℝ}
    (hCpos : 0 < Cq) (hCq : Cq ≤ C₀) (hL : C₀ * M₀ ≤ L) (hLpos : 0 < L)
    (hWsub : W ⊆ (extChartAt I p).source) (hxW : x ∈ W) (hyW : y ∈ W)
    (hbd2 : ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀)
    (hWbi : ∀ a ∈ W, ∀ b ∈ W, Cq⁻¹ * ‖extChartAt I p a - extChartAt I p b‖ ≤ dist a b)
    (hxy : dist x y < r / L) :
    y ∈ (extChartAt I p).source ∧ I.tangentChartInv p x y ∈ ball (0 : TangentSpace I x) r := by
  refine ⟨hWsub hyW, mem_ball_zero_iff.2 ?_⟩
  rw [ModelWithCorners.tangentChartInv_def]
  have hle_ext : ‖extChartAt I p x - extChartAt I p y‖ ≤ C₀ * dist x y := by
    have h1 := hWbi x hxW y hyW
    rw [inv_mul_le_iff₀ hCpos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCq dist_nonneg)
  have hM₀nn : 0 ≤ M₀ := (ContinuousLinearMap.opNorm_nonneg _).trans hbd2
  calc ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x)‖
      ≤ M₀ * ‖extChartAt I p x - extChartAt I p y‖ := by
        rw [← norm_sub_rev]; exact ContinuousLinearMap.le_of_opNorm_le _ hbd2 _
    _ ≤ M₀ * (C₀ * dist x y) := by gcongr
    _ = C₀ * M₀ * dist x y := by ring
    _ ≤ L * dist x y := mul_le_mul_of_nonneg_right hL dist_nonneg
    _ < L * (r / L) := mul_lt_mul_of_pos_left hxy hLpos
    _ = r := mul_div_cancel₀ _ hLpos.ne'

/-- If `I.tangentChart p x` satisfies a lower bi-Lipschitz bound from `0` on `ball 0 r_c` with
constant `L_c > 0` and `I.tangentChartInv p x` maps the `dist`-ball of radius `r_c / L_c` into
`ball 0 r_c`, then for any `r_dist ≤ r_c` and `L_c ≤ L`, `I.tangentChartInv p x` maps the
`dist`-ball of radius `r_dist / L` into `ball 0 r_dist`. -/
theorem TauCeti.tangentChartInv_mem_ball_of_le_of_le
    {p x y : M} {r_dist L r_c L_c : ℝ}
    (hL_cpos : 0 < L_c) (hr_le : r_dist ≤ r_c) (hL_le : L_c ≤ L)
    (hx : x ∈ (extChartAt I p).source)
    (hbl_fwd : ∀ v ∈ ball (0 : TangentSpace I x) r_c,
      L_c⁻¹ * ‖v‖ ≤ dist (I.tangentChart p x v) x)
    (hbl_inv : dist x y < r_c / L_c →
      y ∈ (extChartAt I p).source ∧ I.tangentChartInv p x y ∈ ball (0 : TangentSpace I x) r_c)
    (hxy : dist x y < r_dist / L) :
    y ∈ (extChartAt I p).source ∧ I.tangentChartInv p x y ∈ ball (0 : TangentSpace I x) r_dist := by
  have hLpos : 0 < L := hL_cpos.trans_le hL_le
  have hr_dist_pos : 0 < r_dist := by
    by_contra h
    have : r_dist / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hLpos.le
    linarith [dist_nonneg (x := x) (y := y)]
  have hdiv : r_dist / L ≤ r_c / L_c :=
    div_le_div₀ (hr_dist_pos.trans_le hr_le).le hr_le hL_cpos hL_le
  obtain ⟨hmem, hball⟩ := hbl_inv (hxy.trans_le hdiv)
  refine ⟨hmem, mem_ball_zero_iff.2 ?_⟩
  have hfw := hbl_fwd (I.tangentChartInv p x y) hball
  have hx' : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  have hmem' : y ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  rw [I.tangentChart_tangentChartInv hx' hmem', dist_comm] at hfw
  have hnorm : ‖I.tangentChartInv p x y‖ ≤ L_c * dist x y := by
    rwa [inv_mul_le_iff₀ hL_cpos] at hfw
  exact (hnorm.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)).trans_lt <|
    (mul_lt_mul_of_pos_left hxy hLpos).trans_eq (mul_div_cancel₀ _ hLpos.ne')

/-- On a compact set `K` of a boundaryless `C¹` manifold (`[I.Boundaryless]`) equipped with a
pseudometric locally bi-Lipschitz to `extChartAt I p` on `K` and uniform operator-norm bounds on
the tangent-bundle trivialization at `p` and its inverse over `K`, there exist `r > 0` and `L ≥ 1`
such that `ball 0 r ⊆ I.tangentChartDomain p x`, `I.tangentChart p x` is `L`-bi-Lipschitz on
`ball 0 r` against `dist`, and points within distance `r / L` of `x` lie in
`(extChartAt I p).source` and map into `ball 0 r` under `I.tangentChartInv p x`. -/
theorem IsCompact.exists_tangentChart_biLipschitz [I.Boundaryless]
    {p : M} {K : Set M} (hK : IsCompact K)
    (hloc : ∀ q ∈ K, ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖)
    {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hbd : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀) :
    ∃ r > 0, ∃ L : ℝ, 1 ≤ L ∧
      (∀ x ∈ K, ∀ v ∈ ball (0 : TangentSpace I x) r, v ∈ I.tangentChartDomain p x) ∧
      (∀ x ∈ K, ∀ v ∈ ball (0 : TangentSpace I x) r, ∀ w ∈ ball (0 : TangentSpace I x) r,
        L⁻¹ * ‖v - w‖ ≤ dist (I.tangentChart p x v) (I.tangentChart p x w) ∧
        dist (I.tangentChart p x v) (I.tangentChart p x w) ≤ L * ‖v - w‖) ∧
      (∀ x ∈ K, ∀ y : M, dist x y < r / L →
        y ∈ (extChartAt I p).source ∧ I.tangentChartInv p x y ∈ ball (0 : TangentSpace I x) r) := by
  choose W hWopen hWmem hWsub C hCpos hWbi using fun q : K ↦ hloc q.val q.property
  have hKsrc : K ⊆ (extChartAt I p).source := fun x hx ↦ hWsub ⟨x, hx⟩ (hWmem ⟨x, hx⟩)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWopen fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, hWmem ⟨y, hy⟩⟩
  obtain ⟨C₀', hC₀'⟩ := _root_.Finite.exists_le (fun q : t ↦ C q.val)
  let C₀ : ℝ := max 1 C₀'
  obtain ⟨ρ₁, hρ₁, hleb₁⟩ := lebesgue_number_lemma_of_metric hK (ι := {q // q ∈ t})
    (c := fun q ↦ W q.val) (fun q ↦ hWopen q.val) fun y hy ↦ by
      obtain ⟨q, hqt, hyq⟩ := mem_iUnion₂.1 (ht hy); exact mem_iUnion.2 ⟨⟨q, hqt⟩, hyq⟩
  have hKimg := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKsrc)
  obtain ⟨ρ₂, hρ₂, hleb₂⟩ := lebesgue_number_lemma_of_metric hKimg (ι := {q // q ∈ t})
    (c := fun q ↦ extChartAt I p '' W q.val)
    (fun q ↦ (hWopen q.val).image_extChartAt p (hWsub q.val))
    fun _ ⟨y, hy, hyz⟩ ↦ by
      obtain ⟨q, hqt, hyq⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨q, hqt⟩, hyz ▸ mem_image_of_mem _ hyq⟩
  let L : ℝ := max 1 (C₀ * M₀)
  have hLpos : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let r : ℝ := min (ρ₂ / M₀) (ρ₁ * L / 2)
  have hmap_in {x : M} (hx : x ∈ K) :
      ∃ q : {q // q ∈ t}, ∀ u ∈ ball (0 : TangentSpace I x) r,
        extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x u ∈
          extChartAt I p '' W q.val := by
    obtain ⟨q, hqsub⟩ := hleb₂ (extChartAt I p x) (mem_image_of_mem _ hx)
    let Ax := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
    refine ⟨q, fun u hu ↦ hqsub ?_⟩
    have hAu : Ax u ∈ ball (0 : E) ρ₂ := by
      simpa only [map_zero] using
        Ax.mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀.le⟩) (hbd x hx).1 0 ρ₂
          (ball_subset_ball (min_le_left _ _) hu)
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hAu
  refine ⟨r, lt_min (div_pos hρ₂ hM₀) (div_pos (mul_pos hρ₁ hLpos) two_pos), L, le_max_left _ _,
    fun x hx v hv ↦ by
      obtain ⟨q, hq⟩ := hmap_in hx; obtain ⟨_, hyW, hyeq⟩ := hq v hv
      exact I.mem_tangentChartDomain.2
        (hyeq ▸ (extChartAt I p).map_source (hWsub q.val hyW)),
    fun x hx v hv w hw ↦ let ⟨q, hq⟩ := hmap_in hx
      tangentChart_biLipschitz_fwd_step hM₀ (hCpos q.val)
        ((hC₀' q).trans (le_max_right _ _)) (le_max_right _ _) (hKsrc hx) (hWsub q.val)
        (hbd x hx) (hWbi q.val) (hq v hv) (hq w hw),
    fun x hx y hxy ↦ by
      have hxy_lt : dist x y < ρ₁ :=
        hxy.trans_le ((div_le_iff₀ hLpos).2 (by nlinarith [min_le_right (ρ₂ / M₀) (ρ₁ * L / 2)]))
      obtain ⟨q, hqsub⟩ := hleb₁ x hx
      exact tangentChartInv_mem_ball_of_biLipschitz (hCpos q.val)
        ((hC₀' q).trans (le_max_right _ _)) (le_max_right _ _) hLpos (hWsub q.val)
        (hqsub (mem_ball_self hρ₁)) (hqsub (by rwa [mem_ball, dist_comm])) (hbd x hx).2
        (fun a ha b hb ↦ (hWbi q.val a ha b hb).1) hxy⟩

end BiLipschitz

namespace TauCeti

section FiniteCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Uniform `C¹` radius and derivative-variation bound for a map `g : M → M` preserving a subset
`Λ` covered by finitely many compact sets `K c ⊆ (extChartAt I c).source` (`c ∈ t`), assuming `g`
is `C¹` at every point of each `K c`. -/
theorem exists_uniform_tangentChart_c1_radius
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {g : M → M} {Λ : Set M} (hgΛ : MapsTo g Λ Λ)
    {t : Finset M} {K : M → Set M}
    (hKcomp : ∀ c ∈ t, IsCompact (K c))
    (hKsub : ∀ c ∈ t, K c ⊆ (extChartAt I c).source)
    (hg : ∀ c ∈ t, ∀ x ∈ K c, ContMDiffAt I I 1 g x)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ K (p x))
    {M₀ : ℝ} (hM₀pos : 0 < M₀)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ K c,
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
  have hKpair (q : t × t) : IsCompact (K q.1.val ∩ g ⁻¹' K q.2.val) :=
    (hKcomp q.1.val q.1.property).of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed
        (fun x hx ↦ (hg q.1.val q.1.property x hx).continuousAt.continuousWithinAt)
        (hKcomp q.1.val q.1.property).isClosed (hKcomp q.2.val q.2.property).isClosed)
      inter_subset_left
  choose rg hrgpos hrg using fun q : t × t ↦
    (hKpair q).exists_tangentChart_c1_bound
      (fun x hx ↦ hg q.1.val q.1.property x hx.1)
      (inter_subset_left.trans (hKsub q.1.val q.1.property))
      (fun _ hx ↦ hKsub q.2.val q.2.property hx.2) hM₀pos
      (fun x hx ↦ (hM₀bd q.1.val q.1.property x hx.1).1)
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hM₀bd q.2.val q.2.property (g x) hx.2).2) hδ
  obtain ⟨r, hrpos, hrle⟩ := Finite.exists_pos_forall_le_of_pos rg
  refine ⟨r, hrpos, fun x ↦ ?_⟩
  let gx : Λ := ⟨g x, hgΛ x.property⟩
  have hle : r ≤ rg (⟨p x, hp_mem x⟩, ⟨p gx, hp_mem gx⟩) := hrle _ (hrgpos _)
  obtain ⟨hsrc, hcd, hfd⟩ :=
    hrg (⟨p x, hp_mem x⟩, ⟨p gx, hp_mem gx⟩) x ⟨hp_in x, hp_in gx⟩
  exact ⟨hcd.mono (ball_subset_ball hle),
    fun v hv ↦ I.tangentChart_tangentChartInv
      (extChartAt_source I (p gx) ▸ hKsub (p gx) (hp_mem gx) (hp_in gx))
      (extChartAt_source I (p gx) ▸ hsrc v (ball_subset_ball hle hv)),
    fun v hv ↦ hfd v (ball_subset_ball hle hv)⟩

/-- Uniform admissible-displacement radius and bi-Lipschitz estimates over a finite compact cover
`K c ⊆ (extChartAt I c).source` (`c ∈ t`) of a subset `Λ`, given `I.LocallyBiLipschitzExtChart M`
and uniform trivialization operator-norm bounds. -/
theorem exists_uniform_tangentChart_biLipschitz
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hloc : I.LocallyBiLipschitzExtChart M)
    {Λ : Set M} {t : Finset M} {K : M → Set M}
    (hKcomp : ∀ c ∈ t, IsCompact (K c))
    (hKsub : ∀ c ∈ t, K c ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ K (p x))
    {M₀ : ℝ} (hM₀pos : 0 < M₀)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ K c,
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
    (hKcomp c.val c.property).exists_tangentChart_biLipschitz
      (fun q hq ↦ hloc c.val q (hKsub c.val c.property hq)) hM₀pos
      (fun x hx ↦ hM₀bd c.val c.property x hx)
  obtain ⟨r₀, hr₀pos, hr₀le⟩ := Finite.exists_pos_forall_le_of_pos r_bl
  obtain ⟨L', hL'⟩ := _root_.Finite.exists_le L_c
  let L : ℝ := max 1 L'
  refine ⟨r₀, L, hr₀pos, le_max_left _ _,
    fun x v hv ↦ htarget ⟨p x, hp_mem x⟩ x (hp_in x) v
      (ball_subset_ball (hr₀le _ (hr_blpos _)) hv),
    fun x v hv w hw ↦ by
      let c : t := ⟨p x, hp_mem x⟩
      have hle_L : L_c c ≤ L := (hL' c).trans (le_max_right _ _)
      have hbi := hbl_fwd c x (hp_in x)
        v (ball_subset_ball (hr₀le c (hr_blpos c)) hv)
        w (ball_subset_ball (hr₀le c (hr_blpos c)) hw)
      exact ⟨(mul_le_mul_of_nonneg_right
          (inv_anti₀ (by linarith [hL_c1 c]) hle_L) (norm_nonneg _)).trans hbi.1,
        hbi.2.trans (mul_le_mul_of_nonneg_right hle_L (norm_nonneg _))⟩,
    fun x y hxy ↦ by
      let c : t := ⟨p x, hp_mem x⟩
      have hx' : (x : M) ∈ (chartAt H (p x)).source :=
        extChartAt_source I (p x) ▸ hKsub (p x) (hp_mem x) (hp_in x)
      exact tangentChartInv_mem_ball_of_le_of_le (zero_lt_one.trans_le (hL_c1 c))
        (hr₀le c (hr_blpos c)) ((hL' c).trans (le_max_right _ _))
        (hKsub (p x) (hp_mem x) (hp_in x))
        (fun v hv ↦ by
          have h := (hbl_fwd c x (hp_in x) v hv 0 (mem_ball_self (hr_blpos c))).1
          simpa only [c, sub_zero, I.tangentChart_zero hx'] using h)
        (hbl_inv c x (hp_in x) y) hxy⟩

end FiniteCover

end TauCeti
