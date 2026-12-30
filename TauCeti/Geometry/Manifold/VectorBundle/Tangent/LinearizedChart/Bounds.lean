/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.LinearizedChart.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Uniform bounds for linearized extended charts on compact sets

Given a compact subset `K` of an extended chart source on a boundaryless real `C¹` manifold with a
Riemannian bundle, this file establishes two standalone uniform estimates:

* `IsCompact.exists_tangentChart_c1_bound`: uniform `C¹` derivative-variation bounds for a map
  `g : M → M'` read in prescribed linearized charts over `K`.
* `IsCompact.exists_tangentChart_biLipschitz`: uniform admissible-displacement radius and
  bi-Lipschitz comparisons between `I.tangentChart` / `I.tangentChartInv` and a pseudometric
  locally bi-Lipschitz to `extChartAt I p` on `K`.
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff Manifold Topology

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

/-- Uniform `C¹` derivative-variation bound for a map `g : M → M'` read in prescribed linearized
charts over a compact set `K ⊆ (extChartAt I p).source`, assuming `[I.Boundaryless]` on the
source. -/
theorem IsCompact.exists_tangentChart_c1_bound [I.Boundaryless]
    {p : M} {q : M'} {g : M → M'} {K : Set M} (hK : IsCompact K)
    (hg : ContMDiffOn I I' 1 g (extChartAt I p).source)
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
  let U : Set E :=
    (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' (g ⁻¹' (extChartAt I' q).source)
  have hUopen : IsOpen U :=
    (hg.continuousOn.comp (continuousOn_extChartAt_symm p)
      fun _ hz ↦ (extChartAt I p).map_target hz).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hGU : ContDiffOn ℝ 1 G U := by
    have h1 := hg.comp (contMDiffOn_extChartAt_symm p) fun _ hz ↦ (extChartAt I p).map_target hz
    exact contMDiffOn_iff_contDiffOn.1 <|
      (contMDiffOn_extChartAt.comp (h1.mono inter_subset_left) fun _ hz ↦ by
        rw [mem_preimage, ← extChartAt_source I']; exact hz.2)
  have hKimg := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKp)
  have hKsub : extChartAt I p '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(extChartAt I p).map_source (hKp hx), ?_⟩
    rw [mem_preimage, mem_preimage, (extChartAt I p).left_inv (hKp hx)]; exact hKq hx
  have hfdU : ContinuousOn (fderiv ℝ G) U := hGU.continuousOn_fderiv_of_isOpen hUopen le_rfl
  obtain ⟨η, hη, hnear⟩ := hKimg.exists_pos_forall_mem_and_dist_lt
    (hUopen.mem_nhdsSet.2 hKsub)
    (fun y hy ↦ hfdU.continuousAt (hUopen.mem_nhds (hKsub hy)))
    (show 0 < δ / (M₀ * M₀) by positivity)
  refine ⟨η / M₀, div_pos hη hM₀, fun x hx ↦ ?_⟩
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have hstep {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) (η / M₀)) :
      extChartAt I p x + Ap v ∈ U ∧
        dist (fderiv ℝ G (extChartAt I p x + Ap v)) (fderiv ℝ G (extChartAt I p x)) <
          δ / (M₀ * M₀) := by
    have hAv : Ap v ∈ ball (0 : E) η := by
      simpa only [map_zero] using
        Ap.mapsTo_ball_div_of_opNorm_le (κ := ⟨M₀, hM₀.le⟩) (hbdp x hx) 0 η hv
    exact hnear (extChartAt I p x) (mem_image_of_mem _ hx) (extChartAt I p x + Ap v)
      (by simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hAv)
  refine ⟨fun _ hv ↦ by rw [ModelWithCorners.tangentChart_def]; exact (hstep hv).1.2, by
    rw [TauCeti.tangentChartInv_comp_comp_tangentChart_eq]
    exact ((trivializationAt E' (TangentSpace I') q).symmL ℝ (g x)).contDiff.comp_contDiffOn
      ((hGU.comp (contDiff_const.add Ap.contDiff).contDiffOn
        fun _ hv ↦ (hstep hv).1).sub contDiffOn_const),
    fun v hv ↦ norm_fderiv_tangentChart_sub_le hM₀ hδ.le
      ((hGU.contDiffAt (hUopen.mem_nhds (hstep hv).1)).differentiableAt one_ne_zero)
      (by simpa only [map_zero, add_zero] using
        (hGU.contDiffAt
          (hUopen.mem_nhds (hKsub (mem_image_of_mem _ hx)))).differentiableAt one_ne_zero)
      (MDifferentiableAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero
        ((hg.contMDiffAt (extChartAt_source_mem_nhds' (hKp hx))).mdifferentiableAt one_ne_zero)
        (hKp hx) (hKq hx))
      (hbdp x hx) (hbdq (g x) (mem_image_of_mem g hx))
      (by rw [← dist_eq_norm]; exact (hstep hv).2.le)⟩

end C1Pair

section BiLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

private theorem tangentChart_biLipschitz_fwd_step {p x : M} {W : Set M} {M₀ C₀ Cq L : ℝ}
    (hM₀pos : 0 < M₀) (hCpos : 0 < Cq) (hCq : Cq ≤ C₀) (hC₀pos : 0 < C₀) (hL : C₀ * M₀ ≤ L)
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

/-- On a compact set `K ⊆ (extChartAt I p).source` of a boundaryless `C¹` manifold
(`[I.Boundaryless]`) with a pseudometric locally bi-Lipschitz to `extChartAt I p` on `K`, the
linearized charts map a small ball around `0` into `I.tangentChartDomain p x` and are uniformly
bi-Lipschitz against `dist`. -/
theorem IsCompact.exists_tangentChart_biLipschitz [I.Boundaryless]
    {p : M} {K : Set M} (hK : IsCompact K) (hKsrc : K ⊆ (extChartAt I p).source)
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
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWopen fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, hWmem ⟨y, hy⟩⟩
  obtain ⟨C₀', hC₀'⟩ := _root_.Finite.exists_le (fun q : t ↦ C q.val)
  let C₀ : ℝ := max 1 C₀'
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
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
  have hLge : C₀ * M₀ ≤ L := le_max_right _ _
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
        ((hC₀' q).trans (le_max_right _ _)) hC₀pos hLge (hKsrc hx) (hWsub q.val)
        (hbd x hx) (hWbi q.val) (hq v hv) (hq w hw),
    fun x hx y hxy ↦ by
      have hxy_lt : dist x y < ρ₁ :=
        hxy.trans_le ((div_le_iff₀ hLpos).2 (by nlinarith [min_le_right (ρ₂ / M₀) (ρ₁ * L / 2)]))
      obtain ⟨q, hqsub⟩ := hleb₁ x hx
      exact tangentChartInv_mem_ball_of_biLipschitz (hCpos q.val)
        ((hC₀' q).trans (le_max_right _ _)) hLge hLpos (hWsub q.val)
        (hqsub (mem_ball_self hρ₁)) (hqsub (by rwa [mem_ball, dist_comm])) (hbd x hx).2
        (fun a ha b hb ↦ (hWbi q.val a ha b hb).1) hxy⟩

end BiLipschitz
