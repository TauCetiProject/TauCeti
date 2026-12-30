/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.LinearizedChart
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Data.Fintype.Lattice
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.ExtChartAt.LocallyCompact
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Norm
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Uniform linearized chart bounds for diffeomorphisms on compact invariant sets

For a `C¹` diffeomorphism `f` preserving a compact set `Λ` on a **finite-dimensional** boundaryless
manifold `M` equipped with a continuous Riemannian metric and a metric truncating
`Manifold.riemannianEDist I` at `1`, covering `Λ` by finitely many precompact open subsets of
extended chart sources yields a finite-range family of chart centres `p : Λ → M` with:

* a uniform target-membership and bi-Lipschitz radius against the ambient truncated distance;
* uniform `C¹` derivative bounds for `f` and `f.symm` read in linearized charts;
* transfer of these bounds to any other continuous Riemannian metric on the tangent bundle
  (`TauCeti.exists_tangentChart_uniform_bounds_for_metric`).

## Main results

* `TauCeti.exists_tangentChart_uniform_bounds`: uniform finite chart cover with `C¹` derivative
  bounds for `f` and `f.symm` and bi-Lipschitz comparison with the truncated Riemannian distance.
* `TauCeti.exists_tangentChart_uniform_bounds_for_metric`: transfers the uniform bounds and
  bi-Lipschitz estimate to any other continuous Riemannian metric on the tangent bundle.
-/

public section

noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

section C1Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem norm_fderiv_tangentChart_sub_le {p q x : M} {g : M → M} {v : TangentSpace I x}
    {M₀ δ : ℝ} (hM₀ : 1 ≤ M₀) (hδ : 0 < δ)
    (hGv : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v))
    (hG0 : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0))
    (h0eq : fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) 0 = mfderiv I I g x)
    (hAp : ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀)
    (hBq : ‖(trivializationAt E (TangentSpace I) q).symmL ℝ (g x)‖ ≤ M₀)
    (hdiff : ‖fderiv ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
        (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) -
      fderiv ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x)‖ ≤ δ / (M₀ * M₀)) :
    ‖fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v - mfderiv I I g x‖ ≤ δ := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
  let G := extChartAt I q ∘ g ∘ (extChartAt I p).symm
  rw [fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt p q x hGv, ← h0eq,
    fderiv_tangentChartInv_comp_comp_tangentChart_of_differentiableAt p q x hG0]
  simp only [map_zero, add_zero]
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  calc ‖Bq ∘L (fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)) ∘L Ap‖
      ≤ ‖Bq‖ * (‖fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)‖ * ‖Ap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ M₀ * ((δ / (M₀ * M₀)) * M₀) := by gcongr
    _ = δ := by field_simp

omit [FiniteDimensional ℝ E] in
private theorem exists_pair_tangentChart_c1_bound {p q : M} {g : M → M}
    (hg : ContMDiff I I 1 g) {K : Set M} (hK : IsCompact K)
    (hKp : K ⊆ (extChartAt I p).source) (hKq : MapsTo g K (extChartAt I q).source)
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hbdp : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀)
    (hbdq : ∀ y ∈ g '' K, ‖(trivializationAt E (TangentSpace I) q).symmL ℝ y‖ ≤ M₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ K,
      (∀ v ∈ ball (0 : TangentSpace I x) r, g (tangentChart I p x v) ∈ (extChartAt I q).source) ∧
      ContDiffOn ℝ 1 (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) (ball 0 r) ∧
      ∀ v ∈ ball (0 : TangentSpace I x) r,
        ‖fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v -
          mfderiv I I g x‖ ≤ δ := by
  let G := extChartAt I q ∘ g ∘ (extChartAt I p).symm
  let U : Set E := chartPreimageDomain I I p q g
  have hUopen : IsOpen U := isOpen_chartPreimageDomain hg.continuous p q
  have hGU : ContDiffOn ℝ 1 G U := by
    have hUeq : U = (extChartAt I p).target ∩
        (extChartAt I p).symm ⁻¹' (g ⁻¹' (extChartAt I q).source) :=
      ext fun _ ↦ mem_chartPreimageDomain
    rw [hUeq]
    exact (contMDiff_iff.1 hg).2 p q
  have hKimg := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKp)
  have hKsub : extChartAt I p '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_chartPreimageDomain.2 ⟨(extChartAt I p).map_source (hKp hx), ?_⟩
    rw [(extChartAt I p).left_inv (hKp hx)]; exact hKq hx
  have hfdU : ContinuousOn (fderiv ℝ G) U := hGU.continuousOn_fderiv_of_isOpen hUopen le_rfl
  have hM₀pos : 0 < M₀ := by linarith
  obtain ⟨η, hη, hnear⟩ := hKimg.exists_pos_forall_mem_and_dist_lt
    (hUopen.mem_nhdsSet.2 hKsub)
    (fun y hy ↦ hfdU.continuousAt (hUopen.mem_nhds (hKsub hy)))
    (show 0 < δ / (M₀ * M₀) by positivity)
  refine ⟨η / M₀, div_pos hη hM₀pos, fun x hx ↦ ?_⟩
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have hstep {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) (η / M₀)) :
      extChartAt I p x + Ap v ∈ U ∧
        dist (fderiv ℝ G (extChartAt I p x + Ap v)) (fderiv ℝ G (extChartAt I p x)) <
          δ / (M₀ * M₀) := by
    refine hnear (extChartAt I p x) (mem_image_of_mem _ hx) (extChartAt I p x + Ap v) ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hbdp x hx) v).trans_lt
      ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hM₀pos).trans_eq
        (mul_div_cancel₀ _ hM₀pos.ne'))
  refine ⟨fun _ hv ↦ by rw [tangentChart_def]; exact (mem_chartPreimageDomain.1 (hstep hv).1).2, by
    rw [tangentChartInv_comp_comp_tangentChart_eq]
    exact ((trivializationAt E (TangentSpace I) q).symmL ℝ (g x)).contDiff.comp_contDiffOn
      ((hGU.comp (contDiff_const.add Ap.contDiff).contDiffOn
        fun _ hv ↦ (hstep hv).1).sub contDiffOn_const),
    fun v hv ↦ norm_fderiv_tangentChart_sub_le hM₀ hδ
      ((hGU.contDiffAt (hUopen.mem_nhds (hstep hv).1)).differentiableAt one_ne_zero)
      (by simpa only [map_zero, add_zero] using
        (hGU.contDiffAt
          (hUopen.mem_nhds (hKsub (mem_image_of_mem _ hx)))).differentiableAt one_ne_zero)
      (MDifferentiableAt.fderiv_tangentChartInv_comp_comp_tangentChart_zero
        (hg.contMDiffAt.mdifferentiableAt one_ne_zero) (hKp hx) (hKq hx))
      (hbdp x hx) (hbdq (g x) (mem_image_of_mem g hx))
      (by rw [← dist_eq_norm]; exact (hstep hv).2.le)⟩

end C1Pair

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Local bi-Lipschitz equivalence between extended charts and the manifold metric `dist`.
This property depends only on the manifold metric and not on the tangent-bundle inner product. -/
private abbrev LocallyBiLipschitzExtChart : Prop :=
  ∀ p q : M, q ∈ (extChartAt I p).source →
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖

variable {I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem tangentChart_biLipschitz_fwd_step
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x : M} {W : Set M} {M₀ C₀ Cq L : ℝ}
    (hM₀pos : 0 < M₀) (hC1 : 1 ≤ Cq) (hCq : Cq ≤ C₀) (hL : L = C₀ * M₀)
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
    L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I p x v) (tangentChart I p x w) ∧
    dist (tangentChart I p x v) (tangentChart I p x w) ≤ L * ‖v - w‖ := by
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
  rw [tangentChart_def, ← hyv_eq, (extChartAt I p).left_inv (hWsub hyvW),
    tangentChart_def, ← hyw_eq, (extChartAt I p).left_inv (hWsub hywW)]
  refine ⟨?_, ?_⟩
  · calc L⁻¹ * ‖v - w‖ = C₀⁻¹ * (M₀⁻¹ * ‖v - w‖) := by
          simp only [hL, mul_inv_rev, mul_assoc, mul_comm M₀⁻¹ C₀⁻¹]
      _ ≤ Cq⁻¹ * ‖extChartAt I p yv - extChartAt I p yw‖ :=
          mul_le_mul (inv_anti₀ (by linarith) hCq) hnorm_lo (by positivity) (by positivity)
      _ ≤ dist yv yw := hlo
  · calc dist yv yw ≤ Cq * ‖extChartAt I p yv - extChartAt I p yw‖ := hup
      _ ≤ C₀ * (M₀ * ‖v - w‖) := mul_le_mul hCq hnorm_up (norm_nonneg _) (by linarith)
      _ = L * ‖v - w‖ := by rw [hL]; ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem tangentChartInv_mem_ball_of_biLipschitz
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x y : M} {W : Set M} {M₀ C₀ Cq L r : ℝ}
    (hC1 : 1 ≤ Cq) (hCq : Cq ≤ C₀) (hL : L = C₀ * M₀) (hLpos : 0 < L)
    (hWsub : W ⊆ (extChartAt I p).source) (hxW : x ∈ W) (hyW : y ∈ W)
    (hbd2 : ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀)
    (hWbi : ∀ a ∈ W, ∀ b ∈ W, Cq⁻¹ * ‖extChartAt I p a - extChartAt I p b‖ ≤ dist a b)
    (hxy : dist x y < r / L) :
    y ∈ (extChartAt I p).source ∧ tangentChartInv I p x y ∈ ball (0 : TangentSpace I x) r := by
  refine ⟨hWsub hyW, mem_ball_zero_iff.2 ?_⟩
  rw [tangentChartInv_def]
  have hle_ext : ‖extChartAt I p x - extChartAt I p y‖ ≤ C₀ * dist x y := by
    have h1 := hWbi x hxW y hyW
    rw [inv_mul_le_iff₀ (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCq dist_nonneg)
  have hM₀nn : 0 ≤ M₀ := (ContinuousLinearMap.opNorm_nonneg _).trans hbd2
  calc ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x)‖
      ≤ M₀ * ‖extChartAt I p x - extChartAt I p y‖ := by
        rw [← norm_sub_rev]; exact ContinuousLinearMap.le_of_opNorm_le _ hbd2 _
    _ ≤ M₀ * (C₀ * dist x y) := by gcongr
    _ = L * dist x y := by rw [hL]; ring
    _ < L * (r / L) := mul_lt_mul_of_pos_left hxy hLpos
    _ = r := mul_div_cancel₀ _ hLpos.ne'

omit [FiniteDimensional ℝ E] in
/-- On a single compact set `K ⊆ (extChartAt I p).source`, the linearized charts map a small ball
around `0` into the chart target and are uniformly bi-Lipschitz against `dist`. -/
private theorem exists_tangentChart_biLipschitz_on
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    {p : M} {K : Set M} (hK : IsCompact K) (hKsrc : K ⊆ (extChartAt I p).source)
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hbd : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀) :
    ∃ r > 0, ∃ L : ℝ, 1 ≤ L ∧
      (∀ x ∈ K, ∀ v ∈ ball (0 : TangentSpace I x) r,
        extChartAt I p x +
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
          (extChartAt I p).target) ∧
      (∀ x ∈ K, ∀ v ∈ ball (0 : TangentSpace I x) r, ∀ w ∈ ball (0 : TangentSpace I x) r,
        L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I p x v) (tangentChart I p x w) ∧
        dist (tangentChart I p x v) (tangentChart I p x w) ≤ L * ‖v - w‖) ∧
      (∀ x ∈ K, ∀ y : M, dist x y < r / L →
        y ∈ (extChartAt I p).source ∧ tangentChartInv I p x y ∈ ball (0 : TangentSpace I x) r) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, le_rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  choose W hWopen hWmem hWsub C hC1 hWbi using fun q : K ↦ hloc p q.val (hKsrc q.property)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWopen fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, hWmem ⟨y, hy⟩⟩
  have htne : t.Nonempty := let ⟨_, hy⟩ := hne; let ⟨q, hqt, _⟩ := mem_iUnion₂.1 (ht hy); ⟨q, hqt⟩
  let C₀ : ℝ := max 1 (t.sup' htne C); have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hM₀pos : 0 < M₀ := by linarith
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
  let L : ℝ := C₀ * M₀; have hLpos : 0 < L := by positivity
  let r : ℝ := min (ρ₂ / M₀) (ρ₁ * L / 2)
  have hmap_in {x : M} (hx : x ∈ K) :
      ∃ q : {q // q ∈ t}, ∀ u ∈ ball (0 : TangentSpace I x) r,
        extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x u ∈
          extChartAt I p '' W q.val := by
    obtain ⟨q, hqsub⟩ := hleb₂ (extChartAt I p x) (mem_image_of_mem _ hx)
    refine ⟨q, fun u hu ↦ hqsub ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hbd x hx).1 u).trans_lt <|
      (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hu) hM₀pos).trans_le <|
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hM₀pos.le).trans_eq
          (mul_div_cancel₀ _ hM₀pos.ne')
  refine ⟨r, lt_min (div_pos hρ₂ hM₀pos) (div_pos (mul_pos hρ₁ hLpos) two_pos), L, by nlinarith,
    fun x hx v hv ↦ let ⟨q, hq⟩ := hmap_in hx; let ⟨_, hyW, hyeq⟩ := hq v hv
      hyeq ▸ (extChartAt I p).map_source (hWsub q.val hyW),
    fun x hx v hv w hw ↦ let ⟨q, hq⟩ := hmap_in hx
      tangentChart_biLipschitz_fwd_step hM₀pos (hC1 q.val)
        ((Finset.le_sup' C q.property).trans (le_max_right _ _)) rfl (hKsrc hx) (hWsub q.val)
        (hbd x hx) (hWbi q.val) (hq v hv) (hq w hw),
    fun x hx y hxy ↦ by
      have hxy_lt : dist x y < ρ₁ :=
        hxy.trans_le ((div_le_iff₀ hLpos).2 (by nlinarith [min_le_right (ρ₂ / M₀) (ρ₁ * L / 2)]))
      obtain ⟨q, hqsub⟩ := hleb₁ x hx
      exact tangentChartInv_mem_ball_of_biLipschitz (hC1 q.val)
        ((Finset.le_sup' C q.property).trans (le_max_right _ _)) rfl hLpos (hWsub q.val)
        (hqsub (mem_ball_self hρ₁)) (hqsub (by rwa [mem_ball, dist_comm])) (hbd x hx).2
        (fun a ha b hb ↦ (hWbi q.val a ha b hb).1) hxy⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem mapsTo_tangentChart_of_fderiv_bound
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {p q x : M} {g : M → M} {r r_ch B δ : ℝ} (hrpos : 0 < r) (hBpos : 0 < B + δ)
    (hr_le : r ≤ r_ch / (B + δ)) (hx : x ∈ (extChartAt I p).source)
    (hB : ‖mfderiv I I g x‖ ≤ B)
    (hcd : ContDiffOn ℝ 1 (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) (ball 0 r))
    (hfd : ∀ v ∈ ball (0 : TangentSpace I x) r,
      ‖fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v - mfderiv I I g x‖ ≤ δ) :
    MapsTo (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) (ball 0 r) (ball 0 r_ch) := by
  intro v hv
  rw [mem_ball_zero_iff]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := ball (0 : TangentSpace I x) r)
    (f := tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x)
    (fun z hz ↦ (hcd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz))
    (C := B + δ) (fun z hz ↦ by
      have := hfd z hz
      linarith [norm_le_norm_add_norm_sub'
        (fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) z) (mfderiv I I g x),
        norm_sub_rev (mfderiv I I g x)
          (fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) z)])
    (convex_ball _ _) (mem_ball_self hrpos) hv
  have hz0 : (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) 0 = 0 := by
    simp [tangentChart_zero (show x ∈ (chartAt H p).source by rwa [← extChartAt_source I])]
  rw [hz0, sub_zero, sub_zero] at hmv
  exact hmv.trans_lt <| (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hBpos).trans_le <|
    (mul_le_mul_of_nonneg_left hr_le hBpos.le).trans_eq (mul_div_cancel₀ _ hBpos.ne')

omit [FiniteDimensional ℝ E] in
private theorem exists_uniform_c1_radius_one
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {g : M → M} (hg : ContMDiff I I 1 g) {Λ : Set M} (hgΛ : MapsTo g Λ Λ)
    {t : Finset M} {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ : ℝ} (hM₀1 : 1 ≤ M₀)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x : Λ,
      let gx : Λ := ⟨g x, hgΛ x.property⟩
      let G := tangentChartInv I (p gx) (g x) ∘ g ∘ tangentChart I (p x) x
      ContDiffOn ℝ 1 G (ball 0 r) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
        tangentChart I (p gx) (g x) (G v) = g (tangentChart I (p x) x v)) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ G v - mfderiv I I g x‖ ≤ δ) := by
  have hKpair (q : t × t) :=
    (hUcomp q.1.val).inter_right ((hUcomp q.2.val).isClosed.preimage hg.continuous)
  choose rg hrgpos hrg using fun q : t × t ↦
    exists_pair_tangentChart_c1_bound (I := I) hg (hKpair q)
      (inter_subset_left.trans (hUsub q.1.val)) (fun _ hx ↦ hUsub q.2.val hx.2) hM₀1
      (fun x hx ↦ (hM₀bd q.1.val q.1.property x hx.1).1)
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hM₀bd q.2.val q.2.property (g x) hx.2).2) hδ
  obtain ⟨r, hrpos, hrle⟩ := Finite.exists_pos_forall_le_of_pos rg
  refine ⟨r, hrpos, fun x ↦ ?_⟩
  let gx : Λ := ⟨g x, hgΛ x.property⟩
  have hle : r ≤ rg (⟨p x, hp_mem x⟩, ⟨p gx, hp_mem gx⟩) := hrle _ (hrgpos _)
  obtain ⟨hsrc, hcd, hfd⟩ :=
    hrg (⟨p x, hp_mem x⟩, ⟨p gx, hp_mem gx⟩) x ⟨subset_closure (hp_in x), subset_closure (hp_in gx)⟩
  exact ⟨hcd.mono (ball_subset_ball hle),
    fun v hv ↦ tangentChart_tangentChartInv
      (extChartAt_source I (p gx) ▸ hUsub (p gx) (subset_closure (hp_in gx)))
      (extChartAt_source I (p gx) ▸ hsrc v (ball_subset_ball hle hv)),
    fun v hv ↦ hfd v (ball_subset_ball hle hv)⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_uniform_c1_radius
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (hfΛ : ⇑f '' Λ = Λ)
    {t : Finset M} {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ r_ch B : ℝ} (hM₀1 : 1 ≤ M₀) (hr_ch_pos : 0 < r_ch) (hB1 : 1 ≤ B)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀)
    (hBf : ∀ x : Λ, ‖mfderiv I I f x‖ ≤ B)
    (hBfi : ∀ x : Λ, ‖mfderiv I I f.symm x‖ ≤ B) :
    ∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
      let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
      let f'x : Λ := ⟨f.symm x, (f.image_eq_preimage_symm Λ ▸ hfΛ).ge x.property⟩
      let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
      let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
      ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
      MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
        tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
      (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
        tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
      (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
        ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ) := by
  intro δ hδ
  have hmaps_f : MapsTo f Λ Λ := fun _ hx ↦ hfΛ.subset (mem_image_of_mem f hx)
  have hmaps_fi : MapsTo f.symm Λ Λ := fun _ hx ↦ (f.image_eq_preimage_symm Λ ▸ hfΛ).ge hx
  obtain ⟨rf, hrfpos, hrf⟩ := exists_uniform_c1_radius_one f.contMDiff hmaps_f hUcomp hUsub
    hp_mem hp_in hM₀1 hM₀bd hδ
  obtain ⟨rfi, hrfipos, hrfi⟩ := exists_uniform_c1_radius_one f.symm.contMDiff hmaps_fi hUcomp
    hUsub hp_mem hp_in hM₀1 hM₀bd hδ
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem tangentChartInv_mem_ball_of_le_of_le
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x y : M} {r_dist L r_c L_c : ℝ}
    (hL_c1 : 1 ≤ L_c) (hr_c : 0 < r_c) (hr_le : r_dist ≤ r_c) (hL_le : L_c ≤ L)
    (hx : x ∈ (extChartAt I p).source)
    (hbl_fwd : ∀ v ∈ ball (0 : TangentSpace I x) r_c, ∀ w ∈ ball (0 : TangentSpace I x) r_c,
      L_c⁻¹ * ‖v - w‖ ≤ dist (tangentChart I p x v) (tangentChart I p x w))
    (hbl_inv : ∀ z : M, dist x z < r_c / L_c →
      z ∈ (extChartAt I p).source ∧ tangentChartInv I p x z ∈ ball (0 : TangentSpace I x) r_c)
    (hxy : dist x y < r_dist / L) :
    y ∈ (extChartAt I p).source ∧ tangentChartInv I p x y ∈ ball (0 : TangentSpace I x) r_dist := by
  have hdiv : r_dist / L ≤ r_c / L_c := div_le_div₀ hr_c.le hr_le (by linarith) hL_le
  obtain ⟨hmem, hball⟩ := hbl_inv y (hxy.trans_le hdiv)
  refine ⟨hmem, mem_ball_zero_iff.2 ?_⟩
  have hfw := hbl_fwd (tangentChartInv I p x y) hball 0 (mem_ball_self hr_c)
  have hx' : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  have hmem' : y ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  rw [sub_zero, tangentChart_tangentChartInv hx' hmem', tangentChart_zero hx', dist_comm] at hfw
  have hnorm : ‖tangentChartInv I p x y‖ ≤ L_c * dist x y := by
    rwa [inv_mul_le_iff₀ (by linarith)] at hfw
  exact (hnorm.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)).trans_lt <|
    (mul_lt_mul_of_pos_left hxy (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith))

omit [FiniteDimensional ℝ E] in
private theorem exists_uniform_biLipschitz_cover
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    {Λ : Set M} {t : Finset M} (htne : t.Nonempty) {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ : ℝ} (hM₀1 : 1 ≤ M₀)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀) :
    ∃ r₀ L : ℝ, 0 < r₀ ∧ 1 ≤ L ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r₀,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r₀,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r₀,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r₀ / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r₀) := by
  have ht'_ne : t.attach.Nonempty := t.attach_nonempty_iff.2 htne
  choose r_bl hr_blpos L_c hL_c1 htarget hbl_fwd hbl_inv using fun c : t ↦
    exists_tangentChart_biLipschitz_on (I := I) hloc (hUcomp c.val) (hUsub c.val) hM₀1
      (fun x hx ↦ hM₀bd c.val c.property x hx)
  obtain ⟨r₀, hr₀pos, hr₀le⟩ := Finite.exists_pos_forall_le_of_pos r_bl
  let L : ℝ := t.attach.sup' ht'_ne L_c
  have ⟨c₀, hc₀⟩ := ht'_ne
  refine ⟨r₀, L, hr₀pos, (hL_c1 c₀).trans (Finset.le_sup' L_c hc₀),
    fun x v hv ↦ htarget ⟨p x, hp_mem x⟩ x (subset_closure (hp_in x)) v
      (ball_subset_ball (hr₀le _ (hr_blpos _)) hv),
    fun x v hv w hw ↦ by
      let c : t := ⟨p x, hp_mem x⟩
      have hle_L : L_c c ≤ L := Finset.le_sup' L_c (Finset.mem_attach t c)
      have hbi := hbl_fwd c x (subset_closure (hp_in x))
        v (ball_subset_ball (hr₀le c (hr_blpos c)) hv)
        w (ball_subset_ball (hr₀le c (hr_blpos c)) hw)
      exact ⟨(mul_le_mul_of_nonneg_right
          (inv_anti₀ (by linarith [hL_c1 c]) hle_L) (norm_nonneg _)).trans hbi.1,
        hbi.2.trans (mul_le_mul_of_nonneg_right hle_L (norm_nonneg _))⟩,
    fun x y hxy ↦ by
      let c : t := ⟨p x, hp_mem x⟩
      exact tangentChartInv_mem_ball_of_le_of_le (hL_c1 c) (hr_blpos c)
        (hr₀le c (hr_blpos c)) (Finset.le_sup' L_c (Finset.mem_attach t c))
        (hUsub (p x) (subset_closure (hp_in x)))
        (fun v hv w hw ↦ (hbl_fwd c x (subset_closure (hp_in x)) v hv w hw).1)
        (hbl_inv c x (subset_closure (hp_in x))) hxy⟩

private theorem exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      (range p).Finite ∧ 0 < r_ch ∧ 0 < r_dist ∧ 1 ≤ L ∧ 1 ≤ B ∧
      (∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B) ∧
      (∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
        let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
        let f'x : Λ := ⟨f.symm x, (f.image_eq_preimage_symm Λ ▸ hfΛ).ge x.property⟩
        let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
        let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
        ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
        MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- Cover `Λ` by finitely many precompact open subsets of extended chart sources.
  obtain ⟨t, U, _, _, hUcomp, hUsub, ht⟩ := hΛ.exists_precompact_extChartAt_cover I
  rcases t.eq_empty_or_nonempty with rfl | htne
  · have hΛe (x : Λ) : False := by simpa using ht x.property
    refine ⟨fun x ↦ (hΛe x).elim, 1, 1, 1, 1,
      (Set.range_eq_empty_iff.2 ⟨fun x ↦ (hΛe x).elim⟩) ▸ finite_empty,
      one_pos, one_pos, le_rfl, le_rfl, fun x ↦ (hΛe x).elim, fun x ↦ (hΛe x).elim,
      fun x ↦ (hΛe x).elim, fun _ _ ↦ ⟨1, ⟨one_pos, le_rfl⟩, fun x ↦ (hΛe x).elim⟩,
      fun x ↦ (hΛe x).elim, fun x ↦ (hΛe x).elim⟩
  choose p hp_mem hp_in using fun x : Λ ↦ mem_iUnion₂.1 (ht x.property)
  -- Uniform operator-norm bound on the trivializations over the finite cover.
  choose M_c _ hM_cbd using fun c : M ↦ (hUcomp c).exists_trivializationAt_norm_bounds (hUsub c)
  let M₀ : ℝ := max 1 (t.sup' htne M_c)
  have hM₀bd (c : M) (hc : c ∈ t) (x : M) (hx : x ∈ closure (U c)) :=
    And.intro ((hM_cbd c x hx).1.trans ((Finset.le_sup' M_c hc).trans (le_max_right (1 : ℝ) _)))
      ((hM_cbd c x hx).2.trans ((Finset.le_sup' M_c hc).trans (le_max_right (1 : ℝ) _)))
  -- Uniform target-membership and bi-Lipschitz radius, and derivative bound on `Λ`.
  obtain ⟨r₀, L, hr₀pos, hL1, htarget, hbi, hinv⟩ :=
    exists_uniform_biLipschitz_cover hloc htne hUcomp hUsub hp_mem hp_in
      (M₀ := M₀) (le_max_left _ _) hM₀bd
  obtain ⟨Bf, _, hBf⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun _ _ ↦ f.contMDiff.contMDiffAt
  obtain ⟨Bfi, _, hBfi⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun _ _ ↦ f.symm.contMDiff.contMDiffAt
  let B : ℝ := max 1 (max Bf Bfi)
  have hBbd (x : Λ) : ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B :=
    ⟨(hBf x x.property).trans ((le_max_left Bf Bfi).trans (le_max_right 1 _)),
     (hBfi x x.property).trans ((le_max_right Bf Bfi).trans (le_max_right 1 _))⟩
  -- Assemble the single radius `r₀` for both chart target membership and bi-Lipschitz estimates.
  exact ⟨p, r₀, r₀, L, B,
    t.finite_toSet.subset (range_subset_iff.2 hp_mem), hr₀pos, hr₀pos, hL1, le_max_left _ _,
    fun x ↦ hUsub (p x) (subset_closure (hp_in x)), htarget, hBbd,
    exists_uniform_c1_radius hfΛ hUcomp hUsub hp_mem hp_in (M₀ := M₀) (le_max_left _ _) hr₀pos
      (le_max_left _ _) hM₀bd (fun x ↦ (hBbd x).1) (fun x ↦ (hBbd x).2),
    hbi, hinv⟩

/-- **Uniform linearized chart cover over a compact invariant set.** For a `C¹` diffeomorphism `f`
preserving a compact set `Λ` on a **finite-dimensional** boundaryless manifold with a continuous
Riemannian metric and the truncated Riemannian distance `min 1 ρ`, there exist a finite-range family
of chart centres `p : Λ → M`, a chart radius `r_ch > 0`, a bi-Lipschitz radius `r_dist > 0`, and
constants `L, B ≥ 1` with uniform `C¹` derivative bounds for `f` and `f.symm` and uniform
`L`-bi-Lipschitz comparisons against `dist`. -/
theorem exists_tangentChart_uniform_bounds
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y))
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      (range p).Finite ∧ 0 < r_ch ∧ 0 < r_dist ∧ 1 ≤ L ∧ 1 ≤ B ∧
      (∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B) ∧
      (∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
        let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
        let f'x : Λ := ⟨f.symm x, (f.image_eq_preimage_symm Λ ▸ hfΛ).ge x.property⟩
        let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
        let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
        ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
        MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist) :=
  exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    (fun _ _ hq ↦ Manifold.exists_open_biLipschitz_extChartAt_dist (I := I) hd hq) f hΛ hfΛ

/-- **Uniform linearized chart bounds for a second continuous Riemannian metric.** On a
**finite-dimensional** boundaryless manifold with the ambient truncated Riemannian distance
`min 1 ρ` and any second continuous Riemannian metric `g` on the tangent bundle, the conclusions
of `exists_tangentChart_uniform_bounds` hold with tangent-space norms measured by `g` and manifold
distances still measured by the ambient `dist`. -/
theorem exists_tangentChart_uniform_bounds_for_metric
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y))
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      (range p).Finite ∧ 0 < r_ch ∧ 0 < r_dist ∧ 1 ≤ L ∧ 1 ≤ B ∧
      (∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B) ∧
      (∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
        let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
        let f'x : Λ := ⟨f.symm x, (f.image_eq_preimage_symm Λ ▸ hfΛ).ge x.property⟩
        let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
        let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
        ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
        MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist) := by
  have hloc : LocallyBiLipschitzExtChart I M :=
    fun _ _ hq ↦ Manifold.exists_open_biLipschitz_extChartAt_dist (I := I) hd hq
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact exists_tangentChart_uniform_bounds_of_locallyBiLipschitz hloc f hΛ hfΛ

end UniformBounds

end TauCeti
