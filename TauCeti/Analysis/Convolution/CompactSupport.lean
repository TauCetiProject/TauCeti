/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young

/-!
# Convolving a compactly supported function with a locally integrable kernel

Let `K` be a locally integrable kernel and `f` a function with compact support on a proper normed
additive group `G`, with a right-invariant s-finite measure. The kernels of potential theory, such
as the Newtonian kernel `‖x‖ ^ (2 - n)` and its derivatives, are locally integrable but not
integrable, so the convolution `K ⋆ f` is not covered by the theory of convolutions of integrable
functions. It still behaves like one locally:

* if `f` is integrable, `K ⋆ f` exists at almost every point
  (`HasCompactSupport.ae_convolutionExistsAt_right`) and is locally integrable
  (`HasCompactSupport.locallyIntegrable_convolution_right`);
* if `f ∈ Lᵖ`, `1 ≤ p`, then `K ⋆ f` lies in `Lᵖ` on every bounded set
  (`HasCompactSupport.memLp_convolution_right_of_isBounded`); quantitatively, on `ball c R` and
  for `f` vanishing off `ball c' R'`, `‖K ⋆ f‖_{Lᵖ(ball c R)}` is at most `‖L‖` times the `L¹` norm
  of `K` on `ball (c - c') (R + R')` times `‖f‖_{Lᵖ(ball c' R')}`
  (`MeasureTheory.eLpNorm_convolution_restrict_ball_le`), so `f ↦ K ⋆ f` is bounded from
  `Lᵖ(ball c' R')` to `Lᵖ(ball c R)`
  (`MeasureTheory.LocallyIntegrable.exists_eLpNorm_convolution_restrict_ball_le`);
* `K ⋆ (f - f') = K ⋆ f - K ⋆ f'` almost everywhere for `f`, `f'` integrable with compact support
  (`HasCompactSupport.ae_convolution_sub_right`).

All of these follow from one observation. At a point `x` of the closed ball `closedBall 0 R`, the
convolution `(K ⋆ f) x = ∫ L (K t) (f (x - t)) dt` only sees `K` on the compact set of differences
`closedBall 0 R - tsupport f`, so `K` may be replaced there by its indicator on that set
(`MeasureTheory.indicator_convolution_eq_of_forall_sub_mem`), which is integrable. The convolution
of two integrable functions exists almost everywhere and is integrable, and Young's inequality
(`MeasureTheory.eLpNorm_convolution_le`) bounds it in `Lᵖ`.

Finally, if the kernel `K` is continuous with compact support, the convolution `K ⋆ g p` is jointly
continuous in the point and in a parameter `p` on which `g` depends continuously
(`HasCompactSupport.continuousOn_uncurry_convolution_left`).

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Theorem 4.2 (Young's inequality).
-/

public section

namespace MeasureTheory

open Set Metric ContinuousLinearMap
open scoped Convolution

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  (L : E →L[𝕜] E' →L[𝕜] F) {K : G → E} {f : G → E'}

section Proper

variable [NormedAddCommGroup G] [ProperSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}

omit [MeasurableSpace G] [BorelSpace G] in
/-- The compact set of differences `x - y` with `‖x‖ ≤ R` and `y` in the support of `f`. -/
private theorem isCompact_image_sub_closedBall_prod (hfc : HasCompactSupport f) (R : ℝ) :
    IsCompact ((fun p : G × G ↦ p.1 - p.2) '' (closedBall 0 R ×ˢ tsupport f)) :=
  ((isCompact_closedBall 0 R).prod hfc).image (by fun_prop)

omit [ProperSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- At a point of `closedBall 0 R`, every `t` with `x - t` in the support of `f` is a difference
of a point of `closedBall 0 R` and a point of the support of `f`. -/
private theorem mem_image_sub_closedBall_prod {R : ℝ} {x : G} (hx : x ∈ closedBall 0 R) (t : G)
    (ht : x - t ∈ Function.support f) :
    t ∈ (fun p : G × G ↦ p.1 - p.2) '' (closedBall 0 R ×ˢ tsupport f) :=
  ⟨(x, x - t), mk_mem_prod hx (subset_tsupport f ht), sub_sub_cancel x t⟩

/-- The kernel restricted to the compact set `closedBall 0 R - tsupport f` is integrable. -/
private theorem integrable_indicator_image_sub (hK : LocallyIntegrable K μ)
    (hfc : HasCompactSupport f) (R : ℝ) :
    Integrable (((fun p : G × G ↦ p.1 - p.2) '' (closedBall 0 R ×ˢ tsupport f)).indicator K) μ :=
  have hS := isCompact_image_sub_closedBall_prod hfc R
  (hK.integrableOn_isCompact hS).integrable_indicator hS.measurableSet

variable [μ.IsAddRightInvariant] [SFinite μ]

omit [NormedSpace ℝ F] in
/-- **A locally integrable kernel convolves with a compactly supported integrable function almost
everywhere.** -/
theorem _root_.HasCompactSupport.ae_convolutionExistsAt_right (hfc : HasCompactSupport f)
    (hK : LocallyIntegrable K μ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt K f x L μ := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂μ, ConvolutionExistsAt
      (((fun p : G × G ↦ p.1 - p.2) '' (closedBall 0 k ×ˢ tsupport f)).indicator K) f x L μ :=
    fun k ↦ (integrable_indicator_image_sub hK hfc k).ae_convolution_exists L hf
  filter_upwards [ae_all_iff.2 hk] with x hx
  obtain ⟨k, hxk⟩ := exists_nat_ge ‖x‖
  exact (convolutionExistsAt_indicator_iff_of_forall_sub_mem L
    (mem_image_sub_closedBall_prod (mem_closedBall_zero_iff.2 hxk))).1 (hx k)

/-- **Convolution with a locally integrable kernel is additive almost everywhere** on compactly
supported integrable functions: `K ⋆ (f - f') = K ⋆ f - K ⋆ f'` almost everywhere. -/
theorem _root_.HasCompactSupport.ae_convolution_sub_right {f' : G → E'}
    (hfc : HasCompactSupport f) (hfc' : HasCompactSupport f') (hK : LocallyIntegrable K μ)
    (hf : Integrable f μ) (hf' : Integrable f' μ) :
    ∀ᵐ x ∂μ, (K ⋆[L, μ] (f - f')) x = (K ⋆[L, μ] f) x - (K ⋆[L, μ] f') x := by
  filter_upwards [hfc.ae_convolutionExistsAt_right L hK hf,
    hfc'.ae_convolutionExistsAt_right L hK hf'] with x h h'
  exact h.distrib_sub h'

/-- **The convolution of a locally integrable kernel with a compactly supported integrable
function is locally integrable.** -/
theorem _root_.HasCompactSupport.locallyIntegrable_convolution_right (hfc : HasCompactSupport f)
    (hK : LocallyIntegrable K μ) (hf : Integrable f μ) :
    LocallyIntegrable (K ⋆[L, μ] f) μ := by
  refine (locallyIntegrable_iff (μ := μ)).2 fun C hC ↦ ?_
  obtain ⟨R, hCR⟩ := hC.isBounded.subset_closedBall 0
  refine IntegrableOn.mono_set ?_ hCR
  have hint := (integrable_indicator_image_sub hK hfc R).integrable_convolution L hf
  exact hint.integrableOn.congr_fun (fun x hx ↦
    indicator_convolution_eq_of_forall_sub_mem L (mem_image_sub_closedBall_prod hx))
    measurableSet_closedBall

/-- **The convolution of a locally integrable kernel with a compactly supported `Lᵖ` function is
`Lᵖ` on bounded sets**, for `1 ≤ p`. -/
theorem _root_.HasCompactSupport.memLp_convolution_right_of_isBounded (hfc : HasCompactSupport f)
    (hK : LocallyIntegrable K μ) {p : ENNReal} (hf : MemLp f p μ) (hp : 1 ≤ p) {s : Set G}
    (hs : Bornology.IsBounded s) :
    MemLp (K ⋆[L, μ] f) p (μ.restrict s) := by
  obtain ⟨R, hsR⟩ := hs.subset_closedBall 0
  have hH := integrable_indicator_image_sub hK hfc R
  have hYoung : MemLp (((fun p : G × G ↦ p.1 - p.2) '' (closedBall 0 R ×ˢ tsupport f)).indicator K
      ⋆[L, μ] f) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
      (eLpNorm_convolution_le L hH.aestronglyMeasurable hf.aestronglyMeasurable hp).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
          (memLp_one_iff_integrable.2 hH).eLpNorm_lt_top) hf.eLpNorm_lt_top)
  refine ((hYoung.restrict (closedBall 0 R)).ae_eq ?_).mono_measure
    (Measure.restrict_mono hsR le_rfl)
  exact (ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun x hx ↦
    indicator_convolution_eq_of_forall_sub_mem L (mem_image_sub_closedBall_prod hx))

/-- **Young's inequality on a ball.** On `ball c R`, the convolution of `K` with a function `f`
vanishing off `ball c' R'` only sees `K` on `ball (c - c') R''` for `R + R' ≤ R''`, so for `1 ≤ p`

`‖K ⋆ f‖_{Lᵖ(ball c R)} ≤ ‖L‖ ‖1_{ball (c - c') R''} K‖₁ ‖f‖_{Lᵖ(ball c' R')}`. -/
theorem eLpNorm_convolution_restrict_ball_le {c c' : G} {R R' R'' : ℝ} (hR : R + R' ≤ R'')
    (hK : AEStronglyMeasurable K μ) (hf : AEStronglyMeasurable f μ)
    (hfs : ∀ y ∉ ball c' R', f y = 0) {p : ENNReal} (hp : 1 ≤ p) :
    eLpNorm (K ⋆[L, μ] f) p (μ.restrict (ball c R)) ≤
      ‖L‖ₑ * eLpNorm ((ball (c - c') R'').indicator K) 1 μ *
        eLpNorm f p (μ.restrict (ball c' R')) := by
  have hsupp : Function.support f ⊆ ball c' R' := fun y hy ↦ by_contra fun h ↦ hy (hfs y h)
  calc eLpNorm (K ⋆[L, μ] f) p (μ.restrict (ball c R))
      = eLpNorm ((ball (c - c') R'').indicator K ⋆[L, μ] f) p (μ.restrict (ball c R)) := by
        refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx ↦
          (indicator_convolution_eq_of_forall_sub_mem L fun t ht ↦ ?_).symm))
        have hxt := mem_ball_iff_norm.1 (hsupp ht)
        rw [mem_ball_iff_norm] at hx ⊢
        calc ‖t - (c - c')‖ = ‖(x - c) - (x - t - c')‖ := by congr 1; abel
          _ ≤ ‖x - c‖ + ‖x - t - c'‖ := norm_sub_le _ _
          _ < R'' := (add_lt_add hx hxt).trans_le hR
    _ ≤ eLpNorm ((ball (c - c') R'').indicator K ⋆[L, μ] f) p μ := eLpNorm_restrict_le _ _ _ _
    _ ≤ _ := by
        rw [eLpNorm_restrict_eq_of_support_subset hf hsupp]
        exact eLpNorm_convolution_le L (hK.indicator measurableSet_ball) hf hp

/-- **Convolution with a locally integrable kernel is bounded on `Lᵖ` of a ball.** For `1 ≤ p` there
is a finite `C` with `‖K ⋆ f‖_{Lᵖ(ball c R)} ≤ C ‖f‖_{Lᵖ(ball c' R')}` for every a.e.-strongly
measurable `f` vanishing off `ball c' R'`. -/
theorem LocallyIntegrable.exists_eLpNorm_convolution_restrict_ball_le (hK : LocallyIntegrable K μ)
    (c c' : G) (R R' : ℝ) {p : ENNReal} (hp : 1 ≤ p) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ {f : G → E'}, AEStronglyMeasurable f μ →
      (∀ y ∉ ball c' R', f y = 0) →
      eLpNorm (K ⋆[L, μ] f) p (μ.restrict (ball c R)) ≤ C * eLpNorm f p (μ.restrict (ball c' R')) :=
  ⟨‖L‖ₑ * eLpNorm ((ball (c - c') (R + R')).indicator K) 1 μ,
    ENNReal.mul_ne_top eNorm_ne_top (memLp_one_iff_integrable.2
      (((hK.integrableOn_isCompact (isCompact_closedBall (c - c') (R + R'))).mono_set
        ball_subset_closedBall).integrable_indicator measurableSet_ball)).eLpNorm_ne_top,
    fun hf hfs ↦ eLpNorm_convolution_restrict_ball_le L le_rfl hK.aestronglyMeasurable hf hfs hp⟩

end Proper

section Parametric

variable [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G] [MeasurableSpace G]
  [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

/-- **Joint continuity of the convolutions of a fixed compactly supported kernel with a family of
functions.** If `K` is continuous with compact support and `(p, x) ↦ g p x` is continuous on
`s ×ˢ univ`, then so is `(p, x) ↦ (K ⋆ g p) x`. In
`MeasureTheory.continuousOn_convolution_right_with_param` the family has compact support
instead. -/
theorem _root_.HasCompactSupport.continuousOn_uncurry_convolution_left {P : Type*}
    [TopologicalSpace P] {g : P → G → E'} {s : Set P} (hKc : HasCompactSupport K)
    (hK : Continuous K) (hg : ContinuousOn (Function.uncurry g) (s ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun p ↦ K ⋆[L, μ] g p) (s ×ˢ univ) := by
  have hf : ContinuousOn (Function.uncurry fun (q : P × G) t ↦ L (K t) (g q.1 (q.2 - t)))
      ((s ×ˢ univ) ×ˢ univ) := by
    have h : ContinuousOn (fun r : (P × G) × G ↦ g r.1.1 (r.1.2 - r.2)) ((s ×ˢ univ) ×ˢ univ) :=
      hg.comp (f := fun r : (P × G) × G ↦ (r.1.1, r.1.2 - r.2)) (by fun_prop)
        fun r hr ↦ ⟨hr.1.1, mem_univ _⟩
    exact (L.continuous.comp (hK.comp continuous_snd)).continuousOn.clm_apply h
  have h := continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (μ := μ) (g := fun _ : G ↦ (1 : ℝ)) (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hKc hf
    (fun q t _ ht ↦ by simp [image_eq_zero_of_notMem_tsupport ht])
    (integrableOn_const hKc.measure_lt_top.ne)
  simpa [Function.uncurry_def, convolution_def] using h

end Parametric

end MeasureTheory
