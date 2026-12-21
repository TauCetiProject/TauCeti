/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Smooth approximation of compactly supported `C¹` functions in `C¹`

A compactly supported `C¹` function `ζ` on a boundaryless σ-compact manifold with a continuous
Riemannian metric is the uniform limit of smooth functions `ζₙ`, all supported in one compact set,
whose gradients converge uniformly to that of `ζ` in the Riemannian norm
(`TauCeti.Manifold.exists_contMDiff_tendstoUniformly_mgradient`). This is how an inequality proved
for smooth compactly supported test functions, such as a stability inequality, passes to
compactly supported `C¹` test functions.

On a finite-dimensional space this is mollification
(`ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv`). On a manifold, a finite
smooth partition of unity subordinate to chart neighbourhoods on which the gradient is controlled
by the chart derivative
(`TauCeti.Manifold.exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm`)
splits `ζ` into pieces supported in single charts; each piece is mollified in its chart and the
approximations are summed.
-/

public noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

section Chart

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N]

/-- A function on `N`, read in the extended chart at `p` and extended by zero off its target. -/
private def chartTransfer (p : N) (ζ : N → ℝ) : F → ℝ :=
  (extChartAt J p).target.indicator (ζ ∘ (extChartAt J p).symm)

private theorem chartTransfer_eventuallyEq (p : N) (ζ : N → ℝ) {z : F}
    (hz : z ∈ (extChartAt J p).target) :
    chartTransfer (J := J) p ζ =ᶠ[𝓝 z] ζ ∘ (extChartAt J p).symm :=
  eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hz) fun _ hw ↦ indicator_of_mem hw _

omit [J.Boundaryless] in
private theorem tsupport_chartTransfer_subset (p : N) {ζ : N → ℝ} (hc : HasCompactSupport ζ)
    (hζ : tsupport ζ ⊆ (chartAt G p).source) :
    tsupport (chartTransfer (J := J) p ζ) ⊆ extChartAt J p '' tsupport ζ := by
  have hKs : tsupport ζ ⊆ (extChartAt J p).source := by rwa [extChartAt_source]
  refine closure_minimal (fun z hz ↦ ?_)
    (hc.image_of_continuousOn ((continuousOn_extChartAt p).mono hKs)).isClosed
  by_cases hzt : z ∈ (extChartAt J p).target
  · rw [mem_support, chartTransfer, indicator_of_mem hzt] at hz
    exact ⟨(extChartAt J p).symm z, subset_tsupport _ hz, (extChartAt J p).right_inv hzt⟩
  · exact absurd (indicator_of_notMem hzt _) hz

/-- A function on the model space, pulled back by the extended chart at `p` and extended by zero
off its source. -/
private def chartPullback (p : N) (g : F → ℝ) : N → ℝ :=
  (extChartAt J p).source.indicator (g ∘ extChartAt J p)

private theorem chartPullback_comp_symm_eventuallyEq (p : N) (g : F → ℝ) {z : F}
    (hz : z ∈ (extChartAt J p).target) :
    chartPullback (J := J) p g ∘ (extChartAt J p).symm =ᶠ[𝓝 z] g :=
  eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hz) fun w hw ↦ by
    simp only [chartPullback, comp_apply, indicator_of_mem ((extChartAt J p).map_target hw),
      (extChartAt J p).right_inv hw]

omit [J.Boundaryless] in
private theorem support_chartPullback_subset (p : N) {g : F → ℝ} {K : Set F}
    (hK : tsupport g ⊆ K) :
    support (chartPullback (J := J) p g) ⊆ (extChartAt J p).symm '' K := by
  intro y hy
  by_cases hys : y ∈ (extChartAt J p).source
  · rw [mem_support, chartPullback, indicator_of_mem hys] at hy
    exact ⟨extChartAt J p y, hK (subset_tsupport _ hy), (extChartAt J p).left_inv hys⟩
  · exact absurd (indicator_of_notMem hys _) hy

variable [IsManifold J ∞ N] [T2Space N]

omit [T2Space N] in
private theorem contDiff_chartTransfer (p : N) {ζ : N → ℝ} (hζ : ContMDiff J 𝓘(ℝ) 1 ζ)
    (hc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ (chartAt G p).source) :
    ContDiff ℝ 1 (chartTransfer (J := J) p ζ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (extChartAt J p).target
  · have hsymm : ContMDiffAt 𝓘(ℝ, F) J 1 (extChartAt J p).symm z :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hz)).of_le (by norm_num)
    exact (contMDiffAt_iff_contDiffAt.1 ((hζ _).comp z hsymm)).congr_of_eventuallyEq
      (chartTransfer_eventuallyEq p ζ hz)
  · have hzL : z ∉ tsupport (chartTransfer (J := J) p ζ) := fun h ↦ hz (by
      obtain ⟨y, hy, rfl⟩ := tsupport_chartTransfer_subset p hc hζs h
      exact (extChartAt J p).map_source (by rw [extChartAt_source]; exact hζs hy))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hzL)

omit [J.Boundaryless] in
private theorem contMDiff_chartPullback (p : N) {g : F → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set F}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt J p).target) (hgK : tsupport g ⊆ K) :
    ContMDiff J 𝓘(ℝ) ∞ (chartPullback (J := J) p g) := by
  have hK' : IsCompact ((extChartAt J p).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKt)
  intro y
  by_cases hys : y ∈ (extChartAt J p).source
  · exact (hg.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hys))).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_extChartAt_source p).mem_nhds hys) fun _ hw ↦
        indicator_of_mem hw _)
  · have hyK : y ∉ (extChartAt J p).symm '' K := fun ⟨z, hz, hzy⟩ ↦
      hys (hzy ▸ (extChartAt J p).map_target (hKt hz))
    exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds hyK)
        fun _ hw ↦ notMem_support.1 fun h ↦ hw (support_chartPullback_subset p hgK h))

variable [FiniteDimensional ℝ F]

/-- **Smooth approximation in one chart.** A compactly supported `C¹` function supported in an
open subset `O` of the source of the preferred chart at `p` is the uniform limit of smooth
functions supported in one compact subset of `O`, whose chart derivatives converge uniformly. -/
private theorem exists_contMDiff_tendstoUniformly_of_tsupport_subset_chart (p : N)
    {ζ : N → ℝ} (hζ : ContMDiff J 𝓘(ℝ) 1 ζ) (hc : HasCompactSupport ζ) {O : Set N}
    (hO : IsOpen O) (hOs : O ⊆ (chartAt G p).source) (hζO : tsupport ζ ⊆ O) :
    ∃ (hs : ℕ → N → ℝ) (K : Set N), IsCompact K ∧ K ⊆ O ∧
      (∀ n, ContMDiff J 𝓘(ℝ) ∞ (hs n) ∧ tsupport (hs n) ⊆ K) ∧
      TendstoUniformly hs ζ atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ (chartAt G p).source,
        ‖fderiv ℝ (hs n ∘ (extChartAt J p).symm) (extChartAt J p y) -
          fderiv ℝ (ζ ∘ (extChartAt J p).symm) (extChartAt J p y)‖ ≤ ε := by
  set φ := extChartAt J p with hφ
  have hsrc : φ.source = (chartAt G p).source := extChartAt_source J p
  have hKs : tsupport ζ ⊆ φ.source := hsrc ▸ hζO.trans hOs
  set U := φ.target ∩ φ.symm ⁻¹' O
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hO
  have hgU : tsupport (chartTransfer (J := J) p ζ) ⊆ U := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := tsupport_chartTransfer_subset p hc (hζO.trans hOs) hz
    exact ⟨φ.map_source (hKs hy), by rw [mem_preimage, φ.left_inv (hKs hy)]; exact hζO hy⟩
  obtain ⟨gs, Kg, hKg, hKgU, hgs, hval, hder⟩ :=
    ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv
      (contDiff_chartTransfer p hζ hc (hζO.trans hOs))
      ((hc.image_of_continuousOn ((continuousOn_extChartAt p).mono hKs)).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_chartTransfer_subset p hc (hζO.trans hOs))) hU hgU
  have hKgt : Kg ⊆ φ.target := fun z hz ↦ (hKgU hz).1
  have hK : IsCompact (φ.symm '' Kg) :=
    hKg.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKgt)
  refine ⟨fun n ↦ chartPullback (J := J) p (gs n), φ.symm '' Kg, hK,
    image_subset_iff.2 fun z hz ↦ (hKgU hz).2, fun n ↦ ⟨contMDiff_chartPullback p (hgs n).1 hKg
      hKgt (hgs n).2, closure_minimal (support_chartPullback_subset p (hgs n).2) hK.isClosed⟩,
    ?_, fun ε hε ↦ ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hval ε hε] with n hn y
    by_cases hys : y ∈ φ.source
    · have hζy : ζ y = chartTransfer (J := J) p ζ (φ y) := by
        simp only [chartTransfer, ← hφ, indicator_of_mem (φ.map_source hys), comp_apply,
          φ.left_inv hys]
      simpa only [chartPullback, ← hφ, indicator_of_mem hys, comp_apply, hζy] using hn (φ y)
    · have hζy : ζ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hys (hKs h)
      simp only [chartPullback, ← hφ, indicator_of_notMem hys, hζy, dist_self, hε]
  · filter_upwards [Metric.tendstoUniformly_iff.1 hder ε hε] with n hn y hy
    have hz : φ y ∈ φ.target := φ.map_source (hsrc ▸ hy)
    rw [(chartPullback_comp_symm_eventuallyEq p (gs n) hz).fderiv_eq,
      ← (chartTransfer_eventuallyEq p ζ hz).fderiv_eq, ← dist_eq_norm, dist_comm]
    exact (hn _).le

end Chart

section Global

private theorem tendstoUniformly_finset_sum {ι α : Type*} (s : Finset ι) {u : ι → ℕ → α → ℝ}
    {v : ι → α → ℝ} (h : ∀ i ∈ s, TendstoUniformly (u i) (v i) atTop) :
    TendstoUniformly (fun n y ↦ ∑ i ∈ s, u i n y) (fun y ↦ ∑ i ∈ s, v i y) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ hU ↦ Eventually.of_forall fun _ _ ↦ by simpa using refl_mem_uniformity hU
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
private theorem sum_smoothPartitionOfUnity_mul {ι : Type*} [Fintype ι] {s : Set N}
    (ρ : SmoothPartitionOfUnity ι J N s) {ζ : N → ℝ} (hζ : tsupport ζ ⊆ s) (y : N) :
    ∑ i, ρ i y * ζ y = ζ y := by
  by_cases hy : y ∈ tsupport ζ
  · rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (hζ hy), one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hy]

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- Every point has a chart neighbourhood on which the gradient of a function differentiable in
the chart is bounded by a fixed multiple of its chart derivative. -/
private theorem exists_norm_mgradient_le_mul_norm_fderiv_chart (p : N) :
    ∃ C > 0, ∃ V : Set N, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt G p).source ∧
      ∀ y ∈ V, ∀ f : N → ℝ,
        DifferentiableAt ℝ (f ∘ (extChartAt J p).symm) (extChartAt J p y) →
        ‖mgradient J f y‖ ≤ C * ‖fderiv ℝ (f ∘ (extChartAt J p).symm) (extChartAt J p y)‖ := by
  obtain ⟨C, hC, hev⟩ :=
    exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := J) p
  obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 (hev.and (chart_source_mem_nhds G p))
  exact ⟨C, hC, V, hVo, hpV, fun y hy ↦ (hVsub hy).2, fun y hy ↦ (hVsub hy).1⟩

omit [FiniteDimensional ℝ F] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
private theorem differentiableAt_comp_extChartAt_symm [J.Boundaryless] {u : N → ℝ}
    (hu : ContMDiff J 𝓘(ℝ) 1 u)
    (p y : N) (hy : y ∈ (chartAt G p).source) :
    DifferentiableAt ℝ (u ∘ (extChartAt J p).symm) (extChartAt J p y) := by
  have hz : extChartAt J p y ∈ (extChartAt J p).target :=
    (extChartAt J p).map_source ((extChartAt_source J p).symm ▸ hy)
  have hsymm : ContMDiffAt 𝓘(ℝ, F) J 1 (extChartAt J p).symm (extChartAt J p y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).of_le (by norm_num)
  exact (contMDiffAt_iff_contDiffAt.1 ((hu _).comp _ hsymm)).differentiableAt one_ne_zero

omit [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- On a chart neighbourhood where the gradient is controlled by the chart derivative, a uniform
bound on the difference of chart derivatives of two `C¹` functions supported there bounds the
difference of their gradients. -/
private theorem norm_mgradient_sub_le_of_chart [J.Boundaryless] {c : N} {C ε : ℝ} (hC : 0 < C)
    {V : Set N} (hVs : V ⊆ (chartAt G c).source)
    (hVb : ∀ y ∈ V, ∀ f : N → ℝ,
      DifferentiableAt ℝ (f ∘ (extChartAt J c).symm) (extChartAt J c y) →
      ‖mgradient J f y‖ ≤ C * ‖fderiv ℝ (f ∘ (extChartAt J c).symm) (extChartAt J c y)‖)
    {u w : N → ℝ} (hu : ContMDiff J 𝓘(ℝ) 1 u) (hw : ContMDiff J 𝓘(ℝ) 1 w)
    (huV : tsupport u ⊆ V) (hwV : tsupport w ⊆ V)
    (h : ∀ y ∈ (chartAt G c).source,
      ‖fderiv ℝ (u ∘ (extChartAt J c).symm) (extChartAt J c y) -
        fderiv ℝ (w ∘ (extChartAt J c).symm) (extChartAt J c y)‖ ≤ ε) (y : N) :
    ‖mgradient J u y - mgradient J w y‖ ≤ C * ε := by
  by_cases hy : y ∈ V
  · have hd1 := differentiableAt_comp_extChartAt_symm hu c y (hVs hy)
    have hd2 := differentiableAt_comp_extChartAt_symm hw c y (hVs hy)
    rw [← mgradient_sub_apply (hu.mdifferentiableAt one_ne_zero)
      (hw.mdifferentiableAt one_ne_zero)]
    have hb := hVb y hy (u - w) (hd1.sub hd2)
    rw [show (u - w) ∘ (extChartAt J c).symm =
      u ∘ (extChartAt J c).symm - w ∘ (extChartAt J c).symm from rfl, fderiv_sub hd1 hd2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (h y (hVs hy)) hC.le)
  · rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (huV h),
      mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hwV h), sub_zero, norm_zero]
    exact mul_nonneg hC.le ((norm_nonneg _).trans (h c (mem_chart_source G c)))

variable [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]

/-- **Smooth approximation in `C¹` on a Riemannian manifold.** A compactly supported `C¹`
function is the uniform limit of smooth functions, all supported in one compact set, whose
gradients converge uniformly in the Riemannian norm. -/
theorem exists_contMDiff_tendstoUniformly_mgradient {ζ : N → ℝ} (hζ : ContMDiff J 𝓘(ℝ) 1 ζ)
    (hc : HasCompactSupport ζ) :
    ∃ (ζs : ℕ → N → ℝ) (K : Set N), IsCompact K ∧
      (∀ n, ContMDiff J 𝓘(ℝ) ∞ (ζs n) ∧ tsupport (ζs n) ⊆ K) ∧
      TendstoUniformly ζs ζ atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ‖mgradient J (ζs n) y - mgradient J ζ y‖ ≤ ε := by
  choose C hC V hVo hpV hVs hVb using exists_norm_mgradient_le_mul_norm_fderiv_chart
    (J := J) (N := N)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V hVo fun y _ ↦ mem_iUnion.2 ⟨y, hpV y⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J (isClosed_tsupport ζ)
    (fun i : t ↦ V i) (fun i ↦ hVo i) fun y hy ↦ by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  let ζi : t → N → ℝ := fun i y ↦ ρ i y * ζ y
  have hζi (i : t) : ContMDiff J 𝓘(ℝ) 1 (ζi i) := ((ρ i).contMDiff.of_le (by norm_num)).mul hζ
  have hsub (i : t) : tsupport (ζi i) ⊆ V i := tsupport_mul_subset_left.trans (hρ i)
  choose hs K hK hKV hsm hval hder using fun i : t ↦
    exists_contMDiff_tendstoUniformly_of_tsupport_subset_chart (i : N) (hζi i) hc.mul_left
      (hVo i) (hVs i) (hsub i)
  have hsumζ : ζ = fun y ↦ ∑ i, ζi i y :=
    funext fun y ↦ (sum_smoothPartitionOfUnity_mul ρ subset_rfl y).symm
  refine ⟨fun n y ↦ ∑ i, hs i n y, ⋃ i, K i, isCompact_iUnion hK, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ContMDiff.sum fun i _ ↦ (hsm i n).1
  · refine closure_minimal (fun y hy ↦ ?_) (isClosed_iUnion_of_finite fun i ↦ (hK i).isClosed)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact mem_iUnion.2 ⟨i, (hsm i n).2 (subset_tsupport _ hi)⟩
  · rw [hsumζ]
    exact tendstoUniformly_finset_sum Finset.univ fun i _ ↦ hval i
  · intro ε hε
    set m : ℝ := (Fintype.card t : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hev : ∀ᶠ n in atTop, ∀ i : t, ∀ y ∈ (chartAt G (i : N)).source,
        ‖fderiv ℝ (hs i n ∘ (extChartAt J (i : N)).symm) (extChartAt J (i : N) y) -
          fderiv ℝ (ζi i ∘ (extChartAt J (i : N)).symm) (extChartAt J (i : N) y)‖ ≤
          ε / ((m + 1) * C i) :=
      eventually_all.2 fun i ↦ hder i _ (div_pos hε (mul_pos (by linarith) (hC i)))
    filter_upwards [hev] with n hn y
    have hbound (i : t) : ‖mgradient J (hs i n) y - mgradient J (ζi i) y‖ ≤ ε / (m + 1) := by
      refine (norm_mgradient_sub_le_of_chart (hC i) (hVs i) (hVb i)
        ((hsm i n).1.of_le (by simp)) (hζi i) ((hsm i n).2.trans (hKV i)) (hsub i) (hn i)
        y).trans_eq ?_
      have := (hC i).ne'
      field_simp
    rw [mgradient_sum Finset.univ fun i _ ↦ (hsm i n).1.mdifferentiableAt (by simp)]
    conv_lhs => rw [hsumζ, mgradient_sum Finset.univ fun i _ ↦
      (hζi i).mdifferentiableAt one_ne_zero, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ‖mgradient J (hs i n) y - mgradient J (ζi i) y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : t, ε / (m + 1) := Finset.sum_le_sum fun i _ ↦ hbound i
      _ ≤ ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
          div_le_iff₀ (by linarith)]
        nlinarith

end Global

end TauCeti.Manifold
