/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.SmoothApprox.Chart
import TauCeti.Topology.Algebra.IsUniformGroup.Basic

/-!
# Smooth approximation of compactly supported `C¹` functions in `C¹`

A compactly supported `C¹` function `ζ` on a boundaryless manifold with a continuous
Riemannian metric is the uniform limit of smooth functions `ζₙ`, all supported in one
compact subset of a prescribed open neighbourhood of the support,
whose gradients converge uniformly to that of `ζ` in the Riemannian norm
(`ContMDiff.exists_contMDiff_tendstoUniformly_mgradient`). This is how an inequality proved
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

section Global

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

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
  have hys : y ∈ (extChartAt J p).source := (extChartAt_source J p).symm ▸ hy
  have hz := (extChartAt J p).map_source hys
  exact ((hu _).contDiffAt_comp_extChartAt_symm_of_mem_target hz).differentiableAt one_ne_zero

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
    rw [← (hu.mdifferentiableAt one_ne_zero).mgradient_sub_apply
      (hw.mdifferentiableAt one_ne_zero)]
    have hb := hVb y hy (u - w) (hd1.sub hd2)
    rw [Pi.sub_comp, fderiv_sub hd1 hd2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (h y (hVs hy)) hC.le)
  · rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (huV h),
      mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hwV h), sub_zero, norm_zero]
    exact mul_nonneg hC.le ((norm_nonneg _).trans (h c (mem_chart_source G c)))

variable [J.Boundaryless] [T2Space N]

/-- **Smooth approximation in `C¹` on a Riemannian manifold.** A compactly supported `C¹`
function is the uniform limit of smooth functions supported in one compact subset of any
prescribed open neighbourhood of its support. The gradients converge uniformly in the
Riemannian norm. -/
theorem _root_.ContMDiff.exists_contMDiff_tendstoUniformly_mgradient {ζ : N → ℝ}
    (hζ : ContMDiff J 𝓘(ℝ) 1 ζ)
    (hc : HasCompactSupport ζ) {U : Set N} (hU : IsOpen U) (hζU : tsupport ζ ⊆ U) :
    ∃ (ζs : ℕ → N → ℝ) (K : Set N), IsCompact K ∧ K ⊆ U ∧
      (∀ n, ContMDiff J 𝓘(ℝ) ∞ (ζs n) ∧ tsupport (ζs n) ⊆ K) ∧
      TendstoUniformly ζs ζ atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ‖mgradient J (ζs n) y - mgradient J ζ y‖ ≤ ε := by
  choose C hC V hVo hpV hVs hVb using exists_norm_mgradient_le_mul_norm_fderiv_chart
    (J := J) (N := N)
  obtain ⟨t, ρ, hρ, -, -, -, hρsum⟩ := hc.isCompact.exists_finset_contMDiff_sum_eq_one
    J (n := ∞) le_rfl (U := fun i ↦ V i ∩ U) (fun i ↦ (hVo i).inter hU)
    (fun x hx ↦ ⟨x, hpV x, hζU hx⟩)
  let ζi : t → N → ℝ := fun i y ↦ ρ i y * ζ y
  have hζi (i : t) : ContMDiff J 𝓘(ℝ) 1 (ζi i) := ((ρ i).contMDiff.of_le (by norm_num)).mul hζ
  have hsub (i : t) : tsupport (ζi i) ⊆ V i ∩ U := tsupport_mul_subset_left.trans (hρ i)
  choose hs K hK hKV hsm hval hder using fun i : t ↦
    exists_contMDiff_tendstoUniformly_of_tsupport_subset_chart (i : N) (hζi i) hc.mul_left
      ((hVo i).inter hU) (inter_subset_left.trans (hVs i)) (hsub i)
  have hsumζ : ζ = fun y ↦ ∑ i, ζi i y := by
    funext y
    by_cases hy : y ∈ tsupport ζ
    · simp [ζi, ← Finset.sum_mul, Finset.sum_attach t (fun i ↦ ρ i y), hρsum y hy]
    · simp [ζi, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨fun n y ↦ ∑ i, hs i n y, ⋃ i, K i, isCompact_iUnion hK,
    iUnion_subset fun i ↦ (hKV i).trans inter_subset_right, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ContMDiff.sum fun i _ ↦ (hsm i n).1
  · refine closure_minimal (fun y hy ↦ ?_) (isClosed_iUnion_of_finite fun i ↦ (hK i).isClosed)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact mem_iUnion.2 ⟨i, (hsm i n).2 (subset_tsupport _ hi)⟩
  · rw [hsumζ]
    exact TendstoUniformly.finsetSum Finset.univ fun i _ ↦ hval i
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
        ((hsm i n).1.of_le (by simp)) (hζi i) ((hsm i n).2.trans ((hKV i).trans inter_subset_left))
        ((hsub i).trans inter_subset_left) (hn i)
        y).trans_eq ?_
      have := (hC i).ne'
      field_simp
    rw [Finset.mgradient_sum Finset.univ fun i _ ↦ (hsm i n).1.mdifferentiableAt (by simp)]
    conv_lhs => rw [hsumζ, Finset.mgradient_sum Finset.univ fun i _ ↦
      (hζi i).mdifferentiableAt one_ne_zero, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ‖mgradient J (hs i n) y - mgradient J (ζi i) y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : t, ε / (m + 1) := Finset.sum_le_sum fun i _ ↦ hbound i
      _ ≤ ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
          div_le_iff₀ (by linarith)]
        nlinarith

end Global

end TauCeti.Manifold
