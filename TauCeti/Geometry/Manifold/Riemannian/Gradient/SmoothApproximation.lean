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
import TauCeti.Topology.LocallyFinite.Basic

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
smooth partition of unity subordinate to chart neighbourhoods on which differences of gradients are
controlled by differences of chart derivatives
(`exists_eventually_norm_mgradient_sub_le_mul_norm_fderiv_comp_extChartAt_symm_sub`)
splits `ζ` into pieces supported in single charts; each piece is mollified in its chart and the
approximations are summed.
-/

public noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [J.Boundaryless] [T2Space N]

/-- The local step: every point has an open neighbourhood `V` such that the approximation theorem
holds for the `C¹` functions with compact support in `V`. -/
private theorem exists_isOpen_forall_exists_contMDiff_tendstoUniformly_mgradient (p : N) :
    ∃ V : Set N, IsOpen V ∧ p ∈ V ∧ ∀ ζ : N → ℝ, ContMDiff J 𝓘(ℝ) 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ V → ∀ U : Set N, IsOpen U → tsupport ζ ⊆ U →
      ∃ (ζs : ℕ → N → ℝ) (K : Set N), IsCompact K ∧ K ⊆ U ∧
        (∀ n, ContMDiff J 𝓘(ℝ) ∞ (ζs n) ∧ tsupport (ζs n) ⊆ K) ∧
        TendstoUniformly ζs ζ atTop ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ‖mgradient J (ζs n) y - mgradient J ζ y‖ ≤ ε := by
  obtain ⟨C, hC, hev⟩ :=
    exists_eventually_norm_mgradient_sub_le_mul_norm_fderiv_comp_extChartAt_symm_sub (I := J) p
  obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 (hev.and (chart_source_mem_nhds G p))
  have hVs : V ⊆ (chartAt G p).source := fun y hy ↦ (hVsub hy).2
  refine ⟨V, hVo, hpV, fun ζ hζ hc hζV U hU hζU ↦ ?_⟩
  obtain ⟨ζs, K, hK, hKV, hsm, hval, hder⟩ :=
    exists_contMDiff_tendstoUniformly_of_tsupport_subset_chart p hζ hc (hVo.inter hU)
      (hζV.trans hVs) (subset_inter hζV hζU)
  refine ⟨ζs, K, hK, hKV.trans inter_subset_right, hsm, hval, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hder _ (div_pos hε hC)] with n hn y
  by_cases hy : y ∈ V
  · have hys : y ∈ (extChartAt J p).source := by rw [extChartAt_source]; exact hVs hy
    refine ((hVsub hy).1 _ _
      (((hsm n).1.mdifferentiableAt (by simp)).differentiableAt_comp_extChartAt_symm_of_mem_source
        hys)
      ((hζ.mdifferentiableAt one_ne_zero).differentiableAt_comp_extChartAt_symm_of_mem_source
        hys)).trans ?_
    rw [← dist_eq_norm, dist_comm, ← le_div_iff₀' hC]
    exact (hn y (hVs hy)).le
  · rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hKV ((hsm n).2 h)).1,
      mgradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hζV h), sub_zero, norm_zero]
    exact hε.le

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
  choose V hVo hpV happrox using
    exists_isOpen_forall_exists_contMDiff_tendstoUniformly_mgradient (J := J) (N := N)
  obtain ⟨t, ρ, hρ, -, -, -, hρsum⟩ := hc.isCompact.exists_finset_contMDiff_sum_eq_one
    J (n := ∞) le_rfl hVo (fun x _ ↦ ⟨x, hpV x⟩)
  let ζi : t → N → ℝ := fun i y ↦ ρ i y * ζ y
  have hζi (i : t) : ContMDiff J 𝓘(ℝ) 1 (ζi i) := ((ρ i).contMDiff.of_le (by norm_num)).mul hζ
  choose hs K hK hKU hsm hval hder using fun i : t ↦
    happrox i (ζi i) (hζi i) hc.mul_left (tsupport_mul_subset_left.trans (hρ i)) U hU
      (tsupport_mul_subset_right.trans hζU)
  have hsumζ : ζ = fun y ↦ ∑ i, ζi i y := by
    funext y
    by_cases hy : y ∈ tsupport ζ
    · simp [ζi, ← Finset.sum_mul, Finset.sum_attach t (fun i ↦ ρ i y), hρsum y hy]
    · simp [ζi, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨fun n y ↦ ∑ i, hs i n y, ⋃ i, K i, isCompact_iUnion hK,
    iUnion_subset hKU, fun n ↦ ⟨?_, ?_⟩, ?_, fun ε hε ↦ ?_⟩
  · exact ContMDiff.sum fun i _ ↦ (hsm i n).1
  · have hl := (locallyFinite_of_finite (fun i ↦ Function.support (hs i n))).tsupport_finsum_subset
    simpa only [finsum_eq_sum_of_fintype, Finset.sum_apply] using
      hl.trans (iUnion_mono fun i ↦ (hsm i n).2)
  · rw [hsumζ]
    exact Finset.univ.tendstoUniformly_sum fun i _ ↦ hval i
  · set m : ℝ := (Fintype.card t : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    filter_upwards [eventually_all.2 fun i ↦ hder i (ε / (m + 1)) (by positivity)] with n hn y
    rw [Finset.mgradient_sum Finset.univ fun i _ ↦ (hsm i n).1.mdifferentiableAt (by simp)]
    conv_lhs => rw [hsumζ, Finset.mgradient_sum Finset.univ fun i _ ↦
      (hζi i).mdifferentiableAt one_ne_zero, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ‖mgradient J (hs i n) y - mgradient J (ζi i) y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : t, ε / (m + 1) := Finset.sum_le_sum fun i _ ↦ hn i y
      _ ≤ ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
          div_le_iff₀ (by linarith)]
        nlinarith

end TauCeti.Manifold
