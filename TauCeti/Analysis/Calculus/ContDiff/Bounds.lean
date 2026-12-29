/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Topology.Compactness.Normed
import TauCeti.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Uniform derivative bounds on compact sets

This file collects bounds on iterated derivatives that follow from their continuity on compact
sets: a uniform bound for a linear change of variables, and a bound by any power of the Japanese
bracket near the zero frequency. It also records the Leibniz bound for a bilinear expression in two
maps whose derivatives are bounded at a point, and the effect of a dilation on such bounds.

Fix maps `τ : E → F` and `L : E → (G →L H)` that are `C^n` on `s`. The operator
`φ ↦ (z ↦ L z (φ (τ z)))` is linear in `φ`, and by the Leibniz and Faà di Bruno bounds its
order-`n` derivative on a compact set `K ⊆ s` is controlled by the derivatives of `φ` of order at
most `n` along `τ '' K`, with a constant depending only on `τ`, `L`, `K` and `n`. Consequently, if
those derivatives of a family `φ i` tend to zero uniformly along `τ` on `K`, so does the order-`n`
derivative of `z ↦ L z (φ i (τ z))`.

This is the estimate behind continuity of such operators for topologies of uniform convergence of
derivatives on compact sets: a bilinear form read in one chart is of this shape in any other
chart, with `τ` the transition map and `L z` the pullback along its derivative.

A `C^k` function of a position `x` and a frequency `ξ` has bounded derivatives for `x` in a compact
set and `ξ` in a ball, and the Japanese bracket `(1 + ‖ξ‖ ^ 2) ^ (1 / 2)` is bounded above and
below on a ball. So these derivatives are bounded by every power of the Japanese bracket, which is
how symbol estimates are proved near the zero frequency, where no decay is needed.

## Main results

* `ContDiffOn.exists_bound_iteratedFDerivWithin`: on a compact subset, the derivatives of order at
  most `n` of a `C^n` map are bounded by one constant.
* `ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen`: the same for the derivatives of a
  map that is `C^n` on an open set, with a nonnegative constant.
* `ContDiffOn.exists_bound_norm_iteratedFDeriv_of_isCompact_closure`: bounds on an open set
  from finite-order smoothness on its compact closure.
* `ContDiff.exists_norm_iteratedDeriv_le_of_isCompact`: the same for the iterated derivatives of
  order at most `n` of a `C^n` function of one variable on a compact set.
* `IsCompact.exists_forall_norm_fderiv_le`: one constant bounds on a compact set the derivatives of
  finitely many maps `β e` that are `C^1` there and of any `g` with `D g = -∑_e D β_e`.
* `ContDiff.exists_forall_norm_fderiv_le_and_norm_le`: a `C^1` map `f (t, y)` and its derivative in
  `y` are bounded on a closed neighbourhood of the graph of a continuous map over a compact set.
* `ContDiffOn.exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen`: for a family `f p` that is
  `C^n` jointly in `(p, x)`, the derivatives of order at most `n` of the partial maps `f p` are
  bounded on a compact set by one constant, uniformly for `p` in a compact set.
* `TauCeti.exists_forall_norm_iteratedFDeriv_le_of_isCompact`: one nonnegative constant bounds the
  derivatives of order at most `n` of finitely many `C^n` maps on a compact set.
* `HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff`: the derivatives of order at most `n`
  of a compactly supported `C^n` map are bounded by one constant.
* `ContDiffOn.exists_forall_norm_fderiv_le_of_hasCompactSupport`: a map that is `C¹` on an open set
  `s` and has compact support inside `s` has bounded derivative on `s`.
* `ContDiff.exists_forall_sum_fderiv_single_sq_le_of_hasCompactSupport_fderiv`: a `C¹` function on
  `ℝ^ι` whose derivative has compact support has bounded squared gradient.
* `ContDiffAt.exists_ball_bound_iteratedFDeriv`: on some ball around a point where a map is
  `C^n`, its derivatives of order at most `n` are bounded by one constant.
* `ContDiffAt.exists_lipschitzOnWith_fderiv`: near a point where a map is `C²`, it is `C¹` and has
  Lipschitz derivative.
* `ContDiffOn.exists_norm_iteratedFDerivWithin_clm_apply_comp_le`: the linear bound on the
  derivatives of `z ↦ L z (φ (τ z))`.
* `ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_clm_apply_comp`: its consequence for uniform
  convergence to zero.
* `ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul`: the case of a scalar multiple
  `c • φ i`.
* `ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul_of_tsupport_subset`: its localized form
  for a compactly supported cutoff, with convergence on all of a closed set.
* `TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero`: derivative convergence of `f i` to
  `f₀` is derivative convergence of `f i - f₀` to zero, with an open-set form
  `TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero_of_isOpen`.
* `ContDiff.exists_norm_iteratedFDeriv_le_one_add_norm_sq_rpow_of_norm_le`: for `x` in a compact set
  and `ξ` in a ball, the derivatives of a `C^k` function of `(x, ξ)` are bounded by every power of
  the Japanese bracket `(1 + ‖ξ‖ ^ 2) ^ (1 / 2)`.
* `Continuous.exists_norm_le_one_add_norm_sq_rpow_of_norm_le`: on a ball, a continuous function
  is bounded by every power of the Japanese bracket.
* `ContDiff.exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm`: a smooth map which agrees outside a
  ball with a map of bounded order-`n` derivative has a bounded order-`n` derivative.
* `ContDiff.exists_bound_iteratedFDeriv_of_eqOn_compl`: a `C^i` map, `1 ≤ i`, which is affine
  outside a compact set has a bounded `i`-th derivative.
* `ContDiff.exists_norm_iteratedFDeriv_le_one_add_norm_sq_rpow_of_eq_zero_of_lt_norm`: the
  order-`n` derivative of a `C^n` map vanishing outside a ball is bounded by every power of the
  Japanese bracket.
* `ContinuousLinearMap.exists_norm_iteratedFDeriv_comp_left_le`: composing on the left with a
  continuous linear map preserves a bound on the `k`-th derivative by a multiple of a weight.
* `ContinuousLinearMap.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear`: the Leibniz bound at a
  point for `x ↦ B (f x) (g x)` from bounds on the derivatives of `f` and `g` at that point;
  `TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset` is the version for a product `f g`
  where `f` is only controlled near the support of `g`, and
  `TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_inter_subset` the version at the points of a
  set `T` where `f` is only controlled near `tsupport g ∩ T`.
* `ContDiff.norm_iteratedFDeriv_mul_le_two_pow`: the same for a product `f * g` in a normed
  algebra, with one bound for all orders at most `N`.
* `ContDiff.norm_iteratedFDeriv_pow_le_two_pow`: the resulting bound for a power `f ^ j`.
* `ContDiff.norm_iteratedFDeriv_sq_sub_self_le_two_pow`: the resulting bound for `f ^ 2 - f`.
* `ContDiffAt.norm_iteratedFDeriv_smul_const_le`: the order-`k` derivative of `y ↦ f y • v` is at
  most that of `f` times `‖v‖`.
* `ContDiffWithinAt.norm_iteratedFDerivWithin_smul_const`: the exact norm formula for a
  scalar function times a fixed vector on a set of unique differentiability.
* `ContDiffAt.norm_iteratedFDeriv_smul_const`: for `𝕜`-valued `f`, it equals that of `f` times
  `‖v‖`.
* `ContDiff.norm_iteratedFDeriv_comp_const_smul_le`: rescaling the variable by `c` with
  `1 ≤ ‖c‖` multiplies uniform derivative bounds of order at most `N` by at most `‖c‖ ^ N`.
* `ContDiff.norm_iteratedFDeriv_comp_const_smul_sub_comp_const_smul_le`: if `‖D^k f‖ ≤ M`, then
  the `k`-th derivative of `f (a ·) - f (b ·)` is at most `(‖a‖ ^ k + ‖b‖ ^ k) M`.
* `ContinuousLinearMap.isBigO_iteratedFDeriv_of_bilinear`: along any filter, if the derivatives of
  order at most `n` of `f` and `g` are `O(ρ₁)` and `O(ρ₂)`, then the order-`n` derivative of
  `y ↦ B (f y) (g y)` is `O(ρ₁ ρ₂)`.
* `ContDiff.isBigO_iteratedFDeriv_smulRight`: the same for `y ↦ (f y).smulRight (g y)`.
* `ContinuousLinearMap.isBigO_iteratedFDeriv_comp_left`: along any filter, if the order-`n`
  derivative of `f` is `O(ρ)`, then so is that of `y ↦ L (f y)`.
* `ContDiff.isBigO_iteratedFDeriv_smul_const`: the same for `y ↦ f y • v` with `𝕜`-valued `f`
  and a fixed vector `v`.
* `ContDiff.isBigO_iteratedFDeriv_add`, `ContDiff.isBigO_iteratedFDeriv_sub`: if the order-`n`
  derivatives of `f` and `g` are `O(ρ)`, then so are those of `f + g` and `f - g`.
* `ContDiff.isBigO_iteratedFDeriv_mul`: the bilinear bound for the product `y ↦ f y * g y` in a
  normed algebra.
* `ContinuousLinearMap.norm_iteratedFDeriv_comp_left_le_of_forall_le`: bounded derivatives of `f`
  up to order `N` give bounded derivatives of `L ∘ f`, with the bound multiplied by `‖L‖`.
* `ContinuousLinearMap.exists_bound_iteratedFDeriv_comp_left`: the same with a separate bound for
  each order, in existential form.
* `ContDiff.continuousLinearMap_comp_fderiv_and_exists_bound_iteratedFDeriv`: a continuous linear
  map applied to the derivative of a `C^{n+1}` map with bounded derivatives through order `n + 1`
  is a `C^n` map with bounded derivatives through order `n`.
* `TauCeti.norm_iteratedFDeriv_smul_le_of_isOpen`: the Leibniz bound for `z ↦ c z • f z` at a
  point of an open set on which both factors are smooth.
* `TauCeti.norm_iteratedFDeriv_smul_le_of_forall_le`: the Leibniz bound for `z ↦ c z • f z` at a
  point from bounds on the derivatives of both factors there.
* `IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow`: composing with a map that is `C^m` near
  a compact set `K` turns derivative bounds `‖Dʲ f x‖ ≤ Dʲ` at points with `f x ∈ K` into bounds
  `(A D)ʲ`, with one constant `A` for all of `K`;
  `IsCompact.exists_norm_iteratedDeriv_comp_le_mul_pow` is the same for curves.
* `IsCompact.exists_bound_iteratedFDeriv_comp`: if `g` is `C^m` on an open set containing a
  compact set `K`, one constant bounds the derivatives of order at most `m` of `g ∘ f` at `x`, for
  all `f` which are `C^m` at `x` with `f x ∈ K` and derivatives of orders `1, …, m` at `x` bounded
  by `C`.
* `ContDiff.exists_forall_norm_iteratedFDeriv_le_mul_pow_of_eq_pow_smul`: a function
  `h^n • Q (p, h)` with `Q` of class `C^k` has derivatives in `p` through order `k` bounded by
  `C |h|^n`, uniformly for `p` in a compact set and `h` in a bounded interval.
* `ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_of_le_left`,
  `ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_of_le_right`: the Leibniz rule in scaled units. If
  one factor of `g • f` has `hⁱ ‖Dⁱ ·‖ ≤ B` for `i ≤ k`, then
  `hⁿ ‖Dⁿ (g • f)‖ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖Dʲ ·‖` of the other factor, for `n ≤ k`;
  `TauCeti.nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le` records that such a bound has `0 ≤ B`.
* `ContDiff.pow_mul_norm_iteratedFDeriv_clm_apply_le_of_le_left`: the same for
  `y ↦ A y (f y)` with an operator-valued factor `A` obeying the bounds.
* `TauCeti.isBigO_principal_norm_fst_le_exp_iff`: a family `X × Z → Y` is `O(exp (-κ ‖z‖))`
  along the window `‖p‖ ≤ r` iff one constant `K` bounds it by `K exp (-κ ‖z‖)` there.
* `TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_isBigO`: derivatives of a family
  `P × E → G` of order at most `n` that are `O(exp (-c ‖z‖))` uniformly for `‖p‖ ≤ r` are bounded
  by one constant times `exp (-c ‖z‖)` there for `‖z‖` large.
* `TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_le_norm`: such a bound for `‖z‖` large
  extends to all `z`, by compactness of the rest of the window.
-/

public section

open Set
open scoped NNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- On a compact subset `K` of `s`, the derivatives within `s` of order at most `n` of a map that
is `C^n` on `s` are bounded by a single constant. -/
theorem ContDiffOn.exists_bound_iteratedFDerivWithin {u : E → F} {s K : Set E} {n : ℕ}
    (hu : ContDiffOn 𝕜 n u s) (hs : UniqueDiffOn 𝕜 s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ A, ∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDerivWithin 𝕜 i u s z‖ ≤ A := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := fun z ↦ ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin 𝕜 i u s z‖)
    (continuousOn_finsetSum _ fun i hi ↦
      ((hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast Finset.mem_range_succ_iff.mp hi)
        hs).mono hKs).norm)
  refine ⟨A, fun i hi z hz ↦ ((Finset.single_le_sum (f := fun i ↦ ‖iteratedFDerivWithin 𝕜 i u s z‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range_succ_iff.mpr hi)).trans (le_abs_self _)).trans ?_⟩
  simpa only [Real.norm_eq_abs] using hA z hz

/-- For a finite family of functions `β e`, `C¹` at the points of a compact set `K`, and a function
`g` with `D g = -∑_e D β_e` on `K` (such as the cutoff `1 - ∑_e β_e` complementary to a partition
by cutoffs `β e`), one constant `M` bounds `‖D β_e‖` for every `e` and `‖D g‖` on `K`. -/
theorem IsCompact.exists_forall_norm_fderiv_le {ι : Type*} [Fintype ι] {K : Set E}
    (hK : IsCompact K) {β : ι → E → F} (hβ : ∀ e, ∀ z ∈ K, ContDiffAt 𝕜 1 (β e) z) {g : E → F}
    (hg : ∀ z ∈ K, fderiv 𝕜 g z = -∑ e, fderiv 𝕜 (β e) z) :
    ∃ M, (∀ e, ∀ z ∈ K, ‖fderiv 𝕜 (β e) z‖ ≤ M) ∧ ∀ z ∈ K, ‖fderiv 𝕜 g z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦ ∑ e, ‖fderiv 𝕜 (β e) z‖) <|
    continuousOn_finsetSum _ fun e _ z hz ↦
      ((hβ e z hz).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  have hMs (z : E) (hz : z ∈ K) : ∑ e, ‖fderiv 𝕜 (β e) z‖ ≤ M :=
    (Real.le_norm_self _).trans (hM z hz)
  refine ⟨M, fun e z hz ↦ (Finset.single_le_sum (fun e' _ ↦ norm_nonneg (fderiv 𝕜 (β e') z))
    (Finset.mem_univ e)).trans (hMs z hz), fun z hz ↦ ?_⟩
  rw [hg z hz, norm_neg]
  exact (norm_sum_le _ _).trans (hMs z hz)

/-- A `C¹` map `f (t, y)` and its derivative in `y` are bounded on the `r`-neighbourhood
`{(t, y) | t ∈ K, ‖y - x t‖ ≤ r}` of the graph of a continuous map `x` over a compact set `K`. -/
theorem ContDiff.exists_forall_norm_fderiv_le_and_norm_le [ProperSpace F] {f : E × F → G}
    (hf : ContDiff 𝕜 1 f) {K : Set E} (hK : IsCompact K) {x : E → F} (hx : Continuous x) (r : ℝ) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ t ∈ K, ∀ y, ‖y - x t‖ ≤ r →
      ‖fderiv 𝕜 (fun y' ↦ f (t, y')) y‖ ≤ M ∧ ‖f (t, y)‖ ≤ B := by
  set S := (fun p : E × F ↦ (p.1, x p.1 + p.2)) '' (K ×ˢ Metric.closedBall 0 r)
  have hS : IsCompact S := (hK.prod (isCompact_closedBall 0 r)).image
    (continuous_fst.prodMk ((hx.comp continuous_fst).add continuous_snd))
  have hc : Continuous fun p : E × F ↦ ‖(fderiv 𝕜 f p).comp (ContinuousLinearMap.inr 𝕜 E F)‖ :=
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const).norm
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max M 0, max B 0, le_max_right _ _, le_max_right _ _, fun t ht y hy ↦ ?_⟩
  have hmem : (t, y) ∈ S := ⟨(t, y - x t), ⟨ht, by simpa using hy⟩, by simp⟩
  refine ⟨?_, (hB _ hmem).trans (le_max_left _ _)⟩
  -- The derivative in `y` is the derivative of `f` on the second factor.
  rw [TauCeti.fderiv_slice_right (hf.differentiable one_ne_zero (t, y))]
  exact (Real.le_norm_self _).trans ((hM _ hmem).trans (le_max_left _ _))

/-- On a compact subset `K` of an open set `s`, the derivatives of order at most `n` of a map that
is `C^n` on `s` are bounded by a single nonnegative constant. -/
theorem ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen {u : E → F} {s K : Set E} {n : ℕ}
    (hu : ContDiffOn 𝕜 n u s) (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ A, 0 ≤ A ∧ ∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDeriv 𝕜 i u z‖ ≤ A := by
  obtain ⟨A, hA⟩ := hu.exists_bound_iteratedFDerivWithin hs.uniqueDiffOn hK hKs
  refine ⟨max A 0, le_max_right _ _, fun i hi z hz ↦ ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs (hKs hz)]
  exact (hA i hi z hz).trans (le_max_left _ _)

section ClosureBounds

open Filter TopologicalSpace
open scoped Topology

/-- If a map is `C^j` on the closure of an open set, its order-`j` derivative on that
open set is locally bounded near each point of the closure. -/
theorem ContDiffOn.exists_eventually_norm_iteratedFDeriv_le_of_isOpen
    {g : E → F} {s : Set E} {j : ℕ} (hg : ContDiffOn 𝕜 j g (closure s))
    (hs : IsOpen s) {x : E} (hx : x ∈ closure s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ s → ‖iteratedFDeriv 𝕜 j g y‖ ≤ C := by
  obtain ⟨S, hS, p, hp⟩ := contDiffWithinAt_nat.1 (hg x hx)
  rw [insert_eq_of_mem hx] at hS
  have hxS := mem_of_mem_nhdsWithin hx hS
  obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.1 hS
  have hnorm : ContinuousWithinAt (fun y ↦ ‖p y j‖) S x :=
    (hp.cont j le_rfl x hxS).norm
  have hnear : {y | ‖p y j‖ < ‖p x j‖ + 1} ∈ 𝓝[S] x :=
    hnorm (gt_mem_nhds (lt_add_one _))
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1 hnear
  refine ⟨‖p x j‖ + 1, by positivity, ?_⟩
  filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with y hyU hyV hy
  have hsub : U ∩ s ⊆ S := fun z hz ↦ hUS ⟨hz.1, subset_closure hz.2⟩
  have hdiff := (hU.inter hs).uniqueDiffOn (𝕜 := 𝕜)
  have heq := (hp.mono hsub).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hdiff ⟨hyU, hy⟩
  have hgy : ContDiffAt 𝕜 j g y :=
    (hg.mono subset_closure).contDiffAt (hs.mem_nhds hy)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hdiff hgy ⟨hyU, hy⟩] at heq
  rw [← heq]
  exact (hVS ⟨hyV, hsub ⟨hyU, hy⟩⟩).le

/-- If a map is `C^j` on the compact closure of an open set, its order-`j` derivative
is bounded on the open set, without a unique-differentiability assumption on its closure. -/
theorem ContDiffOn.exists_bound_norm_iteratedFDeriv_of_isCompact_closure
    {g : E → F} {s : Set E} {j : ℕ} (hg : ContDiffOn 𝕜 j g (closure s))
    (hs : IsOpen s) (hsc : IsCompact (closure s)) :
    ∃ C : ℝ, ∀ y ∈ s, ‖iteratedFDeriv 𝕜 j g y‖ ≤ C := by
  classical
  choose C hC hnear using fun x : closure s ↦
    hg.exists_eventually_norm_iteratedFDeriv_le_of_isOpen hs x.property
  obtain ⟨t, ht⟩ := hsc.elim_nhds_subcover'
    (fun x hx ↦ {y | y ∈ s → ‖iteratedFDeriv 𝕜 j g y‖ ≤ C ⟨x, hx⟩})
    (fun x hx ↦ hnear ⟨x, hx⟩)
  refine ⟨∑ x ∈ t, C x, fun y hy ↦ ?_⟩
  obtain ⟨x, hxy⟩ := mem_iUnion.1 (ht (subset_closure hy))
  obtain ⟨hx, hxy⟩ := mem_iUnion.1 hxy
  exact (hxy hy).trans (Finset.single_le_sum (fun z _ ↦ hC z) hx)

end ClosureBounds

/-- On a compact set `K`, the iterated derivatives of order at most `n` of a `C^n` function of one
variable are bounded by a single constant. -/
theorem ContDiff.exists_norm_iteratedDeriv_le_of_isCompact {f : 𝕜 → F} {K : Set 𝕜} {n : ℕ}
    (hf : ContDiff 𝕜 n f) (hK : IsCompact K) :
    ∃ M : ℝ≥0, ∀ i ≤ n, ∀ x ∈ K, ‖iteratedDeriv i f x‖ ≤ M := by
  obtain ⟨A, -, hA⟩ :=
    hf.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ hK (subset_univ K)
  refine ⟨A.toNNReal, fun i hi x hx ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hA i hi x hx).trans (Real.le_coe_toNNReal A)

/-- The derivatives of order at most `n` of a compactly supported `C^n` map are bounded by a
single constant. Mathlib's `HasCompactSupport.exists_bound_iteratedFDeriv` assumes the map
smooth. -/
theorem HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff {f : E → F} {n : ℕ}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 n f) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ y, ‖iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := (hf'.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
      (hf.iteratedFDeriv 0)
    refine ⟨max C 0, le_max_right _ _, fun i hi y ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hC y).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨N, hN0, hN⟩ := ih (hf'.of_le (by exact_mod_cast n.le_succ))
    obtain ⟨C, hC⟩ := (hf'.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
      (hf.iteratedFDeriv (n + 1))
    refine ⟨max N C, hN0.trans (le_max_left _ _), fun i hi y ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact (hN i (by omega) y).trans (le_max_left _ _)
    · exact (hC y).trans (le_max_right _ _)

/-- A map `C¹` on an open set `s`, with compact support inside `s`, has bounded derivative
on `s`. -/
theorem ContDiffOn.exists_forall_norm_fderiv_le_of_hasCompactSupport {f : E → F} {s : Set E}
    (hf : ContDiffOn 𝕜 1 f s) (hs : IsOpen s) (hc : HasCompactSupport f) (hfs : tsupport f ⊆ s) :
    ∃ C, ∀ x ∈ s, ‖fderiv 𝕜 f x‖ ≤ C :=
  (hf.continuousOn_fderiv_of_isOpen hs le_rfl).exists_forall_norm_le_of_hasCompactSupport hs
    (hc.fderiv 𝕜) ((tsupport_fderiv_subset 𝕜).trans hfs)

/-- A `C¹` function `u` on `ℝ^ι` whose derivative has compact support has bounded squared gradient
`∑ᵢ (∂ᵢ u)²`. -/
theorem ContDiff.exists_forall_sum_fderiv_single_sq_le_of_hasCompactSupport_fderiv {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport (fderiv ℝ u)) :
    ∃ K, ∀ x, ∑ i, fderiv ℝ u x (Pi.single i 1) ^ 2 ≤ K := by
  obtain ⟨B, hB⟩ :=
    (hu.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport hcs.norm
  refine ⟨Fintype.card ι * B ^ 2, fun x ↦ ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ (?_ : _ ≤ B ^ 2)).trans_eq (by simp)
  rw [← sq_abs, ← Real.norm_eq_abs]
  refine pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ u x).le_opNorm _).trans ?_) 2
  rw [Pi.norm_single, norm_one, mul_one]
  exact hB ⟨x, rfl⟩

/-- On some ball around a point `x` at which `f` is `C^n`, the derivatives of order at most `n`
of `f` are bounded by a single constant. -/
theorem ContDiffAt.exists_ball_bound_iteratedFDeriv {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f x) :
    ∃ r > 0, ∃ A, ∀ i ≤ n, ∀ y ∈ Metric.ball x r, ‖iteratedFDeriv 𝕜 i f y‖ ≤ A := by
  have hev : ∀ᶠ y in nhds x, ∀ i ∈ Finset.range (n + 1),
      ‖iteratedFDeriv 𝕜 i f y‖ < ‖iteratedFDeriv 𝕜 i f x‖ + 1 :=
    (Filter.eventually_all_finset _).mpr fun i hi ↦ ((hf.continuousAt_iteratedFDeriv
      (by exact_mod_cast Finset.mem_range_succ_iff.mp hi)).norm).eventually
        (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r, hr0, ∑ i ∈ Finset.range (n + 1), (‖iteratedFDeriv 𝕜 i f x‖ + 1),
    fun i hi y hy ↦ ?_⟩
  have hi' := Finset.mem_range_succ_iff.mpr hi
  exact (hr y hy i hi').le.trans (Finset.single_le_sum
    (f := fun i ↦ ‖iteratedFDeriv 𝕜 i f x‖ + 1) (fun _ _ ↦ by positivity) hi')

/-- Near a point at which a map is `C²`, it is `C¹` and its derivative is Lipschitz. -/
theorem ContDiffAt.exists_lipschitzOnWith_fderiv {𝕂 : Type*} [RCLike 𝕂] {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [NormedAddCommGroup F'] [NormedSpace 𝕂 F']
    {f : E' → F'} {x : E'} (hf : ContDiffAt 𝕂 2 f x) :
    ∃ L : NNReal, ∃ t ∈ nhds x, LipschitzOnWith L (fderiv 𝕂 f) t ∧ ∀ z ∈ t, ContDiffAt 𝕂 1 f z := by
  obtain ⟨L, t, ht, hL⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have h1 := (hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  exact ⟨L, t ∩ {z | ContDiffAt 𝕂 1 f z}, Filter.inter_mem ht h1, hL.mono inter_subset_left,
    fun z hz ↦ hz.2⟩

/-- On a compact set `K`, the order-`n` derivative of `z ↦ L z (φ (τ z))` is bounded by a constant
multiple of any common bound `δ` for the derivatives of `φ` of order at most `n` along `τ '' K`.
The constant depends on `L`, `τ`, `K` and `n` but not on `φ`. -/
theorem ContDiffOn.exists_norm_iteratedFDerivWithin_clm_apply_comp_le {L : E → G →L[𝕜] H}
    {τ : E → F} {s : Set E} {t : Set F} {K : Set E} {n : ℕ} (hL : ContDiffOn 𝕜 n L s)
    (hτ : ContDiffOn 𝕜 n τ s) (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t)
    (hst : MapsTo τ s t) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ C, ∀ φ : F → G, ContDiffOn 𝕜 n φ t → ∀ δ : ℝ,
      (∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDerivWithin 𝕜 i φ t (τ z)‖ ≤ δ) →
      ∀ z ∈ K, ‖iteratedFDerivWithin 𝕜 n (fun y ↦ L y (φ (τ y))) s z‖ ≤ C * δ := by
  obtain ⟨A, hA⟩ := hL.exists_bound_iteratedFDerivWithin hs hK hKs
  obtain ⟨D₀, hD₀⟩ := hτ.exists_bound_iteratedFDerivWithin hs hK hKs
  set D := max 1 D₀
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * ((n - i).factorial * D ^ (n - i)),
    fun φ hφ δ hδ z hz ↦ ?_⟩
  have hφτ : ContDiffOn 𝕜 n (φ ∘ τ) s := hφ.comp hτ hst
  refine (norm_iteratedFDerivWithin_clm_apply hL hφτ hs (hKs hz) le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi : i ≤ n := Finset.mem_range_succ_iff.mp hi
  -- Faà di Bruno bound for the composite `φ ∘ τ`, using `D ≥ 1` to absorb the powers.
  have hcomp : ‖iteratedFDerivWithin 𝕜 (n - i) (φ ∘ τ) s z‖ ≤
      (n - i).factorial * δ * D ^ (n - i) :=
    norm_iteratedFDerivWithin_comp_le hφ hτ (by exact_mod_cast Nat.sub_le n i) ht hs hst (hKs hz)
      (fun j hj ↦ hδ j (hj.trans (Nat.sub_le n i)) z hz)
      fun j hj hjn ↦ (hD₀ j (hjn.trans (Nat.sub_le n i)) z hz).trans
        ((le_max_right 1 D₀).trans (le_self_pow₀ (le_max_left 1 D₀) (by omega)))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le n) z hz)
  calc (n.choose i : ℝ) * ‖iteratedFDerivWithin 𝕜 i L s z‖ *
        ‖iteratedFDerivWithin 𝕜 (n - i) (φ ∘ τ) s z‖
      ≤ (n.choose i : ℝ) * A * ((n - i).factorial * δ * D ^ (n - i)) := by
        gcongr
        exact hA i hi z hz
    _ = (n.choose i : ℝ) * A * ((n - i).factorial * D ^ (n - i)) * δ := by ring

/-- If the derivatives of order at most `n` of a family `φ i` tend to zero uniformly along `τ` on a
compact set `K`, then so does the order-`n` derivative of `z ↦ L z (φ i (τ z))`. -/
theorem ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_clm_apply_comp {ι : Type*}
    {l : Filter ι} {L : E → G →L[𝕜] H} {τ : E → F} {s : Set E} {t : Set F} {K : Set E} {n : ℕ}
    (hL : ContDiffOn 𝕜 n L s) (hτ : ContDiffOn 𝕜 n τ s) (hs : UniqueDiffOn 𝕜 s)
    (ht : UniqueDiffOn 𝕜 t) (hst : MapsTo τ s t) (hK : IsCompact K) (hKs : K ⊆ s)
    {φ : ι → F → G} (hφ : ∀ᶠ i in l, ContDiffOn 𝕜 n (φ i) t)
    (hφ₀ : ∀ j ≤ n, TendstoUniformlyOn (fun i z ↦ iteratedFDerivWithin 𝕜 j (φ i) t (τ z))
      (fun _ ↦ 0) l K) :
    TendstoUniformlyOn (fun i z ↦ iteratedFDerivWithin 𝕜 n (fun y ↦ L y (φ i (τ y))) s z)
      (fun _ ↦ 0) l K := by
  obtain ⟨C, hC⟩ := hL.exists_norm_iteratedFDerivWithin_clm_apply_comp_le hτ hs ht hst hK hKs
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε / (|C| + 1) := by positivity
  have hev : ∀ᶠ i in l, ∀ j ∈ Finset.range (n + 1), ∀ z ∈ K,
      dist 0 (iteratedFDerivWithin 𝕜 j (φ i) t (τ z)) < ε / (|C| + 1) :=
    (Filter.eventually_all_finset _).mpr fun j hj ↦
      Metric.tendstoUniformlyOn_iff.mp (hφ₀ j (Finset.mem_range_succ_iff.mp hj)) _ hδ
  filter_upwards [hφ, hev] with i hφi hi z hz
  rw [dist_zero_left]
  calc _ ≤ C * (ε / (|C| + 1)) := hC (φ i) hφi _ (fun j hj z hz ↦ by
        simpa only [dist_zero_left] using (hi j (Finset.mem_range_succ_iff.mpr hj) z hz).le) z hz
    _ ≤ |C| * (ε / (|C| + 1)) := by gcongr; exact le_abs_self C
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

/-- If the derivatives within `s` of order at most `n` of a family `φ i` tend to zero uniformly on
a compact set `K ⊆ s`, then so does the order-`n` derivative of `c • φ i` for a fixed scalar
function `c` that is `C^n` on `s`. -/
theorem ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul {ι : Type*} {l : Filter ι}
    {c : E → 𝕜} {s K : Set E} {n : ℕ} (hc : ContDiffOn 𝕜 n c s) (hs : UniqueDiffOn 𝕜 s)
    (hK : IsCompact K) (hKs : K ⊆ s) {φ : ι → E → F} (hφ : ∀ᶠ i in l, ContDiffOn 𝕜 n (φ i) s)
    (hφ₀ : ∀ j ≤ n, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 j (φ i) s)
      (fun _ ↦ 0) l K) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 n (fun y ↦ c y • φ i y) s)
      (fun _ ↦ 0) l K :=
  -- `c y • φ i y` is `L y (φ i (id y))` for `L y = c y • id`.
  (hc.smul (contDiffOn_const (c := ContinuousLinearMap.id 𝕜 F)))
    |>.tendstoUniformlyOn_iteratedFDerivWithin_clm_apply_comp contDiffOn_id hs hs (mapsTo_id _) hK
      hKs hφ hφ₀

/-- If the derivatives within `s` of order `j` of a family `f i` converge uniformly on `K ⊆ s` to
those of `f₀`, then those of `f i - f₀` tend to zero uniformly on `K`. -/
theorem TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero {ι : Type*} {l : Filter ι}
    {f : ι → E → F} {f₀ : E → F} {s K : Set E} {j : ℕ} (hs : UniqueDiffOn 𝕜 s) (hKs : K ⊆ s)
    (hf : ∀ᶠ i in l, ∀ x ∈ K, ContDiffWithinAt 𝕜 j (f i) s x)
    (hf₀ : ∀ x ∈ K, ContDiffWithinAt 𝕜 j f₀ s x)
    (hconv : TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 j (f i) s)
      (iteratedFDerivWithin 𝕜 j f₀ s) l K) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 j (f i - f₀) s) (fun _ ↦ 0) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with i hfi hi x hx
  rw [dist_zero_left, iteratedFDerivWithin_sub_apply (hfi x hx) (hf₀ x hx) hs (hKs hx),
    ← dist_eq_norm, dist_comm]
  exact hi x hx

/-- The open-set form of `TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero`: on an open
set `s`, convergence of the ordinary derivatives of order `j` of `f i` to those of `f₀` on `K ⊆ s`
gives convergence to zero of the derivatives within `s` of `f i - f₀`. -/
theorem TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero_of_isOpen {ι : Type*}
    {l : Filter ι} {f : ι → E → F} {f₀ : E → F} {s K : Set E} {j : ℕ} (hs : IsOpen s)
    (hKs : K ⊆ s) (hf : ∀ᶠ i in l, ContDiffOn 𝕜 j (f i) s) (hf₀ : ContDiffOn 𝕜 j f₀ s)
    (hconv : TendstoUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 j (f i)) (iteratedFDeriv 𝕜 j f₀) l K) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 j (f i - f₀) s) (fun _ ↦ 0) l K :=
  TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero hs.uniqueDiffOn hKs
    (hf.mono fun _ hi x hx ↦ hi x (hKs hx)) (fun x hx ↦ hf₀ x (hKs hx))
    ((hconv.congr (.of_forall fun _ _ hx ↦
      (iteratedFDerivWithin_of_isOpen j hs (hKs hx)).symm)).congr_right fun _ hx ↦
        (iteratedFDerivWithin_of_isOpen j hs (hKs hx)).symm)

/-- The localized form of `ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul`. Let `s` be a
closed set with unique derivatives and let the cutoff `c` be `C^n` on an open set `U` and supported
in a compact set `K ⊆ U`. If the derivatives within `s` of order at most `n` of a family `φ i`, each
`C^n` on `s ∩ U`, tend to zero uniformly on `s ∩ K`, then the order-`n` derivative within `s` of
`c • φ i` tends to zero uniformly on all of `s`. -/
theorem ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul_of_tsupport_subset {ι : Type*}
    {l : Filter ι} {c : E → 𝕜} {s U K : Set E} {n : ℕ} (hc : ContDiffOn 𝕜 n c U)
    (hs : UniqueDiffOn 𝕜 s) (hs' : IsClosed s) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hcK : tsupport c ⊆ K) {φ : ι → E → F} (hφ : ∀ᶠ i in l, ContDiffOn 𝕜 n (φ i) (s ∩ U))
    (hφ₀ : ∀ j ≤ n, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 j (φ i) s)
      (fun _ ↦ 0) l (s ∩ K)) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin 𝕜 n (fun y ↦ c y • φ i y) s)
      (fun _ ↦ 0) l s := by
  have hcomp := (hc.mono inter_subset_right).tendstoUniformlyOn_iteratedFDerivWithin_smul
    (hs.inter hU) (hK.inter_left hs') (inter_subset_inter_right _ hKU) hφ fun j hj ↦
      (hφ₀ j hj).congr
        (.of_forall fun i x hx ↦ (iteratedFDerivWithin_inter_open hU (hKU hx.2)).symm)
  rw [Metric.tendstoUniformlyOn_iff] at hcomp ⊢
  intro ε hε
  filter_upwards [hcomp ε hε] with i hi x hx
  by_cases h : x ∈ K
  · rw [← iteratedFDerivWithin_inter_open hU (hKU h)]
    exact hi x ⟨hx, h⟩
  · rw [TauCeti.iteratedFDerivWithin_of_notMem_tsupport
      fun hx' ↦ h (hcK (tsupport_smul_subset_left _ _ hx'))]
    simpa using hε

/-- A `C^k` function on `E × F` satisfies, for `x` in a compact set and `ξ` in a ball, the
estimate `‖D^k f(x, ξ)‖ ≤ C (1 + ‖ξ‖ ^ 2) ^ (r / 2)` for every real `r`: the derivative is bounded
there, and the weight is bounded below. -/
theorem ContDiff.exists_norm_iteratedFDeriv_le_one_add_norm_sq_rpow_of_norm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    {f : E × F → G} (hf : ContDiff ℝ k f) {K : Set E} (hK : IsCompact K) (R r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ : F, ‖ξ‖ ≤ R →
      ‖iteratedFDeriv ℝ k f (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : F) R)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv le_rfl).continuousOn
  obtain ⟨C', hC'0, hC'⟩ := Real.exists_le_mul_one_add_sq_rpow_of_abs_le C R r
  exact ⟨C', hC'0, fun x hx ξ hξ ↦ (hC (x, ξ) ⟨hx, by simpa using hξ⟩).trans
    (hC' ‖ξ‖ ((abs_norm ξ).trans_le hξ))⟩

/-- On a ball, a continuous function is bounded by every power of the Japanese bracket:
`‖f ξ‖ ≤ C (1 + ‖ξ‖ ^ 2) ^ (r / 2)` for `‖ξ‖ ≤ R`. -/
theorem Continuous.exists_norm_le_one_add_norm_sq_rpow_of_norm_le {E F : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f)
    (R r : ℝ) : ∃ C, 0 ≤ C ∧ ∀ ξ, ‖ξ‖ ≤ R → ‖f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C, hC0, hC⟩ := Real.exists_le_mul_one_add_sq_rpow_of_abs_le M R r
  exact ⟨C, hC0, fun ξ hξ ↦ (hM ξ (mem_closedBall_zero_iff.2 hξ)).trans
    (hC ‖ξ‖ ((abs_norm ξ).trans_le hξ))⟩

/-- A `C^n` map which agrees outside a ball with a map whose order-`n` derivative is bounded
there has a bounded order-`n` derivative: on the closed ball the derivative is continuous, and
outside it the two derivatives coincide. -/
theorem ContDiff.exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm [ProperSpace E] {n : ℕ}
    {f g : E → F} (hf : ContDiff 𝕜 n f) {R C : ℝ} (hfg : ∀ x, R < ‖x‖ → f x = g x)
    (hg : ∀ x, R < ‖x‖ → ‖iteratedFDeriv 𝕜 n g x‖ ≤ C) :
    ∃ C', ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C' := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv le_rfl).continuousOn
  refine ⟨max C₀ C, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hC₀ x (mem_closedBall_zero_iff.2 hx)).trans (le_max_left _ _)
  rw [not_le] at hx
  have hfg' : f =ᶠ[nhds x] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hfg y hy
  rw [(hfg'.iteratedFDeriv 𝕜 n).eq_of_nhds]
  exact (hg x hx).trans (le_max_right _ _)

/-- A `C^i` map, `1 ≤ i`, which agrees outside a compact set with an affine map `x ↦ b + L x` has
a bounded derivative of order `i`: outside a ball containing the compact set, its order-`i`
derivative is that of the affine map, which is bounded by `‖L‖`. -/
theorem ContDiff.exists_bound_iteratedFDeriv_of_eqOn_compl [ProperSpace E] {f : E → F} {i : ℕ}
    (hf : ContDiff 𝕜 i f) (hi : 1 ≤ i) {K : Set E} (hK : IsCompact K) {b : F} {L : E →L[𝕜] F}
    (hfK : EqOn f (fun x ↦ b + L x) Kᶜ) :
    ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine hf.exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm (R := R) (C := ‖L‖)
    (fun x hx ↦ hfK fun hxK ↦ hx.not_ge (mem_closedBall_zero_iff.1 (hR hxK))) fun x _ ↦ ?_
  -- The derivatives of positive order of the affine map are those of the constant `L`.
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hfd : fderiv 𝕜 (fun x ↦ b + L x) = fun _ ↦ L := by
    ext1 y
    exact ((L.hasFDerivAt (x := y)).const_add b).fderiv
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  rcases j with _ | j
  · simp
  · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

/-- The order-`n` derivative of a `C^n` map vanishing outside a ball is bounded by every power of
the Japanese bracket: `‖D^n f(x)‖ ≤ C (1 + ‖x‖ ^ 2) ^ (r / 2)`. -/
theorem ContDiff.exists_norm_iteratedFDeriv_le_one_add_norm_sq_rpow_of_eq_zero_of_lt_norm
    [ProperSpace E] {n : ℕ} {f : E → F} (hf : ContDiff 𝕜 n f) {R : ℝ}
    (hf0 : ∀ x, R < ‖x‖ → f x = 0) (r : ℝ) :
    ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (r / 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    (hf.continuous_iteratedFDeriv le_rfl).exists_norm_le_one_add_norm_sq_rpow_of_norm_le R r
  refine ⟨C, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · exact hC x hx
  -- Outside the ball, `x` lies outside the topological support of `f`.
  have hsupp : tsupport f ⊆ Metric.closedBall 0 R :=
    closure_minimal (fun y hy ↦ mem_closedBall_zero_iff.2 (not_lt.1 (mt (hf0 y) hy)))
      Metric.isClosed_closedBall
  rw [image_eq_zero_of_notMem_tsupport fun h ↦
      hx.not_ge (mem_closedBall_zero_iff.1 (hsupp (tsupport_iteratedFDeriv_subset n h))),
    norm_zero]
  positivity

/-- Composing on the left with a continuous linear map `L` preserves a bound
`‖D^k g x‖ ≤ C w x` on the `k`-th derivative of a `C^k` map `g` by a multiple of a weight `w`. -/
theorem ContinuousLinearMap.exists_norm_iteratedFDeriv_comp_left_le (L : F →L[𝕜] G) {g : E → F}
    {k : ℕ} (hg : ContDiff 𝕜 k g) {w : E → ℝ}
    (hgk : ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 k g x‖ ≤ C * w x) :
    ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 k (fun x ↦ L (g x)) x‖ ≤ C * w x := by
  obtain ⟨C, hC⟩ := hgk
  refine ⟨‖L‖ * C, fun x ↦ ?_⟩
  calc ‖iteratedFDeriv 𝕜 k (fun x ↦ L (g x)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv 𝕜 k g x‖ :=
        L.norm_iteratedFDeriv_comp_left hg.contDiffAt le_rfl
    _ ≤ ‖L‖ * (C * w x) := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L)
    _ = ‖L‖ * C * w x := (mul_assoc _ _ _).symm

/-- **Leibniz bound at a point.** If the derivatives of order at most `N` of `f` and `g` at `x`
are bounded by `C` and `D`, those of `y ↦ B (f y) (g y)` at `x` of order `p ≤ N` are bounded by
`2 ^ p * (C * D)`, for a bilinear map `B` of norm at most one. -/
theorem ContinuousLinearMap.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
    (B : F →L[𝕜] G →L[𝕜] H) (hB : ‖B‖ ≤ 1) {N : ℕ} {f : E → F} {g : E → G}
    (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) {x : E} {C D : ℝ}
    (hfC : ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p f x‖ ≤ C)
    (hgD : ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p g x‖ ≤ D) {p : ℕ} (hp : p ≤ N) :
    ‖iteratedFDeriv 𝕜 p (fun y ↦ B (f y) (g y)) x‖ ≤ 2 ^ p * (C * D) := by
  refine (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x (by exact_mod_cast hp)
    hB).trans ?_
  calc ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i f x‖ *
        ‖iteratedFDeriv 𝕜 (p - i) g x‖
      ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * C * D := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hC : 0 ≤ C := (norm_nonneg _).trans (hfC 0 (Nat.zero_le _))
        gcongr
        exacts [hfC i (hi.trans hp), hgD (p - i) ((Nat.sub_le p i).trans hp)]
    _ = 2 ^ p * (C * D) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        push_cast [← Nat.cast_sum, Nat.sum_range_choose]
        ring

/-- **Leibniz bound for a product at a point.** If the derivatives of order at most `N` of `f` and
`g` at `x` are bounded by `C` and `D`, those of `f * g` at `x` of order at most `N` are bounded by
`2 ^ N * (C * D)`. -/
theorem ContDiff.norm_iteratedFDeriv_mul_le_two_pow {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {N : ℕ} {f g : E → A} (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) {x : E} {C D : ℝ}
    (hfC : ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p f x‖ ≤ C)
    (hgD : ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p g x‖ ≤ D) :
    ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p (f * g) x‖ ≤ 2 ^ N * (C * D) := by
  intro p hp
  have hC : 0 ≤ C := (norm_nonneg _).trans (hfC 0 (Nat.zero_le _))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hgD 0 (Nat.zero_le _))
  refine ((ContinuousLinearMap.mul 𝕜 A).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
    (ContinuousLinearMap.opNorm_mul_le _ _) hf hg hfC hgD hp).trans ?_
  gcongr
  exact one_le_two

/-- **Leibniz bound for a power at a point.** If the derivatives of order at most `N` of `f` at
`x` are bounded by `C`, those of `f ^ j` at `x` of order at most `N` are bounded by
`(2 ^ N * C) ^ j`, provided `‖1‖ ≤ 1`. -/
theorem ContDiff.norm_iteratedFDeriv_pow_le_two_pow {A : Type*} [NormedRing A]
    [NormedAlgebra 𝕜 A] (h1 : ‖(1 : A)‖ ≤ 1) {N : ℕ} {f : E → A} (hf : ContDiff 𝕜 N f) {x : E}
    {C : ℝ} (hfC : ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p f x‖ ≤ C) (j : ℕ) :
    ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p (f ^ j) x‖ ≤ (2 ^ N * C) ^ j := by
  induction j with
  | zero =>
    intro p _
    rw [pow_zero, pow_zero]
    exact (TauCeti.norm_iteratedFDeriv_const_le p 1 x).trans h1
  | succ j ih =>
    intro p hp
    have hfj : ContDiff 𝕜 N (f ^ j) := hf.pow j
    rw [pow_succ, pow_succ]
    exact (hfj.norm_iteratedFDeriv_mul_le_two_pow hf ih hfC p hp).trans_eq (by ring)

/-- **Leibniz bound for `f ^ 2 - f` at a point.** If the derivatives of order at most `N` of `f`
at `x` are bounded by `C`, those of `y ↦ f y ^ 2 - f y` at `x` of order at most `N` are bounded by
`2 ^ N * (C * C) + C`. -/
theorem ContDiff.norm_iteratedFDeriv_sq_sub_self_le_two_pow {A : Type*} [NormedRing A]
    [NormedAlgebra 𝕜 A] {N : ℕ} {f : E → A} (hf : ContDiff 𝕜 N f) {x : E} {C : ℝ}
    (hfC : ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p f x‖ ≤ C) :
    ∀ p ≤ N, ‖iteratedFDeriv 𝕜 p (fun y ↦ f y ^ 2 - f y) x‖ ≤ 2 ^ N * (C * C) + C := by
  intro p hp
  have hp' : (p : WithTop ℕ∞) ≤ N := by exact_mod_cast hp
  simp_rw [sq]
  rw [fun_iteratedFDeriv_sub_apply ((hf.mul hf).of_le hp').contDiffAt (hf.of_le hp').contDiffAt]
  exact (norm_sub_le _ _).trans
    (add_le_add (hf.norm_iteratedFDeriv_mul_le_two_pow hf hfC hfC p hp) (hfC p hp))

/-- Rescaling the variable by `c` with `1 ≤ ‖c‖` multiplies uniform bounds for the derivatives
of order at most `N` by at most `‖c‖ ^ N`. -/
theorem ContDiff.norm_iteratedFDeriv_comp_const_smul_le {N : ℕ} {f : E → F}
    (hf : ContDiff 𝕜 N f) {C : ℝ} (hC : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 p f x‖ ≤ C) {c : 𝕜}
    (hc : 1 ≤ ‖c‖) {p : ℕ} (hp : p ≤ N) (x : E) :
    ‖iteratedFDeriv 𝕜 p (fun y ↦ f (c • y)) x‖ ≤ ‖c‖ ^ N * C := by
  rw [iteratedFDeriv_comp_const_smul c (hf.of_le (by exact_mod_cast hp)), norm_smul, norm_pow]
  exact mul_le_mul (pow_le_pow_right₀ hc hp) (hC p hp _) (norm_nonneg _) (by positivity)

/-- **Derivatives of a difference of rescalings.** If the `k`-th derivative of a `C^k` map `f` is
bounded by `M`, then that of `y ↦ f (a • y) - f (b • y)` is bounded by
`(‖a‖ ^ k + ‖b‖ ^ k) * M`. -/
theorem ContDiff.norm_iteratedFDeriv_comp_const_smul_sub_comp_const_smul_le {f : E → F} {k : ℕ}
    {M : ℝ} (hf : ContDiff 𝕜 k f) (hM : ∀ x, ‖iteratedFDeriv 𝕜 k f x‖ ≤ M) (a b : 𝕜) (x : E) :
    ‖iteratedFDeriv 𝕜 k (fun y ↦ f (a • y) - f (b • y)) x‖ ≤ (‖a‖ ^ k + ‖b‖ ^ k) * M := by
  have hsmooth (c : 𝕜) : ContDiff 𝕜 k fun y ↦ f (c • y) := hf.comp (contDiff_const_smul c)
  have hterm (c : 𝕜) : ‖iteratedFDeriv 𝕜 k (fun y ↦ f (c • y)) x‖ ≤ ‖c‖ ^ k * M := by
    rw [iteratedFDeriv_comp_const_smul c hf, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  rw [fun_iteratedFDeriv_sub_apply (hsmooth a).contDiffAt (hsmooth b).contDiffAt, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hterm a) (hterm b))

/-- The order-`k` derivative of `y ↦ f y • v` at `x`, for a scalar-valued `f` that is `C^k` at `x`
and a fixed vector `v`, is at most that of `f` times `‖v‖`. -/
theorem ContDiffAt.norm_iteratedFDeriv_smul_const_le {A : Type*} [NormedRing A]
    [NormedAlgebra 𝕜 A] [Module A F] [IsBoundedSMul A F] [IsScalarTower 𝕜 A F] {f : E → A} {k : ℕ}
    {x : E} (hf : ContDiffAt 𝕜 k f x) (v : F) :
    ‖iteratedFDeriv 𝕜 k (fun y ↦ f y • v) x‖ ≤ ‖iteratedFDeriv 𝕜 k f x‖ * ‖v‖ := by
  rw [iteratedFDeriv_smul_const_apply hf, mul_comm]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z ↦ ?_
  simpa [mul_comm] using norm_smul_le z v

/-- On a set of unique differentiability, multiplying a scalar function by a fixed vector
scales the norm of its order-`k` derivative within the set by the norm of the vector. -/
theorem ContDiffWithinAt.norm_iteratedFDerivWithin_smul_const {f : E → 𝕜} {k : ℕ}
    {s : Set E} {x : E} (hf : ContDiffWithinAt 𝕜 k f s x) (hs : UniqueDiffOn 𝕜 s)
    (hx : x ∈ s) (v : F) :
    ‖iteratedFDerivWithin 𝕜 k (fun y ↦ f y • v) s x‖ =
      ‖iteratedFDerivWithin 𝕜 k f s x‖ * ‖v‖ := by
  rw [iteratedFDerivWithin_smul_const_apply hf hs hx,
    ← ContinuousMultilinearMap.norm_smulRight]
  -- `ContinuousMultilinearMap.smulRight` is this composition by definition.
  rfl

/-- The order-`k` derivative of `y ↦ f y • v` at `x`, for a `𝕜`-valued `f` that is `C^k` at `x`
and a fixed vector `v`, has norm that of `f` times `‖v‖`. -/
theorem ContDiffAt.norm_iteratedFDeriv_smul_const {f : E → 𝕜} {k : ℕ} {x : E}
    (hf : ContDiffAt 𝕜 k f x) (v : F) :
    ‖iteratedFDeriv 𝕜 k (fun y ↦ f y • v) x‖ = ‖iteratedFDeriv 𝕜 k f x‖ * ‖v‖ := by
  simpa only [iteratedFDerivWithin_univ] using
    hf.contDiffWithinAt.norm_iteratedFDerivWithin_smul_const uniqueDiffOn_univ (mem_univ x) v

open Asymptotics in
/-- **Asymptotic bounds on the derivatives of a bilinear expression.** Along any filter, if the
derivatives of order at most `n` of `f` and `g` are `O(ρ₁)` and `O(ρ₂)`, then the order-`n`
derivative of `y ↦ B (f y) (g y)` is `O(ρ₁ ρ₂)`. This is the case of global smoothness and
index-independent bounds of `ContinuousLinearMap.isBigO_iteratedFDeriv_of_bilinear_of_contDiffAt`.
-/
theorem ContinuousLinearMap.isBigO_iteratedFDeriv_of_bilinear {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] (B : E →L[𝕜] F →L[𝕜] G) {f : D → E} {g : D → F} {N : WithTop ℕ∞}
    (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) {n : ℕ} (hn : n ≤ N) {l : Filter D}
    {ρ₁ ρ₂ : D → ℝ} (hfn : ∀ i ≤ n, iteratedFDeriv 𝕜 i f =O[l] ρ₁)
    (hgn : ∀ i ≤ n, iteratedFDeriv 𝕜 i g =O[l] ρ₂) :
    iteratedFDeriv 𝕜 n (fun y ↦ B (f y) (g y)) =O[l] fun y ↦ ρ₁ y * ρ₂ y :=
  B.isBigO_iteratedFDeriv_of_bilinear_of_contDiffAt (ρ₁ := fun _ ↦ ρ₁) (ρ₂ := fun _ ↦ ρ₂)
    (.of_forall fun _ ↦ hf.contDiffAt) (.of_forall fun _ ↦ hg.contDiffAt) hn hfn hgn
    fun _ _ ↦ isBigO_refl _ _

open Asymptotics in
/-- The case `(c, v) ↦ c.smulRight v` of `ContinuousLinearMap.isBigO_iteratedFDeriv_of_bilinear`:
along any filter, if the derivatives of order at most `n` of `f` and `g` are `O(ρ₁)` and `O(ρ₂)`,
then the order-`n` derivative of `y ↦ (f y).smulRight (g y)` is `O(ρ₁ ρ₂)`. -/
theorem ContDiff.isBigO_iteratedFDeriv_smulRight {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] {f : D → E →L[𝕜] 𝕜} {g : D → G} {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f)
    (hg : ContDiff 𝕜 N g) {n : ℕ} (hn : n ≤ N) {l : Filter D} {ρ₁ ρ₂ : D → ℝ}
    (hfn : ∀ i ≤ n, iteratedFDeriv 𝕜 i f =O[l] ρ₁)
    (hgn : ∀ i ≤ n, iteratedFDeriv 𝕜 i g =O[l] ρ₂) :
    iteratedFDeriv 𝕜 n (fun y ↦ (f y).smulRight (g y)) =O[l] fun y ↦ ρ₁ y * ρ₂ y := by
  simpa using (StrongDual.smulRightL 𝕜 E G).isBigO_iteratedFDeriv_of_bilinear hf hg hn
    hfn hgn

open Asymptotics in
/-- **Asymptotic bounds on the derivatives of `L ∘ f`.** Along any filter, if the derivative of
order `n` of a `Cⁿ` map `f` is `O(ρ)`, then so is that of `y ↦ L (f y)` for a continuous linear
map `L`, by `ContinuousLinearMap.norm_iteratedFDeriv_comp_left`. -/
theorem ContinuousLinearMap.isBigO_iteratedFDeriv_comp_left {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] (L : E →L[𝕜] F) {f : D → E} {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f) {n : ℕ}
    (hn : n ≤ N) {l : Filter D} {R : Type*} [Norm R] {ρ : D → R}
    (hfn : iteratedFDeriv 𝕜 n f =O[l] ρ) :
    iteratedFDeriv 𝕜 n (fun y ↦ L (f y)) =O[l] ρ :=
  (IsBigO.of_bound ‖L‖ (Filter.Eventually.of_forall fun _ ↦
    L.norm_iteratedFDeriv_comp_left hf.contDiffAt hn)).trans hfn

open Asymptotics in
/-- **Asymptotic bounds on the derivatives of `y ↦ f y • v`.** Along any filter, if the derivative
of order `n` of a `𝕜`-valued `Cⁿ` map `f` is `O(ρ)`, then so is that of `y ↦ f y • v` for a fixed
vector `v`: this is `ContinuousLinearMap.isBigO_iteratedFDeriv_comp_left` for
`ContinuousLinearMap.toSpanSingleton 𝕜 v`. -/
theorem ContDiff.isBigO_iteratedFDeriv_smul_const {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] {f : D → 𝕜} {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f) {n : ℕ} (hn : n ≤ N)
    {l : Filter D} {R : Type*} [Norm R] {ρ : D → R} (hfn : iteratedFDeriv 𝕜 n f =O[l] ρ)
    (v : E) : iteratedFDeriv 𝕜 n (fun y ↦ f y • v) =O[l] ρ := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    (ContinuousLinearMap.toSpanSingleton 𝕜 v).isBigO_iteratedFDeriv_comp_left hf hn hfn

open Asymptotics in
/-- **Asymptotic bounds on the derivatives of a sum.** Along any filter, if the order-`n`
derivatives of `Cⁿ` maps `f` and `g` are `O(ρ)`, then so is that of `y ↦ f y + g y`. -/
theorem ContDiff.isBigO_iteratedFDeriv_add {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    {f g : D → E} {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) {n : ℕ}
    (hn : n ≤ N) {l : Filter D} {ρ : D → ℝ} (hfn : iteratedFDeriv 𝕜 n f =O[l] ρ)
    (hgn : iteratedFDeriv 𝕜 n g =O[l] ρ) :
    iteratedFDeriv 𝕜 n (fun y ↦ f y + g y) =O[l] ρ := by
  refine (isBigO_of_le _ fun y ↦ (le_of_eq ?_)).trans (hfn.add hgn)
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le hn) (hg.contDiffAt.of_le hn)]

open Asymptotics in
/-- **Asymptotic bounds on the derivatives of a difference.** Along any filter, if the order-`n`
derivatives of `Cⁿ` maps `f` and `g` are `O(ρ)`, then so is that of `y ↦ f y - g y`. -/
theorem ContDiff.isBigO_iteratedFDeriv_sub {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    {f g : D → E} {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) {n : ℕ}
    (hn : n ≤ N) {l : Filter D} {ρ : D → ℝ} (hfn : iteratedFDeriv 𝕜 n f =O[l] ρ)
    (hgn : iteratedFDeriv 𝕜 n g =O[l] ρ) :
    iteratedFDeriv 𝕜 n (fun y ↦ f y - g y) =O[l] ρ := by
  refine (isBigO_of_le _ fun y ↦ (le_of_eq ?_)).trans (hfn.sub hgn)
  rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le hn) (hg.contDiffAt.of_le hn)]

open Asymptotics in
/-- **Asymptotic bounds on the derivatives of a product.** The case of multiplication in a normed
algebra of `ContinuousLinearMap.isBigO_iteratedFDeriv_of_bilinear`: along any filter, if the
derivatives of order at most `n` of `f` and `g` are `O(ρ₁)` and `O(ρ₂)`, then the order-`n`
derivative of `y ↦ f y * g y` is `O(ρ₁ ρ₂)`. -/
theorem ContDiff.isBigO_iteratedFDeriv_mul {D A : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedRing A] [NormedAlgebra 𝕜 A] {f g : D → A} {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f)
    (hg : ContDiff 𝕜 N g) {n : ℕ} (hn : n ≤ N) {l : Filter D} {ρ₁ ρ₂ : D → ℝ}
    (hfn : ∀ i ≤ n, iteratedFDeriv 𝕜 i f =O[l] ρ₁)
    (hgn : ∀ i ≤ n, iteratedFDeriv 𝕜 i g =O[l] ρ₂) :
    iteratedFDeriv 𝕜 n (fun y ↦ f y * g y) =O[l] fun y ↦ ρ₁ y * ρ₂ y := by
  simpa using (ContinuousLinearMap.mul 𝕜 A).isBigO_iteratedFDeriv_of_bilinear hf hg hn hfn hgn

/-- If the derivatives of `f` of order at most `N` are bounded by `M`, those of `L ∘ f` are
bounded by `‖L‖ * M`, for a continuous linear map `L`. The map `L` may be linear over a normed
`𝕜`-algebra `𝕜'`, such as `ℂ` over `ℝ`. -/
theorem ContinuousLinearMap.norm_iteratedFDeriv_comp_left_le_of_forall_le
    {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
    [IsScalarTower 𝕜 𝕜' F] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G] (L : F →L[𝕜'] G)
    {f : E → F} {N : ℕ} {M : ℝ} (hf : ContDiff 𝕜 N f)
    (hbd : ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ M) :
    ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n (L ∘ f) x‖ ≤ ‖L‖ * M := fun n hn x ↦
  ((L.restrictScalars 𝕜).norm_iteratedFDeriv_comp_left hf.contDiffAt (mod_cast hn)).trans
    (mul_le_mul_of_nonneg_left (hbd n hn x) (norm_nonneg _))

/-- **Uniform bounds on the derivatives of `L ∘ f`.** If each derivative of order at most `N` of a
`C^N` map `f` is bounded, so is the corresponding derivative of `L ∘ f`, for a continuous linear map
`L`. The map `L` may be linear over a normed `𝕜`-algebra `𝕜'`, such as `ℂ` over `ℝ`. -/
theorem ContinuousLinearMap.exists_bound_iteratedFDeriv_comp_left
    {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
    [IsScalarTower 𝕜 𝕜' F] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G] (L : F →L[𝕜'] G)
    {f : E → F} {N : ℕ} (hf : ContDiff 𝕜 N f)
    (hbd : ∀ n ≤ N, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∀ n ≤ N, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n (L ∘ f) x‖ ≤ C := fun n hn ↦ by
  obtain ⟨C, hC⟩ := hbd n hn
  exact ⟨‖L‖ * C, fun x ↦
    ((L.restrictScalars 𝕜).norm_iteratedFDeriv_comp_left hf.contDiffAt (mod_cast hn)).trans
      (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))⟩

/-- A continuous linear map `L` applied to the derivative of a `C^{n+1}` map with bounded
derivatives through order `n + 1` gives a `C^n` map with bounded derivatives through order `n`. -/
theorem ContDiff.continuousLinearMap_comp_fderiv_and_exists_bound_iteratedFDeriv {n : ℕ}
    {f : E → F} (hf : ContDiff 𝕜 (n + 1 : ℕ) f)
    (hbdd : ∀ i ≤ n + 1, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) (L : (E →L[𝕜] F) →L[𝕜] G) :
    ContDiff 𝕜 n (L ∘ fderiv 𝕜 f) ∧
      ∀ i ≤ n, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i (L ∘ fderiv 𝕜 f) x‖ ≤ C := by
  have hd : ContDiff 𝕜 n (fderiv 𝕜 f) := hf.fderiv_right (by push_cast; exact le_rfl)
  exact ⟨L.contDiff.comp hd, L.exists_bound_iteratedFDeriv_comp_left hd fun i hi ↦
    (hbdd (i + 1) (by omega)).imp fun C hC x ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

namespace TauCeti

open Set Filter
open scoped Topology ContDiff

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The composition norm estimate depends only on smoothness near the two evaluation points. -/
theorem norm_iteratedFDeriv_comp_le_of_contDiffAt {n : ℕ} {f : E → F}
    {g : F → G} {x : E} {C D : ℝ}
    (hg : ContDiffAt 𝕜 n g (f x)) (hf : ContDiffAt 𝕜 n f x)
    (hC : ∀ j, j ≤ n → ‖iteratedFDeriv 𝕜 j g (f x)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv 𝕜 j f x‖ ≤ D ^ j) :
    ‖iteratedFDeriv 𝕜 n (g ∘ f) x‖ ≤ Nat.factorial n * C * D ^ n := by
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨V, hVt, hV, hfxV⟩ := mem_nhds_iff.mp ht
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  have hsV : s ∩ f ⁻¹' V ∈ 𝓝 x :=
    inter_mem hs (hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hfxV))
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hsV
  have hUV : MapsTo f U V := fun y hy ↦ (hUs hy).2
  have H := norm_iteratedFDerivWithin_comp_le (hgt.mono hVt)
    (hfs.mono (hUs.trans inter_subset_left)) (le_refl (n : ℕ∞ω))
    hV.uniqueDiffOn hU.uniqueDiffOn hUV hxU (C := C) (D := D) ?_ ?_
  · rwa [iteratedFDerivWithin_of_isOpen n hU hxU] at H
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j hV hfxV]
    exact hC j hj
  · intro j hj₁ hj
    rw [iteratedFDerivWithin_of_isOpen j hU hxU]
    exact hD j hj₁ hj

/-- Uniform composition bound up to order `N`: if the derivatives of `g` of order at most `N` are
bounded by `A` at `f x`, and the derivatives of `f` of orders `1, …, N` are bounded by `D ≥ 1`
at `x`, then every derivative of `g ∘ f` at `x` of order at most `N` is bounded by
`N! * A * D ^ N`. -/
theorem norm_iteratedFDeriv_comp_le_factorial_mul_pow {N i : ℕ} {g : F → G} {f : E → F}
    (hg : ContDiff 𝕜 N g) (hf : ContDiff 𝕜 N f) (hi : i ≤ N) (x : E) {A D : ℝ}
    (hD : 1 ≤ D) (hA : ∀ k ≤ N, ‖iteratedFDeriv 𝕜 k g (f x)‖ ≤ A)
    (hfD : ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv 𝕜 k f x‖ ≤ D) :
    ‖iteratedFDeriv 𝕜 i (g ∘ f) x‖ ≤ N.factorial * A * D ^ N := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le N))
  calc
    _ ≤ i.factorial * A * D ^ i :=
      norm_iteratedFDeriv_comp_le hg hf (by exact_mod_cast hi) x
        (fun k hk ↦ hA k (hk.trans hi))
        (fun k hk hk' ↦ (hfD k hk (hk'.trans hi)).trans (le_self_pow₀ hD (Nat.ne_of_gt hk)))
    _ ≤ _ := by gcongr

/-- **Composition bounds over a compact window.** Let `g` be `C^m` on an open set `U` containing a
compact set `K`. Then there is `A ≥ 1` such that, for every map `f` that is `C^m` at a point `x`
with `f x ∈ K` and derivatives of orders `1, …, m` at `x` bounded by `Dʲ`, the derivatives of
`g ∘ f` at `x` of orders `1, …, m` are bounded by `(A D)ʲ`. So the normalization `‖Dʲ f‖ ≤ Dʲ`,
which is preserved by affine reparametrization, passes through `g` with one constant for the whole
of `K`. -/
theorem _root_.IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow {g : F → G} {U K : Set F}
    {m : ℕ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hg : ContDiffOn 𝕜 m g U) :
    ∃ A, 1 ≤ A ∧ ∀ (f : E → F) (x : E), f x ∈ K → ContDiffAt 𝕜 m f x → ∀ D,
      (∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv 𝕜 j f x‖ ≤ D ^ j) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv 𝕜 j (g ∘ f) x‖ ≤ (A * D) ^ j := by
  obtain ⟨C, hC₀, hC⟩ := hg.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU
  refine ⟨max 1 (m.factorial * C), le_max_left _ _, fun f x hx hf D hfD j hj₁ hj ↦ ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans ((hfD 1 le_rfl (hj₁.trans hj)).trans_eq (pow_one D))
  have hA : (j.factorial : ℝ) * C ≤ max 1 (m.factorial * C) :=
    (by gcongr : (j.factorial : ℝ) * C ≤ m.factorial * C).trans (le_max_right _ _)
  calc ‖iteratedFDeriv 𝕜 j (g ∘ f) x‖ ≤ j.factorial * C * D ^ j :=
        norm_iteratedFDeriv_comp_le_of_contDiffAt
          ((hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hj))
          (hf.of_le (by exact_mod_cast hj)) (fun i hi ↦ hC i (hi.trans hj) (f x) hx)
          fun i hi₁ hi ↦ hfD i hi₁ (hi.trans hj)
    _ ≤ max 1 (m.factorial * C) ^ j * D ^ j := by
        gcongr
        exact hA.trans (le_self_pow₀ (le_max_left _ _) (by omega))
    _ = (max 1 (m.factorial * C) * D) ^ j := (mul_pow _ _ _).symm

/-- **Composition bounds along curves over a compact window.** The curve form of
`IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow`: for `g` that is `C^m` on an open set
containing a compact set `K` there is `A ≥ 1` such that, for every curve `σ` that is `C^m` at `t`
with `σ t ∈ K` and `‖σ⁽ʲ⁾(t)‖ ≤ Dʲ` for `1 ≤ j ≤ m`, the derivatives of `g ∘ σ` at `t` satisfy
`‖(g ∘ σ)⁽ʲ⁾(t)‖ ≤ (A D)ʲ` for `1 ≤ j ≤ m`. -/
theorem _root_.IsCompact.exists_norm_iteratedDeriv_comp_le_mul_pow {g : F → G} {U K : Set F}
    {m : ℕ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hg : ContDiffOn 𝕜 m g U) :
    ∃ A, 1 ≤ A ∧ ∀ (σ : 𝕜 → F) (t : 𝕜), σ t ∈ K → ContDiffAt 𝕜 m σ t → ∀ D,
      (∀ j, 1 ≤ j → j ≤ m → ‖iteratedDeriv j σ t‖ ≤ D ^ j) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDeriv j (g ∘ σ) t‖ ≤ (A * D) ^ j := by
  obtain ⟨A, hA₁, hA⟩ := hK.exists_norm_iteratedFDeriv_comp_le_mul_pow (E := 𝕜) hU hKU hg
  refine ⟨A, hA₁, fun σ t hσK hσ D hD j hj₁ hj ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hA σ t hσK hσ D (fun i hi₁ hi ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hD i hi₁ hi) j hj₁ hj

/-- **Composition bounds over a compact set, uniform in the inner map.** Let `g` be `C^m` on an
open set `U` containing a compact set `K`. For every `C` there is one constant that bounds the
derivatives of order `≤ m` of `g ∘ f` at `x`, for every normed space `E`, every `f : E → F` and
every point `x` at which `f` is `C^m`, has its value in `K` and has derivatives of orders
`1, …, m` bounded by `C`. The constant depends on `g`, `K`, `m` and `C` only. -/
theorem _root_.IsCompact.exists_bound_iteratedFDeriv_comp {g : F → G} {m : ℕ} {U K : Set F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hg : ContDiffOn 𝕜 m g U) (C : ℝ) :
    ∃ C', ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → F} {x : E},
      f x ∈ K → ContDiffAt 𝕜 m f x →
      (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) →
      ∀ i ≤ m, ‖iteratedFDeriv 𝕜 i (g ∘ f) x‖ ≤ C' := by
  obtain ⟨B, hB₀, hB⟩ := hg.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU
  have hD : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨m.factorial * B * max 1 C ^ m, fun {E} _ _ {f x} hx hf hC i hi ↦ ?_⟩
  calc ‖iteratedFDeriv 𝕜 i (g ∘ f) x‖ ≤ i.factorial * B * max 1 C ^ i :=
        norm_iteratedFDeriv_comp_le_of_contDiffAt
          ((hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hi))
          (hf.of_le (by exact_mod_cast hi)) (fun j hj ↦ hB j (hj.trans hi) (f x) hx)
          fun j hj₁ hj ↦ (hC j hj₁ (hj.trans hi)).trans
            ((le_max_right 1 C).trans (le_self_pow₀ hD (by omega)))
    _ ≤ m.factorial * B * max 1 C ^ m := by gcongr

/-- On a compact set `K`, the derivatives of order at most `n` of finitely many `C^n` maps
`f i`, `i ∈ s`, are bounded by a single nonnegative constant. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_isCompact {ι : Type*} (s : Finset ι)
    {f : ι → E → F} {n : ℕ} (hf : ∀ i ∈ s, ContDiff 𝕜 n (f i)) {K : Set E} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ i ∈ s, ∀ j ≤ n, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 j (f i) y‖ ≤ C := by
  have h (i : ι) : ∃ C, 0 ≤ C ∧ (i ∈ s → ∀ j ≤ n, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 j (f i) y‖ ≤ C) := by
    by_cases hi : i ∈ s
    · obtain ⟨C, hC0, hC⟩ := (hf i hi).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
        isOpen_univ hK (subset_univ K)
      exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
  choose C hC0 hC using h
  exact ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i hi j hj y hy ↦
    (hC i hi j hj y hy).trans (Finset.single_le_sum (fun i _ ↦ hC0 i) hi)⟩

/-- **Leibniz bound with uniform constants on a support, relative to a set.** Let `g` be `C^N`,
let `f` be `C^N` on an open set `W ⊇ K`, and let `tsupport g ∩ T ⊆ K`. If the derivatives of order
at most `n ≤ N` of `f` are bounded by `C ≥ 0` on `K` and those of `g` by `D` everywhere, then those
of `f g` are bounded by `2 ^ n * C * D` at every point of `T`; the values of `f` outside `W` do not
matter. -/
theorem norm_iteratedFDeriv_mul_le_of_tsupport_inter_subset {A : Type*} [NormedRing A]
    [NormedAlgebra 𝕜 A] {f g : E → A} {K W T : Set E} (hW : IsOpen W) (hKW : K ⊆ W)
    {N : WithTop ℕ∞} (hf : ContDiffOn 𝕜 N f W) (hg : ContDiff 𝕜 N g) (hgK : tsupport g ∩ T ⊆ K)
    {n : ℕ} (hn : n ≤ N) {C D : ℝ} (hC0 : 0 ≤ C)
    (hfC : ∀ i ≤ n, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 i f y‖ ≤ C)
    (hgD : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv 𝕜 i g y‖ ≤ D) {y : E} (hyT : y ∈ T) :
    ‖iteratedFDeriv 𝕜 n (fun z ↦ f z * g z) y‖ ≤ 2 ^ n * C * D := by
  by_cases hy : y ∈ tsupport g
  · have hyK := hgK ⟨hy, hyT⟩
    have hyW := hKW hyK
    have h := norm_iteratedFDerivWithin_mul_le hf hg.contDiffOn hW.uniqueDiffOn hyW hn
    simp_rw [iteratedFDerivWithin_of_isOpen _ hW hyW] at h
    refine h.trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i f y‖ *
          ‖iteratedFDeriv 𝕜 (n - i) g y‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * D := by
          gcongr with i hi
          · exact hfC i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) y hyK
          · exact hgD _ (Nat.sub_le n i) y
      _ = 2 ^ n * C * D := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose n
  · have h0 : (fun z ↦ f z * g z) =ᶠ[nhds y] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
    rw [(h0.iteratedFDeriv (𝕜 := 𝕜) n).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
      norm_zero]
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hgD 0 (Nat.zero_le _) y)
    positivity

/-- **Leibniz bound with uniform constants on a support.** Let `g` be `C^N` with topological
support in `K`, and let `f` be `C^N` on an open set `W ⊇ K`. If the derivatives of order at most
`n ≤ N` of `f` are bounded by `C ≥ 0` on `K` and those of `g` by `D` everywhere, then those of
`f g` are bounded by `2 ^ n * C * D` everywhere; the values of `f` outside `W` do not matter. -/
theorem norm_iteratedFDeriv_mul_le_of_tsupport_subset {A : Type*} [NormedRing A]
    [NormedAlgebra 𝕜 A] {f g : E → A} {K W : Set E} (hW : IsOpen W) (hKW : K ⊆ W) {N : WithTop ℕ∞}
    (hf : ContDiffOn 𝕜 N f W) (hg : ContDiff 𝕜 N g) (hgK : tsupport g ⊆ K) {n : ℕ}
    (hn : n ≤ N) {C D : ℝ} (hC0 : 0 ≤ C)
    (hfC : ∀ i ≤ n, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 i f y‖ ≤ C)
    (hgD : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv 𝕜 i g y‖ ≤ D) (y : E) :
    ‖iteratedFDeriv 𝕜 n (fun z ↦ f z * g z) y‖ ≤ 2 ^ n * C * D :=
  norm_iteratedFDeriv_mul_le_of_tsupport_inter_subset hW hKW hf hg
    (inter_subset_left.trans hgK) hn hC0 hfC hgD (mem_univ y)

/-- The Leibniz bound `norm_iteratedFDeriv_smul_le` at a point of an open set on which both
factors are smooth. -/
theorem norm_iteratedFDeriv_smul_le_of_isOpen {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {U : Set E} (hU : IsOpen U) {c : E → 𝕜'}
    {f : E → F} {N : ℕ∞ω} (hc : ContDiffOn 𝕜 N c U) (hf : ContDiffOn 𝕜 N f U) {x : E}
    (hx : x ∈ U) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv 𝕜 k (fun z ↦ c z • f z) x‖ ≤ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i c x‖ * ‖iteratedFDeriv 𝕜 (k - i) f x‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hc hf hU.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_of_isOpen k hU hx] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen _ hU hx]

/-- **Leibniz bound from uniform bounds at a point.** If `c` and `f` are `C^N` on an open set
containing `x`, and their derivatives of order at most `N` at `x` are bounded by `A` and `B`, then
every derivative of order `i ≤ N` of `z ↦ c z • f z` at `x` is at most `2 ^ N * A * B`. -/
theorem norm_iteratedFDeriv_smul_le_of_uniform_bounds {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} {f : E → F}
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {N : ℕ} (hc : ContDiffOn 𝕜 N c U)
    (hf : ContDiffOn 𝕜 N f U) {A B : ℝ} (hcb : ∀ i ≤ N, ‖iteratedFDeriv 𝕜 i c x‖ ≤ A)
    (hfb : ∀ i ≤ N, ‖iteratedFDeriv 𝕜 i f x‖ ≤ B) (i : ℕ) (hi : i ≤ N) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ c y • f y) x‖ ≤ 2 ^ N * A * B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hcb 0 (Nat.zero_le _))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfb 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_smul_le_of_isOpen hU hc hf hx (by exact_mod_cast hi)).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * A * B := by
      gcongr with k hk
      · exact hcb k ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans hi)
      · exact hfb _ ((Nat.sub_le ..).trans hi)
    _ = 2 ^ i * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose i
    _ ≤ _ := by gcongr; norm_num

/-- **Leibniz bound from bounds at a point.** If the derivatives of order `i ≤ n` of `c` at `x`
are bounded by `M i` and those of `f` by a single constant `C`, then the order-`n` derivative of
`z ↦ c z • f z` at `x` is at most `(∑_{i ≤ n} C(n, i) M i) C`. -/
theorem norm_iteratedFDeriv_smul_le_of_forall_le {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} {f : E → F}
    {N : ℕ∞ω} (hc : ContDiff 𝕜 N c) (hf : ContDiff 𝕜 N f) (x : E) {n : ℕ} (hn : n ≤ N)
    {M : ℕ → ℝ} {C : ℝ} (hcM : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i c x‖ ≤ M i)
    (hfC : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) :
    ‖iteratedFDeriv 𝕜 n (fun z ↦ c z • f z) x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i) * C := by
  refine (norm_iteratedFDeriv_smul_le hc hf x hn).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hM := hcM i hi
  have hM0 : 0 ≤ M i := (norm_nonneg _).trans hM
  gcongr
  exact hfC _ (Nat.sub_le n i)

/-- A bound `hⁱ ‖Dⁱ f‖ ≤ B` on the derivatives of order `i ≤ k` of a map `f` forces `0 ≤ B`, by
its order-zero case. -/
theorem nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le {k : ℕ} {h B : ℝ} {f : E → F}
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv 𝕜 i f x‖ ≤ B) (x : E) : 0 ≤ B :=
  (by positivity : (0 : ℝ) ≤ h ^ 0 * ‖iteratedFDeriv 𝕜 0 f x‖).trans (hB 0 (Nat.zero_le k) x)

/-- Multiplying a map by a constant `c` multiplies its derivatives by `‖c‖`: if
`hⁱ (‖c‖ ‖Dⁱ f‖) ≤ B` for `i ≤ k`, then `hⁱ ‖Dⁱ (c • f)‖ ≤ B` for `i ≤ k`. No smoothness is
needed (`TauCeti.iteratedFDeriv_fun_const_smul_apply`). -/
theorem pow_mul_norm_iteratedFDeriv_fun_const_smul_le {k : ℕ} {h B : ℝ} {f : E → F} (c : 𝕜)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * (‖c‖ * ‖iteratedFDeriv 𝕜 i f x‖) ≤ B) :
    ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv 𝕜 i (fun y ↦ c • f y) x‖ ≤ B := fun i hi x ↦ by
  rw [iteratedFDeriv_fun_const_smul_apply, norm_smul]
  exact hB i hi x

end TauCeti

/-- Let `f p` be maps depending on a parameter `p`, jointly `C^n` in `(p, x)` on an open set `W`
containing `C ×ˢ K` for compact sets `C` and `K`. For `p ∈ C` the partial map `f p` is `C^n` at
every point of `K`, and its derivatives there of order at most `n` are bounded by a single
nonnegative constant, uniformly in `p`. -/
theorem ContDiffOn.exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen {P : Type*}
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] {f : P → E → F} {W : Set (P × E)} {C : Set P}
    {K : Set E} {n : ℕ} (hf : ContDiffOn 𝕜 n (Function.uncurry f) W) (hW : IsOpen W)
    (hC : IsCompact C) (hK : IsCompact K) (hCKW : C ×ˢ K ⊆ W) :
    ∃ A, 0 ≤ A ∧ ∀ p ∈ C, ∀ x ∈ K, ContDiffAt 𝕜 n (f p) x ∧
      ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i (f p) x‖ ≤ A := by
  obtain ⟨A, hA0, hA⟩ := hf.exists_nonneg_bound_iteratedFDeriv_of_isOpen hW (hC.prod hK) hCKW
  refine ⟨A, hA0, fun p hp x hx ↦ ?_⟩
  have hpx : (p, x) ∈ C ×ˢ K := ⟨hp, hx⟩
  have hfpx : ContDiffAt 𝕜 n (Function.uncurry f) (p, x) :=
    hf.contDiffAt (hW.mem_nhds (hCKW hpx))
  exact ⟨hfpx.comp x (contDiffAt_const.prodMk contDiffAt_id), fun i hi ↦
    (hfpx.norm_iteratedFDeriv_prod_right_le i (mod_cast hi)).trans (hA i hi _ hpx)⟩

/-- **Uniform estimates from a residual identity.** If `f (p, h) = h^n • Q (p, h)` for a `C^k`
function `Q`, then on every compact set `K` of parameters and for `|h| ≤ h₀`, the derivatives in
`p` through order `k` of `f (·, h)` are at most `C |h|^n`, with `C` depending only on the order,
`K` and `h₀`. -/
theorem ContDiff.exists_forall_norm_iteratedFDeriv_le_mul_pow_of_eq_pow_smul {P G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ∞}
    {n : ℕ} {f Q : P × ℝ → G} (hQ : ContDiff ℝ k Q) (hfQ : ∀ p h, f (p, h) = h ^ n • Q (p, h))
    {j : ℕ} (hj : (j : ℕ∞) ≤ k) {K : Set P} (hK : IsCompact K) (h₀ : ℝ) :
    ∃ C, ∀ p ∈ K, ∀ h : ℝ, |h| ≤ h₀ →
      ‖iteratedFDeriv ℝ j (fun q ↦ f (q, h)) p‖ ≤ C * |h| ^ n := by
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  -- The full `j`-th derivative of the quotient is bounded on the compact set `K × [-h₀, h₀]`.
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (hQ.continuous_iteratedFDeriv hj').continuousOn (f := fun q ↦ iteratedFDeriv ℝ j Q q)
      (s := K ×ˢ Set.Icc (-h₀) h₀)
  refine ⟨C, fun p hp h hh ↦ ?_⟩
  have hQh : ContDiffAt ℝ j (fun q ↦ Q (q, h)) p :=
    ((hQ.of_le hj').comp (by fun_prop : ContDiff ℝ j fun q : P ↦ (q, h))).contDiffAt
  simp_rw [hfQ, iteratedFDeriv_const_smul_apply' hQh, norm_smul, norm_pow, Real.norm_eq_abs]
  rw [mul_comm]
  gcongr
  exact (((hQ.of_le hj').contDiffAt).norm_iteratedFDeriv_prod_left_le j le_rfl).trans
    (hC (p, h) ⟨hp, abs_le.1 hh⟩)

/-! ### The Leibniz rule in scaled units -/

section ScaledLeibniz

variable {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {k : ℕ} {h B : ℝ} {g : E → 𝕜'} {f : E → F}

/-- **The Leibniz bound in scaled units.** The Leibniz bound
`‖Dⁿ (g • f)‖ ≤ ∑ C(n, i) ‖Dⁱ g‖ ‖Dⁿ⁻ⁱ f‖`, with each factor weighted by the power of a scale
`h ≥ 0` matching its order. -/
theorem ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_sum (hg : ContDiff 𝕜 k g)
    (hf : ContDiff 𝕜 k f) (hh : 0 ≤ h) {n : ℕ} (hn : n ≤ k) (x : E) :
    h ^ n * ‖iteratedFDeriv 𝕜 n (fun y ↦ g y • f y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (h ^ i * ‖iteratedFDeriv 𝕜 i g x‖) *
        (h ^ (n - i) * ‖iteratedFDeriv 𝕜 (n - i) f x‖) :=
  (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hg hf x (by exact_mod_cast hn))
    (pow_nonneg hh n)).trans_eq (Nat.pow_mul_sum_range_choose_mul_mul h n
      (fun i ↦ ‖iteratedFDeriv 𝕜 i g x‖) fun j ↦ ‖iteratedFDeriv 𝕜 j f x‖)

/-- **The Leibniz rule in scaled units, with a bounded scalar factor.** If
`hⁱ ‖Dⁱ g‖ ≤ B` everywhere for `i ≤ k`, then for `n ≤ k`, at every point,
`hⁿ ‖Dⁿ (g • f)‖ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖Dʲ f‖`. -/
theorem ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_of_le_left (hg : ContDiff 𝕜 k g)
    (hf : ContDiff 𝕜 k f) (hh : 0 ≤ h) (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv 𝕜 i g x‖ ≤ B)
    {n : ℕ} (hn : n ≤ k) (x : E) :
    h ^ n * ‖iteratedFDeriv 𝕜 n (fun y ↦ g y • f y) x‖ ≤
      2 ^ k * B * ∑ j ∈ Finset.range (k + 1), h ^ j * ‖iteratedFDeriv 𝕜 j f x‖ :=
  (hg.pow_mul_norm_iteratedFDeriv_smul_le_sum hf hh hn x).trans
    (Nat.sum_range_choose_mul_mul_le_two_pow_mul_sum (a := fun i ↦ h ^ i * ‖iteratedFDeriv 𝕜 i g x‖)
      (b := fun j ↦ h ^ j * ‖iteratedFDeriv 𝕜 j f x‖) hn (fun _ _ ↦ by positivity)
      (fun i hi ↦ hB i hi x) fun _ _ ↦ by positivity)

/-- **The Leibniz rule in scaled units, with a bounded operator-valued factor.** If
`A : E → F →L[𝕜] G` satisfies `hⁱ ‖Dⁱ A‖ ≤ B` everywhere for `i ≤ k`, then for `n ≤ k`, at every
point, `hⁿ ‖Dⁿ (A f)‖ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖Dʲ f‖`, where `A f` is `y ↦ A y (f y)`. -/
theorem ContDiff.pow_mul_norm_iteratedFDeriv_clm_apply_le_of_le_left {A : E → F →L[𝕜] G}
    (hA : ContDiff 𝕜 k A) (hf : ContDiff 𝕜 k f) (hh : 0 ≤ h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv 𝕜 i A x‖ ≤ B) {n : ℕ} (hn : n ≤ k) (x : E) :
    h ^ n * ‖iteratedFDeriv 𝕜 n (fun y ↦ A y (f y)) x‖ ≤
      2 ^ k * B * ∑ j ∈ Finset.range (k + 1), h ^ j * ‖iteratedFDeriv 𝕜 j f x‖ :=
  ((mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_clm_apply hA hf x (by exact_mod_cast hn))
    (pow_nonneg hh n)).trans_eq (Nat.pow_mul_sum_range_choose_mul_mul h n
      (fun i ↦ ‖iteratedFDeriv 𝕜 i A x‖) fun j ↦ ‖iteratedFDeriv 𝕜 j f x‖)).trans
    (Nat.sum_range_choose_mul_mul_le_two_pow_mul_sum (a := fun i ↦ h ^ i * ‖iteratedFDeriv 𝕜 i A x‖)
      (b := fun j ↦ h ^ j * ‖iteratedFDeriv 𝕜 j f x‖) hn (fun _ _ ↦ by positivity)
      (fun i hi ↦ hB i hi x) fun _ _ ↦ by positivity)

/-- **The Leibniz rule in scaled units, with a bounded vector factor.** If
`hⁱ ‖Dⁱ f‖ ≤ B` everywhere for `i ≤ k`, then for `n ≤ k`, at every point,
`hⁿ ‖Dⁿ (g • f)‖ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖Dʲ g‖`. -/
theorem ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_of_le_right (hg : ContDiff 𝕜 k g)
    (hf : ContDiff 𝕜 k f) (hh : 0 ≤ h) (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv 𝕜 i f x‖ ≤ B)
    {n : ℕ} (hn : n ≤ k) (x : E) :
    h ^ n * ‖iteratedFDeriv 𝕜 n (fun y ↦ g y • f y) x‖ ≤
      2 ^ k * B * ∑ j ∈ Finset.range (k + 1), h ^ j * ‖iteratedFDeriv 𝕜 j g x‖ := by
  have hB0 : 0 ≤ B := TauCeti.nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hB x
  refine (hg.pow_mul_norm_iteratedFDeriv_smul_le_sum hf hh hn x).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (h ^ i * ‖iteratedFDeriv 𝕜 i g x‖) *
        (h ^ (n - i) * ‖iteratedFDeriv 𝕜 (n - i) f x‖)
      ≤ ∑ i ∈ Finset.range (n + 1), 2 ^ k * B * (h ^ i * ‖iteratedFDeriv 𝕜 i g x‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_right_comm (2 ^ k : ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.choose_le_two_pow n i).trans (Nat.pow_le_pow_right two_pos hn))
          (by positivity)) (hB _ (Nat.sub_le_of_le_add (by omega)) x) (by positivity)
          (by positivity)
    _ = 2 ^ k * B * ∑ j ∈ Finset.range (n + 1), h ^ j * ‖iteratedFDeriv 𝕜 j g x‖ :=
        (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun j _ _ ↦ by positivity) (by positivity)

end ScaledLeibniz

/-! ### Exponential bounds over a window of parameters

Bounds on the derivatives of a family `f : P × E → F` of functions of `z ∈ E`, uniform over a
closed ball `‖p‖ ≤ r` of parameters. -/

section ExpWindow

open Asymptotics Filter
open scoped Topology

variable {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace TauCeti

/-- **Exponential decay over a window as a big-`O` bound.** A family `f : X × Z → Y` is
`O(exp (-κ ‖z‖))` along the window `‖p‖ ≤ r` if and only if one constant `K` gives
`‖f (p, z)‖ ≤ K exp (-κ ‖z‖)` for all `‖p‖ ≤ r` and all `z`. -/
theorem isBigO_principal_norm_fst_le_exp_iff {X Z Y : Type*} [Norm X] [Norm Z] [Norm Y]
    {f : X × Z → Y} {r κ : ℝ} :
    f =O[𝓟 {w | ‖w.1‖ ≤ r}] (fun w ↦ Real.exp (-(κ * ‖w.2‖))) ↔
      ∃ K, ∀ p : X, ‖p‖ ≤ r → ∀ z : Z, ‖f (p, z)‖ ≤ K * Real.exp (-(κ * ‖z‖)) := by
  rw [isBigO_principal]
  refine exists_congr fun K ↦ ⟨fun h p hp z ↦ ?_, fun h w hw ↦ ?_⟩
  · simpa [Real.abs_exp] using h (p, z) hp
  · simpa [Real.abs_exp] using h w.1 hw w.2

/-- **One constant for finitely many orders.** If the derivatives of `g'` of order at most `n`
are `O(exp (-c ‖z‖))` uniformly for `‖p‖ ≤ r`, and `g'` agrees with `g` near every point of the
region `‖p‖ < r₂`, `‖z‖ > R₁`, with `r < r₂`, then one constant bounds the derivatives of `g` of
order at most `n` for `‖p‖ ≤ r` and `‖z‖` large. -/
theorem exists_forall_norm_iteratedFDeriv_le_mul_exp_of_isBigO {g g' : P × E → G}
    {c r r₂ R₁ : ℝ} {n : ℕ} (hr₂ : r < r₂)
    (hagree : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → g' =ᶠ[𝓝 w] g)
    (hO : ∀ i ≤ n, iteratedFDeriv ℝ i g' =O[𝓟 (Metric.closedBall (0 : P) r) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖))) :
    ∃ C R, ∀ w : P × E, ‖w.1‖ ≤ r → R ≤ ‖w.2‖ → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j g w‖ ≤ C * Real.exp (-(c * ‖w.2‖)) := by
  obtain ⟨C, hC⟩ := (isBigO_pi (f := fun w (j : Fin (n + 1)) ↦ ‖iteratedFDeriv ℝ j g' w‖).2
    fun j ↦ (hO j (Nat.lt_succ_iff.1 j.isLt)).norm_left).bound
  obtain ⟨R, hR⟩ := eventually_principal_closedBall_prod_cocompact_iff.1 hC
  refine ⟨C, max R (R₁ + 1), fun w hw₁ hw₂ j hj ↦ ?_⟩
  have hw : ‖w.1‖ < r₂ ∧ R₁ < ‖w.2‖ :=
    ⟨by linarith, by linarith [le_max_right R (R₁ + 1)]⟩
  have h := (norm_le_pi_norm (fun j : Fin (n + 1) ↦ ‖iteratedFDeriv ℝ j g' w‖)
    ⟨j, Nat.lt_succ_of_le hj⟩).trans (hR w hw₁ ((le_max_left _ _).trans hw₂))
  rw [((hagree w hw.1 hw.2).iteratedFDeriv ℝ j).eq_of_nhds, norm_norm,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact h

/-- **A bound for large `‖z‖` extends to all `z`.** If the derivative of order `n` of a `Cⁿ`
family `f` is at most `C exp (-c ‖z‖)` for `‖p‖ ≤ r` and `‖z‖ ≥ R`, with `0 ≤ c`, then it is at
most a constant times `exp (-c ‖z‖)` for `‖p‖ ≤ r` and all `z`, since it is bounded on the compact
rest of the window. -/
theorem exists_forall_norm_iteratedFDeriv_le_mul_exp_of_le_norm [ProperSpace P] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × E → F} {n : ℕ} (hf : ContDiff ℝ n f)
    {r c C R : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : P × E, ‖w.1‖ ≤ r → R ≤ ‖w.2‖ →
      ‖iteratedFDeriv ℝ n f w‖ ≤ C * Real.exp (-(c * ‖w.2‖))) :
    ∃ K, ∀ w : P × E, ‖w.1‖ ≤ r → ‖iteratedFDeriv ℝ n f w‖ ≤ K * Real.exp (-(c * ‖w.2‖)) := by
  have hcpt : IsCompact (Metric.closedBall (0 : P) r ×ˢ Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := n) le_rfl).continuousOn
  refine ⟨max C 0 + max M 0 * Real.exp (c * R), fun w hw ↦ ?_⟩
  rcases le_or_gt R ‖w.2‖ with hz | hz
  · exact (h w hw hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (le_add_of_nonneg_right (by positivity))) (Real.exp_pos _).le)
  · have hMz := hM w ⟨mem_closedBall_zero_iff.2 hw, mem_closedBall_zero_iff.2 hz.le⟩
    have h1 : 1 ≤ Real.exp (c * R) * Real.exp (-(c * ‖w.2‖)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [hz.le]
    calc ‖iteratedFDeriv ℝ n f w‖ ≤ max M 0 * 1 := by
          rw [mul_one]; exact hMz.trans (le_max_left _ _)
      _ ≤ max M 0 * (Real.exp (c * R) * Real.exp (-(c * ‖w.2‖))) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc, add_mul]
          exact le_add_of_nonneg_left (by positivity)

end TauCeti

end ExpWindow
