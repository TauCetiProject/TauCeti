/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Characterizations of best uniform approximation

Let `K` be a compact space, `V` a subspace of `C(K, ℝ)` and `f ∈ C(K, ℝ)`. An element `v ∈ V` is
a best uniform approximation of `f` from `V` when `‖f - v‖ = Metric.infDist f V`. Write
`e = f - v` for the error; its *extremal points* are the points `x` with `|e x| = ‖e‖`.

* **Kolmogorov's criterion** (`TauCeti.norm_sub_eq_infDist_iff_forall_exists_mul_nonpos`): `v` is a
  best approximation iff no `w ∈ V` has the sign of `e` at every extremal point, that is, iff
  every `w ∈ V` satisfies `e x * w x ≤ 0` at some extremal point `x`. The underlying perturbation
  estimate is `TauCeti.exists_pos_norm_sub_smul_lt_norm`, a special case of
  `ContinuousMap.exists_pos_norm_sub_smul_lt_norm_of_inner_pos` for continuous functions with
  values in a real inner product space. Its uniform, reweighted form
  `ContinuousMap.exists_pos_forall_norm_sub_smul_lt_norm_of_inner_pos` also controls nonlinear
  perturbations, such as those of rational functions of a fixed type.
* **The characterization by extremal points**
  (`TauCeti.norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero`): when `V` is finite-dimensional,
  `v` is a best approximation iff there are at most `dim V + 1` extremal points `x` and positive
  weights `c x` with `∑ c x * e x * w x = 0` for every `w ∈ V`. The forward direction separates
  `0` from the compact convex hull of the vectors `e x • (w ↦ w x)`, `x` extremal, and applies
  Carathéodory's theorem.

On an interval, combined with the zero count of a Haar space, the characterization by extremal
points yields the alternation theorem; on a general compact space it is the starting point of
Haar's theorem on uniqueness of best approximation.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3, §4,
  Theorems 4.1 and 4.2, pp. 71–72.
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 2, §§1–2
  (the Kolmogorov criterion and the characterization theorem).
-/

public section

noncomputable section

open Finset Metric Module

namespace TauCeti

variable {K : Type*} [TopologicalSpace K]

/-- On a compact space, if the inner product of `e x` and `w x` is positive wherever `‖e x‖`
attains `‖e‖`, then there are `c > 0` and `M < ‖e‖` such that `‖e x‖ ≤ M` wherever the inner
product of `e x` and `w x` is at most `c / 2`. -/
private theorem exists_pos_sublevel_bound [CompactSpace K] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e w : C(K, F)}
    (hw : ∀ x, ‖e x‖ = ‖e‖ → 0 < inner ℝ (e x) (w x)) :
    ∃ c > 0, ∃ M < ‖e‖, ∀ x, inner ℝ (e x) (w x) ≤ c / 2 → ‖e x‖ ≤ M := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨1, one_pos, -1, by linarith [norm_nonneg e], fun x ↦ isEmptyElim x⟩
  have he : 0 < ‖e‖ := by
    obtain ⟨x, hx⟩ := e.exists_norm_coe_eq_norm
    have hpos := hw x hx
    have hne : e x ≠ 0 := fun h ↦ by simp [h] at hpos
    rw [← hx]
    exact norm_pos_iff.mpr hne
  have habs (x : K) : ‖e x‖ ≤ ‖e‖ := e.norm_coe_le_norm x
  have hS : IsClosed {x | ‖e x‖ = ‖e‖} := isClosed_eq (by fun_prop) continuous_const
  obtain ⟨x, hx⟩ := e.exists_norm_coe_eq_norm
  obtain ⟨x₀, hx₀, hmin⟩ := hS.isCompact.exists_isMinOn ⟨x, by simpa using hx⟩
    (f := fun x ↦ inner ℝ (e x) (w x)) (e.continuous.inner w.continuous).continuousOn
  set c := inner ℝ (e x₀) (w x₀)
  have hF : IsClosed {x | inner ℝ (e x) (w x) ≤ c / 2} :=
    isClosed_le (e.continuous.inner w.continuous) continuous_const
  have hlt (x : K) (hxF : inner ℝ (e x) (w x) ≤ c / 2) : ‖e x‖ < ‖e‖ := by
    refine (habs x).lt_of_ne fun hxS ↦ ?_
    have : c ≤ inner ℝ (e x) (w x) := hmin hxS
    linarith [hw x₀ hx₀]
  refine ⟨c, hw x₀ hx₀, ?_⟩
  rcases Set.eq_empty_or_nonempty {x | inner ℝ (e x) (w x) ≤ c / 2} with hF₀ | hF₁
  · exact ⟨0, he, fun x hxF ↦ (hF₀.subset hxF).elim⟩
  · obtain ⟨x₁, hx₁, hmax⟩ := hF.isCompact.exists_isMaxOn hF₁
      (f := fun x ↦ ‖e x‖) (by fun_prop)
    exact ⟨‖e x₁‖, hlt x₁ hx₁, fun x hxF ↦ hmax hxF⟩

/-- On a compact space `K`, let `e` and `w` be continuous functions with values in a real inner
product space `F`, and let `e` be nonzero. If the inner product of `e x` and `w x` is positive at
every point where `‖e x‖` attains `‖e‖`, then steps from `e` in the direction of `-w` lower the
uniform norm even when reweighted pointwise: for every `α > 0` and every `β` there is `ε₀ > 0`
such that `‖e - ε • (g • w)‖ < ‖e‖` for all `0 < ε ≤ ε₀` and all continuous `g` with values in
`[α, β]`.

The weights arise from nonlinear perturbations: a curve `ε ↦ e - ε • (g_ε • w)` whose reweighting
`g_ε` stays in a fixed interval `[α, β]` still decreases the norm. -/
theorem _root_.ContinuousMap.exists_pos_forall_norm_sub_smul_lt_norm_of_inner_pos [CompactSpace K]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e w : C(K, F)) (he : e ≠ 0)
    (hw : ∀ x, ‖e x‖ = ‖e‖ → 0 < inner ℝ (e x) (w x)) {α β : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀, ∀ g : C(K, ℝ), (∀ x, g x ∈ Set.Icc α β) →
      ‖e - ε • (g • w)‖ < ‖e‖ := by
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  obtain ⟨c, hc, M, hM, hMb⟩ := exists_pos_sublevel_bound hw
  set Q : ℝ := ‖w‖ + 1
  have hQ : 1 ≤ Q := by simp [Q]
  have hwQ (x : K) : ‖w x‖ ≤ Q := by linarith [w.norm_coe_le_norm x]
  set B : ℝ := |β| + 1
  have hB : 0 < B := by positivity
  set δ : ℝ := min (‖e‖ - M) c
  have hδ : 0 < δ := lt_min (sub_pos.2 hM) hc
  have hQ0 : 0 < Q := by linarith
  have hδM : δ ≤ ‖e‖ - M := min_le_left _ _
  have hδc : δ ≤ c := min_le_right _ _
  refine ⟨δ / (2 * B * Q ^ 2), by positivity, fun ε ⟨hε, hεle⟩ g hg ↦
    (ContinuousMap.norm_lt_iff _ he').2 fun x ↦ ?_⟩
  -- The step at `x` is `s • w x` with `0 < s = ε * g x` and `s * Q ^ 2 ≤ δ / 2`.
  set s := ε * g x
  have hs : 0 < s := mul_pos hε (hα.trans_le (hg x).1)
  have hsQ : s * Q ^ 2 ≤ δ / 2 := by
    have hgB : g x ≤ B := (hg x).2.trans ((le_abs_self β).trans (by simp [B]))
    calc s * Q ^ 2 ≤ δ / (2 * B * Q ^ 2) * B * Q ^ 2 := by
          gcongr
          exact mul_le_mul hεle hgB (hα.trans_le (hg x).1).le (by positivity)
      _ = δ / 2 := by field_simp
  have hsQ' : s * Q ≤ δ / 2 := hsQ.trans' (mul_le_mul_of_nonneg_left (by nlinarith) hs.le)
  have hstep : (e - ε • (g • w)) x = e x - s • w x := by
    simp [s, ContinuousMap.smul_apply', smul_smul]
  rw [hstep]
  by_cases hx : inner ℝ (e x) (w x) ≤ c / 2
  · -- Away from the extremal points, `‖e x‖` is at most `M`, and the step is too short to matter.
    calc ‖e x - s • w x‖ ≤ ‖e x‖ + s * ‖w x‖ := by
          simpa [norm_smul, abs_of_pos hs] using norm_sub_le (e x) (s • w x)
      _ ≤ M + s * Q := add_le_add (hMb x hx) (mul_le_mul_of_nonneg_left (hwQ x) hs.le)
      _ < ‖e‖ := by linarith
  · -- Near the extremal points, the inner product of `e x` and `w x` exceeds `c / 2`, and the
    -- step brings `‖e x - s • w x‖ ^ 2` below `‖e‖ ^ 2`.
    have hex : ‖e x‖ ≤ ‖e‖ := e.norm_coe_le_norm x
    have hwx : ‖w x‖ ^ 2 ≤ Q ^ 2 := (sq_le_sq₀ (norm_nonneg _) hQ0.le).2 (hwQ x)
    have hsq : ‖e x - s • w x‖ ^ 2 < ‖e‖ ^ 2 := by
      have h1 : s * (s * ‖w x‖ ^ 2) ≤ s * (δ / 2) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hwx hs.le).trans hsQ) hs.le
      have hsqe : ‖e x‖ ^ 2 ≤ ‖e‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) he'.le).2 hex
      have hinner : c / 2 < inner ℝ (e x) (w x) := lt_of_not_ge hx
      have h2 : s * (c / 2) < s * inner ℝ (e x) (w x) := mul_lt_mul_of_pos_left hinner hs
      have h3 : s * (δ / 2) ≤ s * (c / 2) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have h4 : 0 < s * inner ℝ (e x) (w x) := mul_pos hs (by linarith)
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le]
      linarith [show (s * ‖w x‖) ^ 2 = s * (s * ‖w x‖ ^ 2) by ring]
    exact (sq_lt_sq₀ (norm_nonneg _) he'.le).1 hsq

/-- On a compact space `K`, let `e` and `w` be continuous functions with values in a real inner
product space `F`, and let `e` be nonzero. If the inner product of `e x` and `w x` is positive at
every point where `‖e x‖` attains `‖e‖`, then
`‖e - ε • w‖ < ‖e‖` for some `ε > 0`. -/
theorem _root_.ContinuousMap.exists_pos_norm_sub_smul_lt_norm_of_inner_pos [CompactSpace K]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e w : C(K, F)) (he : e ≠ 0)
    (hw : ∀ x, ‖e x‖ = ‖e‖ → 0 < inner ℝ (e x) (w x)) :
    ∃ ε : ℝ, 0 < ε ∧ ‖e - ε • w‖ < ‖e‖ := by
  obtain ⟨ε, hε, h⟩ := e.exists_pos_forall_norm_sub_smul_lt_norm_of_inner_pos w he hw one_pos
    (β := 1)
  exact ⟨ε, hε, by simpa using h ε ⟨hε, le_rfl⟩ 1 fun _ ↦ by simp⟩

/-- If `w` has the sign of `e` at every point where `|e|` attains `‖e‖`, then a small step from `e`
in the direction of `-w` lowers the uniform norm: `‖e - ε • w‖ < ‖e‖` for some `ε > 0`. -/
theorem exists_pos_norm_sub_smul_lt_norm [CompactSpace K] {e w : C(K, ℝ)} (he : e ≠ 0)
    (hw : ∀ x, |e x| = ‖e‖ → 0 < e x * w x) : ∃ ε : ℝ, 0 < ε ∧ ‖e - ε • w‖ < ‖e‖ := by
  refine e.exists_pos_norm_sub_smul_lt_norm_of_inner_pos w he fun x hx ↦ ?_
  have h := hw x (by simpa only [Real.norm_eq_abs] using hx)
  simpa [Real.inner_apply, mul_comm] using h

/-- **Kolmogorov's criterion.** On a nonempty compact space `K`, an element `v` of a subspace `V`
of `C(K, ℝ)` is a best uniform approximation of `f` iff every `w ∈ V` satisfies
`(f - v) x * w x ≤ 0` at some extremal point `x` of `f - v`, a point where
`|(f - v) x| = ‖f - v‖`. -/
theorem norm_sub_eq_infDist_iff_forall_exists_mul_nonpos [CompactSpace K] [Nonempty K]
    {V : Submodule ℝ C(K, ℝ)} {f v : C(K, ℝ)} (hv : v ∈ V) :
    ‖f - v‖ = infDist f (V : Set C(K, ℝ)) ↔
      ∀ w ∈ V, ∃ x, |(f - v) x| = ‖f - v‖ ∧ (f - v) x * w x ≤ 0 := by
  refine ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hpos
    have he : f - v ≠ 0 := by
      rintro he
      obtain ⟨x⟩ := ‹Nonempty K›
      simpa [he] using hpos x (by simp [he])
    obtain ⟨ε, -, hε⟩ := exists_pos_norm_sub_smul_lt_norm he hpos
    have hmem : v + ε • w ∈ V := V.add_mem hv (V.smul_mem _ hw)
    have := infDist_le_dist_of_mem (x := f) hmem
    rw [dist_eq_norm, ← sub_sub, ← h] at this
    exact hε.not_ge this
  · refine le_antisymm ?_ ((infDist_le_dist_of_mem hv).trans_eq (dist_eq_norm f v))
    by_contra! hlt
    obtain ⟨u, hu, hfu⟩ := (infDist_lt_iff ⟨0, V.zero_mem⟩).1 hlt
    rw [dist_eq_norm] at hfu
    obtain ⟨x, hx, hxw⟩ := h (u - v) (V.sub_mem hu hv)
    -- `u - v = (f - v) - (f - u)` with `|(f - u) x| < |(f - v) x|`, so `(f - v) * (u - v) > 0`.
    have hfux : |(f - u) x| < ‖f - v‖ := ((f - u).abs_apply_le_norm x).trans_lt hfu
    have hux : (u - v) x = (f - v) x - (f - u) x := by simp
    rw [hux] at hxw
    exact (mul_sub_pos_of_abs_lt (hfux.trans_eq hx.symm)).not_ge hxw

/-- If every `w ∈ V` satisfies `e x * w x ≤ 0` at some extremal point `x` of `e`, then `0` lies in
the convex hull of the vectors `(e x * b j x)ⱼ`, `x` extremal, for any finite basis `b` of `V`. -/
private theorem zero_mem_convexHull_of_forall_exists_mul_nonpos [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} {ι : Type*} [Finite ι] (b : Basis ι ℝ V) {e : C(K, ℝ)}
    (h : ∀ w ∈ V, ∃ x, |e x| = ‖e‖ ∧ e x * w x ≤ 0) :
    (0 : ι → ℝ) ∈ convexHull ℝ ((fun x j ↦ e x * (b j : C(K, ℝ)) x) '' {x | |e x| = ‖e‖}) := by
  classical
  have := Fintype.ofFinite ι
  set φ : K → ι → ℝ := fun x j ↦ e x * (b j : C(K, ℝ)) x
  set S := φ '' {x | |e x| = ‖e‖}
  have hS : IsCompact S :=
    ((isClosed_eq (by fun_prop) continuous_const).isCompact).image (by fun_prop)
  by_contra h0
  obtain ⟨g, u, hg0, hgu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
    hS.convexHull.isClosed h0
  rw [map_zero] at hg0
  -- The separating functional `g` is evaluation against some `w ∈ V`.
  let w : C(K, ℝ) := ∑ j, g (fun k ↦ if j = k then 1 else 0) • (b j : C(K, ℝ))
  have hw : w ∈ V := V.sum_mem fun j _ ↦ V.smul_mem _ (b j).property
  obtain ⟨x, hx, hxw⟩ := h w hw
  have hgφ : g (φ x) = e x * w x := by
    have hg := LinearMap.pi_apply_eq_sum_univ (g : (ι → ℝ) →ₗ[ℝ] ℝ) (φ x)
    rw [ContinuousLinearMap.coe_coe] at hg
    rw [hg]
    simp only [w, φ, sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have := hgu (φ x) (subset_convexHull ℝ S ⟨x, hx, rfl⟩)
  linarith

/-- **The characterization of best approximation by extremal points.** On a nonempty compact space
`K`, an element `v` of a finite-dimensional subspace `V` of `C(K, ℝ)` is a best uniform
approximation of `f` iff there are a nonempty finite set `s` of at most `dim V + 1` extremal points
of `f - v` and positive weights `c x` such that `∑ x ∈ s, c x * (f - v) x * w x = 0` for every
`w ∈ V`. -/
theorem norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero [CompactSpace K] [Nonempty K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {f v : C(K, ℝ)} (hv : v ∈ V) :
    ‖f - v‖ = infDist f (V : Set C(K, ℝ)) ↔
      ∃ (s : Finset K) (c : K → ℝ), s.Nonempty ∧ s.card ≤ finrank ℝ V + 1 ∧
        (∀ x ∈ s, |(f - v) x| = ‖f - v‖ ∧ 0 < c x) ∧
        ∀ w ∈ V, ∑ x ∈ s, c x * (f - v) x * w x = 0 := by
  classical
  rw [norm_sub_eq_infDist_iff_forall_exists_mul_nonpos hv]
  refine ⟨fun h ↦ ?_, fun ⟨s, c, hs, _, hsc, hsum⟩ w hw ↦ ?_⟩
  swap
  · obtain ⟨x, hx, hxw⟩ := exists_le_of_sum_le hs (f := fun x ↦ c x * (f - v) x * w x)
      (g := fun _ ↦ 0) (by simp only [sum_const_zero]; exact (hsum w hw).le)
    refine ⟨x, (hsc x hx).1, ?_⟩
    rw [mul_assoc] at hxw
    exact nonpos_of_mul_nonpos_right hxw (hsc x hx).2
  set e := f - v
  set b := finBasis ℝ V
  -- `0` is in the convex hull of the vectors `φ x = (e x * b j x)ⱼ`, `x` extremal.
  set φ : K → Fin (finrank ℝ V) → ℝ := fun x j ↦ e x * (b j : C(K, ℝ)) x
  have h0 := zero_mem_convexHull_of_forall_exists_mul_nonpos b h
  -- By Carathéodory, `0` is a positive combination of affinely independent vectors `φ (p i)`.
  obtain ⟨ι, _, z, c, hzS, hz, hc, hc1, hcz⟩ := eq_pos_convex_span_of_mem_convexHull h0
  choose p hp hpz using fun i ↦ hzS (Set.mem_range_self i)
  have hpinj : Function.Injective p := fun i j hij ↦ hz.injective (by rw [← hpz, ← hpz, hij])
  have hcoord (j : Fin (finrank ℝ V)) : ∑ i, c i * (e (p i) * (b j : C(K, ℝ)) (p i)) = 0 := by
    simpa [← hpz, φ] using congrFun hcz j
  refine ⟨univ.image p, Function.extend p c 0, ?_, ?_, ?_, fun w hw ↦ ?_⟩
  · obtain ⟨i⟩ : Nonempty ι := by
      by_contra hι
      simp [not_nonempty_iff.1 hι] at hc1
    exact ⟨p i, mem_image_of_mem p (mem_univ i)⟩
  · rw [card_image_of_injective _ hpinj, card_univ]
    exact hz.card_le_finrank_succ.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans_eq (finrank_fin_fun ℝ)) 1)
  · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      hpinj.extend_apply]
    exact fun i ↦ ⟨hp i, hc i⟩
  · rw [sum_image fun i _ j _ hij ↦ hpinj hij]
    simp only [hpinj.extend_apply]
    have hw' : w = ∑ j, b.repr ⟨w, hw⟩ j • (b j : C(K, ℝ)) := by
      have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [hw']
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← mul_zero (b.repr ⟨w, hw⟩ j), ← hcoord j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end TauCeti
