/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Algebra.Order.Field.SquareGap
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.Deriv.AffineProfile
import TauCeti.Analysis.Calculus.FDeriv.RadialField
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth cutoffs for compact subsets

This module provides smooth, compactly supported cutoffs for compact subsets of a
finite-dimensional real normed space. The cutoff is equal to one on a neighborhood of the compact
set and has topological support in a prescribed open set, which is the localization step used for
compact exhaustions in domain arguments; between the sublevel sets `{ν ≤ a}` and `{ν ≥ b}` of a
continuous function with compact sublevel set `{ν ≤ a}` it gives a cutoff whose derivative vanishes
where `ν > b` (`IsCompact.exists_contDiff_cutoff_sublevel`), and its complement `1 - ψ` is a
cutoff onto `{ν ≥ b}` vanishing near `{ν ≤ a}` (`IsCompact.exists_contDiff_cutoff_superlevel`).
A compact set covered by open sets
carries a finite smooth partition of unity by nonnegative compactly supported functions, each with
topological support in a member of the cover, whose sum is at most one everywhere and one on the
compact set (`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`). Taking differences of
consecutive cutoffs along a compact exhaustion gives a nonnegative decomposition of unity of an
open set by compactly supported smooth functions, with partial sums at most one, together with
cutoffs equal to one on their supports which are locally finite in the open set
(`IsOpen.exists_contDiff_decomposition_cutoff`); this is the gluing device for global
approximation on a domain. Multiplying by a cutoff turns a
function which is `C^k` on an open set containing its support into a `C^k` function on the whole
space (`ContDiffOn.contDiff_smul_of_tsupport_subset`). In particular a function `C^k` on `U × G`
agrees, at positions near a compact subset of `U`, with a function `C^k` on the whole product
which keeps its periods in the second coordinate
(`ContDiffOn.exists_contDiff_eventually_eq_prod_univ`). On a set where the cutoff is one nearby the
`Lᵖ` norm of the derivative of a function is at most that of its cut-off version
(`TauCeti.eLpNorm_fderiv_restrict_le_of_subset_interior`), and a `C¹` cutoff supported in `P`
multiplies a map dominated with its derivative by a jet `J` into a map whose derivative is bounded
in `Lᵖ` by `J` on `P` (`TauCeti.eLpNorm_fderiv_smul_le_of_tsupport_subset`). Locally finite sums
of smooth functions are smooth (`Finset.contDiffAt_tsum_of_eventually_eq_zero`). In particular the
integer translates `(x, t) ↦ f (x, t + n)` of a compactly supported map are locally finite
(`TauCeti.exists_finset_eventually_eq_zero_add_intCast`), so its periodization `Σₙ f (x, t + n)`
is `C^k` when `f` is (`TauCeti.contDiff_tsum_add_intCast`); it has period one in `t`
(`TauCeti.periodic_tsum_add_intCast`), and when `f` is supported in `E × (0, 1)` it vanishes for
`x` outside a compact set and agrees with `f` near `E × (0, 1)`
(`TauCeti.exists_contDiff_periodic_eventuallyEq`). A compactly supported `C¹`
function is bounded and Hölder continuous with every exponent at most one
(`ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport`); for a `C³` function one constant
bounds it, its first two derivatives and their Hölder constants uniformly over all translates
(`ContDiff.exists_forall_holderWith_translate_and_norm_le_of_hasCompactSupport`). In particular,
for radii `ρ < R` the translates of one cutoff give cutoffs between `closedBall x₀ ρ` and
`ball x₀ R` about every centre `x₀` with such a common constant
(`TauCeti.exists_forall_contDiff_cutoff_holderWith_and_norm_le`).

The cutoff of a compact set also comes in a form that is eventually equal to one near every point
of the set (`IsCompact.exists_contDiff_cutoff_eventuallyEq_one`) and in a form whose value and
gradient are bounded by a common constant (`IsCompact.exists_contDiff_cutoff_with_bounds`; for a
given compactly supported `C¹` function, `ContDiff.exists_abs_le_and_norm_gradient_le`). Through a
continuous map `κ`, a compactly supported `φ` has such a cutoff `θ` with `θ ∘ κ = 1` near the
support of `φ` (`HasCompactSupport.exists_contDiff_eventually_comp_eq_one`). A bilinear
product `L (f x) (g x)` is globally `C^k` when `g` is supported inside an open set on which `f` and
`g` are `C^k` (`ContinuousLinearMap.contDiff_of_tsupport_subset_right`), and satisfies the usual
derivative rule when `g` is differentiable and `f` is differentiable on that set
(`ContinuousLinearMap.fderiv_of_tsupport_subset_right`). A compact set disjoint from a closed set
has a smooth compactly supported Urysohn function, equal to one exactly on the compact set and
vanishing on the closed one (`IsCompact.exists_contDiff_hasCompactSupport_eq_one_iff`).

It also provides radial cutoffs between two concentric closed balls of radii `r < R` whose gradient
is at most `c / (R - r)` and whose second derivative is at most `c / (R - r)²` for a universal
constant `c`, the quantitative form needed by iteration arguments over families of balls with
shrinking gaps; on a proper space the outer closed ball can be replaced by an open one, with compact
support (`TauCeti.exists_forall_contDiff_cutoff_ball`). With such a cutoff of small gradient, an
angle `θ` rising from `0` to `π / 2` across an annulus gives the IMS-type partition
`cos² θ + sin² θ = 1` with gradients at most a prescribed `ε`
(`TauCeti.exists_contDiff_angle_cutoff`). On the line, a smooth cutoff of the identity equals `s` on
`[-r, r]` and vanishes outside `(-R, R)` (`TauCeti.exists_contDiff_cutoff_id`); in any normed space
with smooth bumps, a smooth map into `ball x ε` is the identity on `closedBall x r` and constant
outside `ball x ε` (`TauCeti.exists_contDiff_cutoff_self`). On an inner product
space, a smooth, even, compactly supported cutoff equals one on the annulus `r ≤ ‖ξ‖ ≤ R` and
vanishes on the ball of radius `r / 2` (`TauCeti.exists_contDiff_cutoff_annulus`). Smooth plateaus
supported in `[c - r - 1, c + r + 1]` have `L²` mass at least `2 r` and derivative energy bounded
independently of `c` and `r` (`TauCeti.exists_forall_contDiff_plateau`). The squared gradient of a
function supported in a closed ball with bounded gradient there has integral at most the squared
bound times the volume of the ball
(`TauCeti.setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall`).

On a finite-dimensional real normed space, for a constant `C` depending only on the space, every
ball of radius `r` has a cutoff that is one on it and zero beyond radius `2 r`, with derivative of
norm at most `C r⁻¹` (`TauCeti.exists_cutoff_fderiv_bound`); on the balls of radius `n + 1` these
form smooth compactly supported cutoffs tending to one pointwise with derivatives of norm
`O(1 / n)` (`TauCeti.exists_expanding_cutoff`). On the line, such cutoffs equal to one on
`[-(n + 1), n + 1]` have derivatives bounded by `C (1 + |s|)⁻¹` uniformly in `n`
(`TauCeti.exists_expanding_cutoff_abs_deriv_le`). For a cutoff `χ` equal to one on the
closed ball of radius `R` and zero beyond radius `2 R`, with `‖Dχ‖ ≤ A` everywhere, and data `u`
with `‖x‖ ‖u x‖ ≤ M` for `R ≤ ‖x‖ ≤ 2 R` and `0 ≤ M`, the product `‖Dχ x‖ ‖u x‖` is at most
`A (M / R)` on the closed ball of radius `2 R` and vanishes outside it
(`TauCeti.norm_fderiv_mul_norm_le_indicator`).

Finally, the space-time cut-offs `(t, x) ↦ χ (s • x) * φ (t, x)` of a function `φ` vanishing outside
a time interval, for a bump `χ` and a small scale `s`, have compact support
(`ContDiffBump.hasCompactSupport_cutoff_mul`). Where `φ` is differentiable at `q`, the derivative
at `q` applied to `(1, w)` is `χ (s • q.2) * φ' (1, w) + φ q * χ' (s • w)`
(`ContDiffBump.fderiv_cutoff_mul_apply`, for cut-offs `p ↦ χ (s • A p) * φ p` with any continuous
linear map `A`), where `φ'` and `χ'` are the derivatives at `q` and at `s • q.2`. For `‖s‖ ≤ 1` and
bounds `C`, `B`, `D` on `‖φ'‖`, `‖φ q‖` and `‖χ'‖`, this expression, which is defined without any
differentiability, has norm at most `(C + B * D) * (1 + ‖w‖)`
(`ContDiffBump.norm_cutoff_fderiv_le`). With `φ' (1, w)` and `φ q` replaced by arbitrary reals
`c` and `d`, it tends to `c` as `s → 0` (`ContDiffBump.tendsto_cutoff_fderiv_add`). If only an upper
bound `l` on the derivative of `φ` in one direction is known, the derivative of the cut-off in this
direction is at most `max l 0` plus an error of order `s`
(`ContDiffBump.fderiv_cutoff_mul_apply_le`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- A compact set contained in an open set admits a smooth cutoff equal to one on a neighborhood
of the compact set.

The cutoff takes values in `[0, 1]`, has compact support, and its topological support is contained
in the prescribed open set. -/
theorem _root_.IsCompact.exists_contDiff_cutoff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        K ⊆ interior (ψ ⁻¹' {1}) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U := by
  obtain ⟨L, hL, hL_closed, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨f, hfK, hfL, hf_range⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (modelWithCornersSelf ℝ E)
      hK.isClosed hKL (n := (⊤ : ℕ∞))
  let ψ : E → ℝ := f
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact f.contMDiff.contDiff
  have hψ_eq_one_nhds : K ⊆ interior (ψ ⁻¹' {1}) := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_nhdsSet_iff_forall.mp hfK x hx
  have hψ_support : support ψ ⊆ L := by
    intro x hx
    by_contra hnot
    exact hx (hfL x hnot)
  have hψ_compact : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hL hψ_support
  have hψ_tsupp : tsupport ψ ⊆ U := by
    rw [tsupport]
    exact (closure_minimal hψ_support hL_closed).trans hLU
  have hψ_range : range ψ ⊆ Icc 0 1 := by
    rintro y ⟨x, rfl⟩
    exact hf_range x
  exact ⟨ψ, hψ_smooth, hψ_range, hψ_eq_one_nhds, hψ_compact, hψ_tsupp⟩

/-- A compact set contained in an open set admits a smooth cutoff that is eventually equal to one
near every point of the compact set: the form of `IsCompact.exists_contDiff_cutoff` that is used
pointwise.

The cutoff takes values in `[0, 1]`, has compact support, and its topological support is contained
in the prescribed open set. -/
theorem _root_.IsCompact.exists_contDiff_cutoff_eventuallyEq_one [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U := by
  obtain ⟨ψ, hψ, hr, h1, hc, hs⟩ := hK.exists_contDiff_cutoff hU hKU
  exact ⟨ψ, hψ, hr, fun x hx => mem_interior_iff_mem_nhds.1 (h1 hx), hc, hs⟩

/-- **A cutoff seen through a continuous map.** For a compactly supported `φ` on `X` and a
continuous `κ : X → E`, there is a smooth compactly supported `θ` on `E` with `θ ∘ κ = 1` near
every point of the support of `φ`: a function on `E` that is composed with `κ` and multiplied by
`φ` may be cut off by `θ`. -/
theorem _root_.HasCompactSupport.exists_contDiff_eventually_comp_eq_one [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X α : Type*} [TopologicalSpace X] [Zero α] {φ : X → α}
    (hφ : HasCompactSupport φ) {κ : X → E} (hκ : Continuous κ) :
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      ∀ x ∈ tsupport φ, ∀ᶠ x' in 𝓝 x, θ (κ x') = 1 := by
  obtain ⟨θ, hθ, -, hθ1, hθc, -⟩ :=
    (hφ.isCompact.image hκ).exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  exact ⟨θ, hθ, hθc, fun x hx ↦ (hκ.tendsto x).eventually (hθ1 _ (mem_image_of_mem κ hx))⟩

/-- **A smooth Urysohn function for a compact set.** If the compact set `s` is disjoint from the
closed set `t`, there is a compactly supported `C^n` function with values in `[0, 1]` that is equal
to `1` exactly on `s` and vanishes on `t`. -/
theorem _root_.IsCompact.exists_contDiff_hasCompactSupport_eq_one_iff [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {s t : Set E} (hs : IsCompact s) (ht : IsClosed t)
    (hst : Disjoint s t) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ HasCompactSupport f ∧ range f ⊆ Icc 0 1 ∧
      (∀ y, y ∈ s ↔ f y = 1) ∧ ∀ y ∈ t, f y = 0 := by
  obtain ⟨f, hf, hfr, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    (Metric.isOpen_thickening.inter ht.isOpen_compl) hs.isClosed
    (subset_inter (Metric.self_subset_thickening one_pos s) hst.subset_compl_right)
  refine ⟨f, hf, HasCompactSupport.intro (hs.cthickening (r := 1)) fun y hy => ?_, hfr, hf1,
    fun y hy => ?_⟩
  · rw [← notMem_support, hfs]
    exact fun h => hy (Metric.thickening_subset_cthickening 1 s h.1)
  · rw [← notMem_support, hfs]
    exact fun h => h.2 hy

/-- **A cutoff between concentric balls with bounded derivatives.** For `r < R` there is a smooth
`χ` with topological support in `ball 0 R`, equal to `1` near every point of `closedBall 0 r`,
whose derivatives of order at most `N` are bounded everywhere by a single constant `D`. -/
theorem exists_contDiff_cutoff_closedBall_ball_with_bounds [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ) {r R : ℝ} (hrR : r < R) :
    ∃ χ : E → ℝ, ∃ D : ℝ, 0 ≤ D ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Metric.ball 0 R ∧
      (∀ x ∈ Metric.closedBall 0 r, χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχs⟩ :=
    (isCompact_closedBall (0 : E) r).exists_contDiff_cutoff_eventuallyEq_one Metric.isOpen_ball
      (Metric.closedBall_subset_ball hrR)
  -- The derivatives are bounded on the compact support and vanish off it.
  have hχn : ContDiffOn ℝ N χ univ := (hχ.of_le (by simp)).contDiffOn
  obtain ⟨D, hD, hDb⟩ := hχn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ hχc.isCompact (subset_univ _)
  refine ⟨χ, D, hD, hχ, hχs, hχ1, fun j hj x ↦ ?_⟩
  by_cases hx : x ∈ tsupport χ
  · exact hDb j (by exact_mod_cast hj) x hx
  · rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (tsupport_iteratedFDeriv_subset j hx'),
      norm_zero]
    exact hD

/-- **A cutoff between sublevel sets.** Let `ν : E → ℝ` be continuous with compact sublevel set
`{ν ≤ a}`, and let `a < b`. There is a smooth function `ψ` with values in `[0, 1]`, equal to `1`
near every point where `ν ≤ a` and to `0` near every point where `ν ≥ b`, whose derivative
vanishes wherever `ν > b`. -/
theorem _root_.IsCompact.exists_contDiff_cutoff_sublevel [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : E → ℝ} {a b : ℝ} (hK : IsCompact {x | ν x ≤ a}) (hν : Continuous ν) (hab : a < b) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧
      (∀ x, ν x ≤ a → ψ =ᶠ[𝓝 x] 1) ∧ (∀ x, b ≤ ν x → ψ =ᶠ[𝓝 x] 0) ∧
        ∀ x, b < ν x → fderiv ℝ ψ x = 0 := by
  obtain ⟨ψ, hψ, hψ01, hψ1, -, hψU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one
    (isOpen_lt hν continuous_const) fun x (hx : ν x ≤ a) ↦ (show ν x < b from hx.trans_lt hab)
  -- Points with `ν ≥ b` lie outside the support of `ψ`.
  have hψ0 (x : E) (hx : b ≤ ν x) : ψ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ (hψU h : ν x < b).not_ge hx
  refine ⟨ψ, hψ, fun x ↦ hψ01 (mem_range_self x), hψ1, hψ0, fun x hx ↦ ?_⟩
  rw [(hψ0 x hx.le).fderiv_eq]
  simp

/-- **A cutoff between superlevel sets.** Let `ν : E → ℝ` be continuous with compact sublevel set
`{ν ≤ a}`, and let `a < b`. There is a smooth function `β` with values in `[0, 1]`, equal to `0`
near every point where `ν ≤ a` and to `1` near every point where `ν ≥ b`, whose derivative
vanishes wherever `ν > b`. It is `1 - ψ` for the cutoff `ψ` of
`IsCompact.exists_contDiff_cutoff_sublevel`. -/
theorem _root_.IsCompact.exists_contDiff_cutoff_superlevel [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ν : E → ℝ} {a b : ℝ} (hK : IsCompact {x | ν x ≤ a})
    (hν : Continuous ν) (hab : a < b) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      (∀ x, ν x ≤ a → β =ᶠ[𝓝 x] 0) ∧ (∀ x, b ≤ ν x → β =ᶠ[𝓝 x] 1) ∧
        ∀ x, b < ν x → fderiv ℝ β x = 0 := by
  obtain ⟨ψ, hψ, hψ01, hψ1, hψ0, hψK⟩ := hK.exists_contDiff_cutoff_sublevel hν hab
  refine ⟨fun x ↦ 1 - ψ x, contDiff_const.sub hψ,
    fun x ↦ ⟨by simp [(hψ01 x).2], by simp [(hψ01 x).1]⟩,
    fun x hx ↦ (hψ1 x hx).mono fun y h ↦ by simp [h],
    fun x hx ↦ (hψ0 x hx).mono fun y h ↦ by simp [h], fun x hx ↦ ?_⟩
  rw [fderiv_const_sub, hψK x hx, neg_zero]

/-- **A finite smooth partition of unity on a compact set.** A compact subset `K` of a
finite-dimensional real normed space covered by open sets `U i` carries smooth, compactly
supported, nonnegative functions `χ i`, subordinate to the cover (`tsupport (χ i) ⊆ U i`), and a
finite set `s` of indices such that `∑ i ∈ s, χ i` is at most one everywhere and equal to one on
`K`. -/
theorem _root_.IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {K : Set E} {U : ι → Set E} (hK : IsCompact K)
    (hU : ∀ i, IsOpen (U i)) (hKU : K ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (χ : ι → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U i) ∧
      (∀ i x, 0 ≤ χ i x) ∧ (∀ x, ∑ i ∈ s, χ i x ≤ 1) ∧ ∀ x ∈ K, ∑ i ∈ s, χ i x = 1 := by
  classical
  -- Shrink the cover into a ball around `K`, so that the functions have compact support.
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ E)
    hK.isClosed (fun i => U i ∩ Metric.ball 0 r) (fun i => (hU i).inter Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ((mem_iUnion.1 (hKU hx)).imp fun _ hi => ⟨hi, hr hx⟩)
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hK
  refine ⟨hfin.toFinset, fun i => ρ i, fun i => ⟨(ρ i).contMDiff.contDiff, ?_,
    (hρ i).trans inter_subset_left⟩, ρ.nonneg, fun x => ?_, fun x hx => ?_⟩
  · exact (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport _)
      ((hρ i).trans (inter_subset_right.trans Metric.ball_subset_closedBall))
  · calc ∑ i ∈ hfin.toFinset, ρ i x ≤ ∑ i ∈ hfin.toFinset ∪ ρ.finsupport x, ρ i x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun i _ _ => ρ.nonneg i x
      _ = ∑ᶠ i, ρ i x := (finsum_eq_sum_of_support_subset _ <| by
          rw [← ρ.coe_finsupport]
          exact Finset.coe_subset.2 Finset.subset_union_right).symm
      _ ≤ 1 := ρ.sum_le_one x
  · refine ρ.toPartitionOfUnity.sum_finsupport' hx fun i hi => ?_
    rw [PartitionOfUnity.mem_finsupport] at hi
    exact hfin.mem_toFinset.2 ⟨x, hi, hx⟩

/-- **Splitting a function by a finite smooth partition of unity.** Let `f` be `C^n` at every point
of a compact set `K` covered by open sets `U i`. Then near every point of `K` the function `f` is a
finite sum of functions `w i`, compactly supported in `U i` and `C^n` at every point of `K`. -/
theorem _root_.IsCompact.exists_contDiffAt_tsupport_subset_finset_sum_eventuallyEq
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞} {K : Set E} {U : ι → Set E} {f : E → F} (hK : IsCompact K)
    (hU : ∀ i, IsOpen (U i)) (hKU : K ⊆ ⋃ i, U i) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ (s : Finset ι) (w : ι → E → F),
      (∀ i, HasCompactSupport (w i) ∧ tsupport (w i) ⊆ U i ∧ ∀ x ∈ K, ContDiffAt ℝ n (w i) x) ∧
      ∀ x ∈ K, (fun y ↦ ∑ i ∈ s, w i y) =ᶠ[𝓝 x] f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨K', hK', hKK', hKU'⟩ := exists_compact_between hK (isOpen_iUnion hU) hKU
  obtain ⟨s, χ, hχ, -, -, hχ1⟩ := hK'.exists_contDiff_tsupport_subset_finset_sum_eq_one hU hKU'
  refine ⟨s, fun i y ↦ χ i y • f y, fun i ↦ ⟨(hχ i).2.1.smul_right,
    (tsupport_smul_subset_left _ _).trans (hχ i).2.2,
    fun x hx ↦ ((hχ i).1.contDiffAt.of_le (by exact_mod_cast le_top)).smul (hf x hx)⟩,
    fun x hx ↦ ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 (hKK' hx)] with y hy
  rw [← Finset.sum_smul, hχ1 y hy, one_smul]

/-- A compact set contained in an open set admits a smooth cutoff whose value and gradient are
bounded by a common nonnegative constant. -/
theorem _root_.IsCompact.exists_contDiff_cutoff_with_bounds [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ, ∃ M : ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        K ⊆ interior (ψ ⁻¹' {1}) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
          0 ≤ M ∧ (∀ x, |ψ x| ≤ M) ∧ ∀ x, ‖∇ ψ x‖ ≤ M := by
  obtain ⟨ψ, hψ, hψ_range, hψ_one_nhds, hψ_cpt, hψ_ts⟩ :=
    hK.exists_contDiff_cutoff hU hKU
  have hψ_mem : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => hψ_range (mem_range_self x)
  obtain ⟨C, hC⟩ := (hψ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((hψ_cpt.fderiv ℝ).norm)
  let M : ℝ := max 1 C
  have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans (le_max_left _ _)
  have hψM : ∀ x, |ψ x| ≤ M := fun x => by
    rw [abs_of_nonneg (hψ_mem x).1]
    exact (hψ_mem x).2.trans (le_max_left _ _)
  have hgradψM : ∀ x, ‖∇ ψ x‖ ≤ M := fun x => by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (hC ⟨x, rfl⟩).trans (le_max_right _ _)
  exact ⟨ψ, M, hψ, hψ_range, hψ_one_nhds, hψ_cpt, hψ_ts, hM0, hψM, hgradψM⟩

/-- A compactly supported `C¹` function and its gradient are bounded by a common nonnegative
constant. -/
theorem _root_.ContDiff.exists_abs_le_and_norm_gradient_le [InnerProductSpace ℝ E]
    [CompleteSpace E] {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcpt : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |ψ x| ≤ M) ∧ ∀ x, ‖∇ ψ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt.norm
  obtain ⟨D, hD⟩ := (hψ.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hcpt.fderiv ℝ).norm
  refine ⟨max 0 (max C D), le_max_left _ _, fun x => ?_, fun x => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hC ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (hD ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A bilinear product is globally `C^k` when both factors are locally `C^k` on an open set
containing the topological support of the second factor. The first factor is unrestricted
outside that open set. -/
theorem _root_.ContinuousLinearMap.contDiff_of_tsupport_subset_right {𝕜 A B G : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {k : WithTop ℕ∞}
    (L : A →L[𝕜] B →L[𝕜] G) {f : E → A} {g : E → B} {s : Set E}
    (hf : ContDiffOn 𝕜 k f s) (hg : ContDiffOn 𝕜 k g s) (hs : IsOpen s)
    (hgs : tsupport g ⊆ s) : ContDiff 𝕜 k (fun x => L (f x) (g x)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ s
  · exact L.isBoundedBilinearMap.contDiff.contDiffAt.comp x
      ((hf.contDiffAt (hs.mem_nhds hx)).prodMk (hg.contDiffAt (hs.mem_nhds hx)))
  · have h0 : (fun x => L (f x) (g x)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hgs h)] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The usual bilinear derivative rule holds globally when the second factor `g` is
differentiable everywhere and supported inside the open set `s` where the first factor `f` is
differentiable. Outside `s` all terms vanish. -/
theorem _root_.ContinuousLinearMap.fderiv_of_tsupport_subset_right {𝕜 A B G : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (L : A →L[𝕜] B →L[𝕜] G) {f : E → A} {g : E → B} {s : Set E}
    (hf : DifferentiableOn 𝕜 f s) (hg : Differentiable 𝕜 g) (hs : IsOpen s)
    (hgs : tsupport g ⊆ s) (x : E) :
    fderiv 𝕜 (fun y => L (f y) (g y)) x =
      L.precompR E (f x) (fderiv 𝕜 g x) + L.precompL E (fderiv 𝕜 f x) (g x) := by
  by_cases hx : x ∈ s
  · exact L.fderiv_of_bilinear ((hf x hx).differentiableAt (hs.mem_nhds hx)) (hg x)
  · have hnot : x ∉ tsupport g := fun h => hx (hgs h)
    have h0 : (fun y => L (f y) (g y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with y hy
      simp [hy]
    rw [h0.fderiv_eq, fderiv_of_notMem_tsupport 𝕜 hnot,
      image_eq_zero_of_notMem_tsupport hnot]
    simp

/-- A product `ψ • g` is `C^k` on the whole space when `ψ` and `g` are `C^k` on an open set `s`
containing the topological support of `ψ`: this is how a cutoff `ψ` globalizes a function given
on `s`. -/
theorem _root_.ContDiffOn.contDiff_smul_of_tsupport_subset {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : WithTop ℕ∞} {ψ : E → 𝕜} {g : E → F} {s : Set E}
    (hg : ContDiffOn 𝕜 k g s) (hs : IsOpen s) (hψ : ContDiffOn 𝕜 k ψ s)
    (hψs : tsupport ψ ⊆ s) : ContDiff 𝕜 k (fun x => ψ x • g x) :=
  contDiffOn_univ.1 <| TauCeti.contDiffOn_smul_of_tsupport_subset hψ
    (hg.mono Set.inter_subset_right) hs hψs

/-- A function `C^k` on `U ×ˢ univ`, for an open set `U`, agrees with a function `C^k` on the
whole product at every point `(y, η)` with `y` near a compact set `K ⊆ U`, for all `η`. The
function on the whole product keeps every period of `f` in `η`. -/
theorem _root_.ContDiffOn.exists_contDiff_eventually_eq_prod_univ [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞} {f : E × G → F} {K U : Set E}
    (hf : ContDiffOn ℝ k f (U ×ˢ univ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : E × G → F, ContDiff ℝ k g ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ η, g (y, η) = f (y, η)) ∧
      ∀ T : G, (∀ y, Function.Periodic (fun η => f (y, η)) T) →
        ∀ y, Function.Periodic (fun η => g (y, η)) T := by
  obtain ⟨ψ, hψ, -, hψone, -, hψU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hψU' : tsupport (fun p : E × G => ψ p.1) ⊆ U ×ˢ univ :=
    (tsupport_comp_subset_preimage ψ continuous_fst).trans fun _ hx => ⟨hψU hx, mem_univ _⟩
  refine ⟨fun p => ψ p.1 • f p, hf.contDiff_smul_of_tsupport_subset (hU.prod isOpen_univ)
    ((hψ.of_le (by simp)).comp contDiff_fst).contDiffOn hψU', fun x hx => ?_,
    fun T hT y η => congrArg (ψ y • ·) (hT y η)⟩
  filter_upwards [hψone x hx] with y hy η
  rw [hy, one_smul]

/-- On a measurable set `K` where the cutoff `χ` is one nearby, `D u = D (χ u)`, so the `Lᵖ` norm
of `D u` on `K` is at most that of `D (χ u)` on the whole space. -/
theorem eLpNorm_fderiv_restrict_le_of_subset_interior [NormedSpace ℝ E] [MeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : MeasureTheory.Measure E}
    {χ : E → ℝ} {u : E → F} {K : Set E} (hK : MeasurableSet K)
    (hKχ : K ⊆ interior (χ ⁻¹' {1})) (p : ENNReal) :
    MeasureTheory.eLpNorm (fderiv ℝ u) p (μ.restrict K) ≤
      MeasureTheory.eLpNorm (fderiv ℝ fun y ↦ χ y • u y) p μ := by
  have heq : fderiv ℝ u =ᵐ[μ.restrict K] fderiv ℝ fun y ↦ χ y • u y := by
    refine MeasureTheory.ae_restrict_of_forall_mem hK fun z hz ↦ ?_
    refine (Filter.EventuallyEq.fderiv_eq ?_).symm
    filter_upwards [isOpen_interior.mem_nhds (hKχ hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy
    simp [hy1]
  rw [MeasureTheory.eLpNorm_congr_ae heq]
  exact MeasureTheory.eLpNorm_mono_measure _ MeasureTheory.Measure.restrict_le_self

open MeasureTheory in
/-- **The derivative of a cut-off map in `Lᵖ`.** Let `χ` be a `C¹` cutoff with `|χ| ≤ 1` and
`‖Dχ‖ ≤ C` whose topological support lies in a measurable set `P`, and let `u` be a `C¹` map
dominated by a jet `J`, in the sense that `‖u‖ ≤ ‖J‖` and `‖Du‖ ≤ c ‖J‖`. Then the derivative of
`χ u` is bounded in `Lᵖ(μ)` by `C + c` times the `Lᵖ(P)` norm of `J`. -/
theorem eLpNorm_fderiv_smul_le_of_tsupport_subset [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] {μ : Measure E} {χ : E → ℝ} {C c : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ1 : ∀ x, |χ x| ≤ 1) (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) {P : Set E}
    (hP : MeasurableSet P) (hχP : tsupport χ ⊆ P) {u : E → F} (hu : ContDiff ℝ 1 u) {J : E → G}
    (hJ : ∀ x, ‖u x‖ ≤ ‖J x‖) (hdJ : ∀ x, ‖fderiv ℝ u x‖ ≤ c * ‖J x‖) (p : ENNReal) :
    eLpNorm (fderiv ℝ fun x ↦ χ x • u x) p μ ≤
      ENNReal.ofReal (C + c) * eLpNorm J p (μ.restrict P) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hpt : ∀ x, ‖fderiv ℝ (fun x ↦ χ x • u x) x‖ ≤ (C + c) * ‖P.indicator J x‖ := by
    intro x
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx,
        fderiv_fun_smul (hχ.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
      calc _ ≤ ‖χ x‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ χ x‖ * ‖u x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ 1 * (c * ‖J x‖) + C * ‖J x‖ := by
            gcongr
            exacts [(Real.norm_eq_abs _).trans_le (hχ1 x), hdJ x, hC x, hJ x]
        _ = (C + c) * ‖J x‖ := by ring
    · have h0 : (fun x ↦ χ x • u x) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hχP h)] with y hy
        simp [hy]
      rw [h0.fderiv_eq, indicator_of_notMem hx]
      simp
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hP.nullMeasurableSet]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hχ.smul hu).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (Filter.Eventually.of_forall hpt) p

/-- A compactly supported `C¹` function is bounded, and Hölder continuous with every exponent
`α ≤ 1`, with one constant `C` for both: it is Lipschitz and of bounded oscillation. -/
theorem _root_.ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C α φ ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hB' (x : E) : ‖φ x‖ ≤ (2 * B.toNNReal : ℝ≥0) := by
    push_cast
    linarith [hB x, Real.le_coe_toNNReal B, B.toNNReal.coe_nonneg]
  have h₀ : HolderWith (2 * B.toNNReal) 0 φ := fun x y => by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    push_cast
    linarith [dist_le_norm_add_norm (φ x) (φ y), hB x, hB y, Real.le_coe_toNNReal B]
  exact ⟨_, h₀.of_le_of_le (holderWith_one.2 hK) zero_le hα,
    fun x => (hB' x).trans (by exact_mod_cast le_max_left _ _)⟩

/-- A compactly supported `C³` function has one constant `Z` which bounds it and its first and
second derivatives, together with their `α`-Hölder constants for an exponent `α ≤ 1`, for all of
its translates `x ↦ φ (x - x₀)` at once. -/
theorem _root_.ContDiff.exists_forall_holderWith_translate_and_norm_le_of_hasCompactSupport
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ Z : ℝ≥0, ∀ x₀ : E,
      (HolderWith Z α (fun x => φ (x - x₀)) ∧
        HolderWith Z α (fderiv ℝ fun x => φ (x - x₀)) ∧
        HolderWith Z α (fderiv ℝ (fderiv ℝ fun x => φ (x - x₀)))) ∧
      ∀ x, ‖φ (x - x₀)‖ ≤ Z ∧ ‖fderiv ℝ (fun x => φ (x - x₀)) x‖ ≤ Z ∧
        ‖fderiv ℝ (fderiv ℝ fun x => φ (x - x₀)) x‖ ≤ Z := by
  obtain ⟨C₀, h₀, b₀⟩ :=
    (hφ.of_le (by norm_num)).exists_holderWith_and_norm_le_of_hasCompactSupport hc hα
  obtain ⟨C₁, h₁, b₁⟩ := ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport
    (hφ.fderiv_right (m := 1) (by norm_num)) (hc.fderiv (𝕜 := ℝ)) hα
  obtain ⟨C₂, h₂, b₂⟩ := ((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    le_rfl).exists_holderWith_and_norm_le_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)) hα
  refine ⟨C₀ + C₁ + C₂, fun x₀ => ?_⟩
  have hD1 : fderiv ℝ (fun x => φ (x - x₀)) = fun x => fderiv ℝ φ (x - x₀) :=
    funext fun _ => fderiv_comp_sub x₀
  have hD2 : fderiv ℝ (fderiv ℝ fun x => φ (x - x₀)) =
      fun x => fderiv ℝ (fderiv ℝ φ) (x - x₀) := by
    rw [hD1]
    exact funext fun _ => fderiv_comp_sub x₀
  have hle₀ : C₀ ≤ C₀ + C₁ + C₂ := le_add_right (le_add_right le_rfl)
  have hle₁ : C₁ ≤ C₀ + C₁ + C₂ := le_add_right le_add_self
  have hle₂ : C₂ ≤ C₀ + C₁ + C₂ := le_add_self
  rw [hD2, hD1]
  -- Translation preserves extended distances.
  exact ⟨⟨fun x y => by simpa only [edist_sub_right] using (h₀.mono hle₀) (x - x₀) (y - x₀),
    fun x y => by simpa only [edist_sub_right] using (h₁.mono hle₁) (x - x₀) (y - x₀),
    fun x y => by simpa only [edist_sub_right] using (h₂.mono hle₂) (x - x₀) (y - x₀)⟩, fun x =>
    ⟨(b₀ _).trans (by exact_mod_cast hle₀), (b₁ _).trans (by exact_mod_cast hle₁),
      (b₂ _).trans (by exact_mod_cast hle₂)⟩⟩

/-- For radii `ρ < R` and an exponent `α ≤ 1` there are smooth cutoffs `ζ x₀`, one about every
centre `x₀`, each equal to one on a neighbourhood of `closedBall x₀ ρ` and supported in
`ball x₀ R`, with one constant `Z` which bounds all of them and their first two derivatives,
together with their `α`-Hölder constants. They are the translates of one cutoff about the origin. -/
theorem exists_forall_contDiff_cutoff_holderWith_and_norm_le [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ R : ℝ} (hρR : ρ < R) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ (ζ : E → E → ℝ) (Z : ℝ≥0), ∀ x₀ : E, ContDiff ℝ ∞ (ζ x₀) ∧
      Metric.closedBall x₀ ρ ⊆ interior (ζ x₀ ⁻¹' {1}) ∧ tsupport (ζ x₀) ⊆ Metric.ball x₀ R ∧
      (HolderWith Z α (ζ x₀) ∧ HolderWith Z α (fderiv ℝ (ζ x₀)) ∧
        HolderWith Z α (fderiv ℝ (fderiv ℝ (ζ x₀)))) ∧
      ∀ x, ‖ζ x₀ x‖ ≤ Z ∧ ‖fderiv ℝ (ζ x₀) x‖ ≤ Z ∧ ‖fderiv ℝ (fderiv ℝ (ζ x₀)) x‖ ≤ Z := by
  obtain ⟨ζ₀, hζ₀, -, hζ₀1, hζ₀c, hζ₀s⟩ := (isCompact_closedBall (0 : E) ρ).exists_contDiff_cutoff
    Metric.isOpen_ball (Metric.closedBall_subset_ball hρR)
  obtain ⟨Z, hZ⟩ :=
    (hζ₀.of_le (by norm_cast)).exists_forall_holderWith_translate_and_norm_le_of_hasCompactSupport
      hζ₀c hα
  refine ⟨fun x₀ x => ζ₀ (x - x₀), Z, fun x₀ => ⟨hζ₀.comp (contDiff_id.sub contDiff_const),
    fun x hx => ?_, fun x hx => ?_, hZ x₀⟩⟩
  · exact preimage_interior_subset_interior_preimage (continuous_id.sub continuous_const)
      (hζ₀1 (by simpa [dist_eq_norm] using hx))
  · simpa [dist_eq_norm] using hζ₀s (tsupport_comp_subset_preimage ζ₀
      (continuous_id.sub continuous_const) hx)

/-- A compact-exhaustion term in an open set admits a smooth cutoff supported in the interior of
the next term. In infinite dimension compact sets have empty interior (Riesz), so every term of
the exhaustion is empty and the zero function is such a cutoff. -/
theorem _root_.CompactExhaustion.exists_contDiff_cutoff [NormedSpace ℝ E]
    {Omega : Opens E} (K : CompactExhaustion Omega) (n : ℕ) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        (Subtype.val : Omega → E) '' K n ⊆ interior (ψ ⁻¹' {1}) ∧
        HasCompactSupport ψ ∧
          tsupport ψ ⊆ (Subtype.val : Omega → E) '' interior (K (n + 1)) := by
  have hK : IsCompact ((Subtype.val : Omega → E) '' K n) :=
    (K.isCompact n).image continuous_subtypeVal
  have hU : IsOpen ((Subtype.val : Omega → E) '' interior (K (n + 1))) :=
    Omega.isOpen.isOpenMap_subtypeVal _ isOpen_interior
  have hKU :
      (Subtype.val : Omega → E) '' K n ⊆ (Subtype.val : Omega → E) '' interior (K (n + 1)) :=
    image_mono (K.subset_interior_succ n)
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- A point of `K n` would have the compact neighbourhood `K (n + 1)` in `E`.
    refine ⟨0, contDiff_const, by simp, fun _ hx => absurd ?_ hE,
      HasCompactSupport.zero, by simp⟩
    exact FiniteDimensional.of_totallyBounded_nhds ℝ (hU.mem_nhds (hKU hx))
      (((K.isCompact (n + 1)).image continuous_subtypeVal).totallyBounded.subset
        (image_mono interior_subset))
  exact hK.exists_contDiff_cutoff hU hKU

/-- Prepending the zero function to a sequence of cutoffs `eta n`, where `eta n` is one near `L n`
and supported in `V (n + 1)`, gives cutoffs `eta' n` that are one near `L m` for every `m < n` and
supported in `V n`. -/
private theorem exists_cutoffs_shift [NormedSpace ℝ E] {L V : ℕ → Set E} {eta : ℕ → E → ℝ}
    (heta : ∀ n, ContDiff ℝ ∞ (eta n)) (heta_range : ∀ n, range (eta n) ⊆ Icc 0 1)
    (heta_one : ∀ n, L n ⊆ interior (eta n ⁻¹' {1})) (heta_cpt : ∀ n, HasCompactSupport (eta n))
    (heta_ts : ∀ n, tsupport (eta n) ⊆ V (n + 1)) (hLmono : Monotone L) :
    ∃ eta' : ℕ → E → ℝ, eta' 0 = 0 ∧ (∀ n, ContDiff ℝ ∞ (eta' n)) ∧
      (∀ n, HasCompactSupport (eta' n)) ∧ (∀ n x, eta' n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (eta' n) ⊆ V n) ∧ ∀ m n, m < n → L m ⊆ interior (eta' n ⁻¹' {1}) := by
  refine ⟨fun n => Nat.casesOn n 0 eta, rfl, fun n => ?_, fun n => ?_, fun n x => ?_,
    fun n => ?_, fun m n hmn => ?_⟩
  · cases n
    exacts [contDiff_const, heta _]
  · cases n
    exacts [HasCompactSupport.zero, heta_cpt _]
  · cases n
    exacts [by simp, heta_range _ (mem_range_self x)]
  · cases n
    · simp
    · exact heta_ts _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    exact (hLmono (by omega)).trans (heta_one (m + k))

/-- A point in the interior of the preimage of `{1}` is mapped to `1`. -/
private theorem eq_one_of_mem_interior {X : Type*} [TopologicalSpace X] {f : X → ℝ} {y : X}
    (h : y ∈ interior (f ⁻¹' {1})) : f y = 1 := by
  simpa only [mem_preimage, mem_singleton_iff] using interior_subset h

/-- Differences `zeta j = eta' (j + 1) - eta' j` of cutoffs `eta' n`, where `eta' 0 = 0` and
`eta' n` is one near `L m` for `m < n` and supported in `V n`, are smooth, compactly supported and
nonnegative, telescope to `eta' N`, and have support in `V (j + 1)` away from `L (j - 1)`. -/
private theorem exists_telescoping_cutoff_differences [NormedSpace ℝ E] {L V : ℕ → Set E}
    {eta' : ℕ → E → ℝ}
    (hL0 : L 0 = ∅) (hVL : ∀ n, V n ⊆ L n)
    (heta'0 : eta' 0 = 0) (heta'_smooth : ∀ n, ContDiff ℝ ∞ (eta' n))
    (heta'_cpt : ∀ n, HasCompactSupport (eta' n)) (heta'_range : ∀ n x, eta' n x ∈ Icc (0 : ℝ) 1)
    (heta'_ts : ∀ n, tsupport (eta' n) ⊆ V n)
    (heta'_one : ∀ m n, m < n → L m ⊆ interior (eta' n ⁻¹' {1})) :
    ∃ zeta : ℕ → E → ℝ, (∀ j, ContDiff ℝ ∞ (zeta j)) ∧ (∀ j, HasCompactSupport (zeta j)) ∧
      (∀ j, tsupport (zeta j) ⊆ V (j + 1) \ L (j - 1)) ∧ (∀ j x, 0 ≤ zeta j x) ∧
      ∀ N y, ∑ j ∈ Finset.range N, zeta j y = eta' N y := by
  let zeta : ℕ → E → ℝ := fun j x => eta' (j + 1) x - eta' j x
  -- `eta' (j + 1) = 1` on `V j ⊆ L j`, so `tsupport (eta' j) ⊆ tsupport (eta' (j + 1))`
  have hzeta_ts : ∀ j, tsupport (zeta j) ⊆ V (j + 1) := fun j =>
    (tsupport_sub _ _).trans <| union_subset (heta'_ts (j + 1)) fun x hx =>
      heta'_ts (j + 1) <| subset_tsupport _ <| by
        rw [mem_support,
          eq_one_of_mem_interior (heta'_one j (j + 1) j.lt_succ_self (hVL j (heta'_ts j hx)))]
        exact one_ne_zero
  -- `zeta j` vanishes near `L (j - 1)`, where both cutoffs equal one
  have hzeta_L : ∀ j, ∀ x ∈ L (j - 1), x ∉ tsupport (zeta j) := fun j x hx => by
    cases j with
    | zero => simp [hL0] at hx
    | succ k =>
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1
          (heta'_one k (k + 1) k.lt_succ_self hx)),
        interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1
          (heta'_one k (k + 2) (by omega) hx))] with y hy₁ hy₂
      have h₁ : eta' (k + 1) y = 1 := eq_one_of_mem_interior hy₁
      have h₂ : eta' (k + 1 + 1) y = 1 := eq_one_of_mem_interior hy₂
      simp only [zeta, Pi.zero_apply, h₁, h₂, sub_self]
  refine ⟨zeta, fun j => (heta'_smooth (j + 1)).sub (heta'_smooth j),
    fun j => (heta'_cpt (j + 1)).sub (heta'_cpt j),
    fun j x hx => ⟨hzeta_ts j hx, fun hxL => hzeta_L j x hxL hx⟩, fun j x => ?_,
    fun N y => by simpa [zeta, heta'0] using Finset.sum_range_sub (fun n => eta' n y) N⟩
  -- `eta' (j + 1) = 1` on the support of `eta' j`, so the differences are nonnegative
  by_cases hx : x ∈ tsupport (eta' j)
  · have h₁ : eta' (j + 1) x = 1 :=
      eq_one_of_mem_interior
        (heta'_one j (j + 1) j.lt_succ_self (hVL j (heta'_ts j hx)))
    simp only [zeta, h₁, sub_nonneg]
    exact (heta'_range j x).2
  · simp only [zeta, image_eq_zero_of_notMem_tsupport hx, sub_zero]
    exact (heta'_range (j + 1) x).1

/-- The data of a compact exhaustion of an open set `U` of a finite-dimensional space, as sets `L n`
(compact) and `V n ⊆ L n` (open), together with cutoffs `eta' n` with `eta' 0 = 0` that are one
near `L m` for `m < n` and supported in `V n`. -/
private theorem exists_exhaustion_cutoffs [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) :
    ∃ (L V : ℕ → Set E) (eta' : ℕ → E → ℝ), L 0 = ∅ ∧ (∀ n, IsCompact (L n)) ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, V n ⊆ L n) ∧ Monotone L ∧ (∀ n, V n ⊆ U) ∧
      (∀ x ∈ U, ∃ n, x ∈ V n) ∧ eta' 0 = 0 ∧ (∀ n, ContDiff ℝ ∞ (eta' n)) ∧
      (∀ n, HasCompactSupport (eta' n)) ∧ (∀ n x, eta' n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (eta' n) ⊆ V n) ∧ ∀ m n, m < n → L m ⊆ interior (eta' n ⁻¹' {1}) := by
  let Omega : Opens E := ⟨U, hU⟩
  have : LocallyCompactSpace Omega := hU.locallyCompactSpace
  let K : CompactExhaustion Omega := (CompactExhaustion.choice Omega).shiftr
  -- `L n` is the `n`-th compact set of the exhaustion, `V n` the image of its interior
  let L : ℕ → Set E := fun n => (Subtype.val : Omega → E) '' K n
  let V : ℕ → Set E := fun n => (Subtype.val : Omega → E) '' interior (K n)
  have hK0 : K 0 = ∅ := rfl
  have hL0 : L 0 = ∅ := by simp only [L, hK0, image_empty]
  have hLcpt : ∀ n, IsCompact (L n) := fun n => (K.isCompact n).image continuous_subtypeVal
  have hVopen : ∀ n, IsOpen (V n) := fun n => hU.isOpenMap_subtypeVal _ isOpen_interior
  have hVL : ∀ n, V n ⊆ L n := fun n => image_mono interior_subset
  have hLmono : Monotone L := fun m n hmn => image_mono (K.subset hmn)
  have hVsub : ∀ n, V n ⊆ U := fun n => by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hcover : ∀ x ∈ U, ∃ n, x ∈ V n := fun x hx => by
    obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hx⟩
    exact ⟨n + 1, ⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩
  choose eta heta heta_range heta_one heta_cpt heta_ts using K.exists_contDiff_cutoff
  -- `eta' (n + 1) = eta n` is a cutoff for `L n`; prepending `eta' 0 = 0` makes the
  -- differences `zeta j = eta' (j + 1) - eta' j` telescope to `eta' N`.
  obtain ⟨eta', heta'0, heta'_smooth, heta'_cpt, heta'_range, heta'_ts, heta'_one⟩ :=
    exists_cutoffs_shift (L := L) (V := V) heta heta_range heta_one heta_cpt heta_ts hLmono
  exact ⟨L, V, eta', hL0, hLcpt, hVopen, hVL, hLmono, hVsub, hcover, heta'0, heta'_smooth,
    heta'_cpt, heta'_range, heta'_ts, heta'_one⟩

/-- **A smooth decomposition of unity of an open set, with cutoffs.** Every open set `U` of a
finite-dimensional real normed space carries smooth compactly supported functions `ζ j` and
`χ j`, `j : ℕ`, with topological supports in `U`, such that `χ j = 1` on the topological support
of `ζ j`, and every point of `U` has a neighbourhood on which `χ j` vanishes and
`∑ j ∈ Finset.range N, ζ j = 1` for all large `j` and `N`. The functions `ζ j` are nonnegative
and every partial sum `∑ j ∈ Finset.range N, ζ j` is at most one.

So `(ζ j)` is a decomposition of unity of `U` by test functions on `U`, and the cutoffs `χ j` form
a family which is locally finite in `U`. Neither family is locally finite at the frontier of `U`.
The functions `ζ j` are differences of consecutive cutoffs along a compact exhaustion of `U`. -/
theorem _root_.IsOpen.exists_contDiff_decomposition_cutoff [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) :
    ∃ ζ χ : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (ζ j) ∧ HasCompactSupport (ζ j) ∧ tsupport (ζ j) ⊆ U) ∧
      (∀ j x, 0 ≤ ζ j x) ∧ (∀ N x, ∑ j ∈ Finset.range N, ζ j x ≤ 1) ∧
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) ∧
      (∀ j, EqOn (χ j) 1 (tsupport (ζ j))) ∧
      ∀ x ∈ U, ∃ m, ∀ᶠ y in 𝓝 x, (∀ j, m ≤ j → χ j y = 0) ∧
        ∀ N, m ≤ N → ∑ j ∈ Finset.range N, ζ j y = 1 := by
  obtain ⟨L, V, eta', hL0, hLcpt, hVopen, hVL, hLmono, hVsub, hcover, heta'0, heta'_smooth,
    heta'_cpt, heta'_range, heta'_ts, heta'_one⟩ :=
    exists_exhaustion_cutoffs hU
  obtain ⟨zeta, hzeta_smooth, hzeta_cpt, hU, hzeta_nonneg, hsum⟩ :=
    exists_telescoping_cutoff_differences hL0 hVL heta'0 heta'_smooth heta'_cpt
      heta'_range heta'_ts heta'_one
  -- cutoffs equal to one on `tsupport (zeta j)` and supported away from `L (j - 1)`
  choose chi hchi_smooth _ hchi_one hchi_cpt hchi_ts using fun j =>
    (hzeta_cpt j).exists_contDiff_cutoff ((hVopen (j + 1)).sdiff (hLcpt (j - 1)).isClosed) (hU j)
  refine ⟨zeta, chi,
    fun j => ⟨hzeta_smooth j, hzeta_cpt j, ((hU j).trans sdiff_subset).trans (hVsub _)⟩,
    hzeta_nonneg, fun N x => (hsum N x).trans_le (heta'_range N x).2,
    fun j => ⟨hchi_smooth j, hchi_cpt j, (hchi_ts j).trans (sdiff_subset.trans (hVsub _))⟩,
    fun j x hx => eq_one_of_mem_interior (hchi_one j hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hcover x hx
  refine ⟨n + 1, ?_⟩
  filter_upwards [(hVopen n).mem_nhds hn] with y hy
  refine ⟨fun j hj => image_eq_zero_of_notMem_tsupport fun hyj => (hchi_ts j hyj).2 ?_,
    fun N hN => ?_⟩
  · exact hLmono (by omega) (hVL n hy)
  · rw [hsum]
    exact eq_one_of_mem_interior (heta'_one n N (by omega) (hVL n hy))

open Filter in
/-- **The integer translates of a compactly supported map are locally finite.** Near any point,
all but finitely many of the translates `(x, t) ↦ g (x, t + n)`, `n ∈ ℤ`, vanish. -/
theorem exists_finset_eventually_eq_zero_add_intCast {X Y : Type*} [TopologicalSpace X] [Zero Y]
    {g : X × ℝ → Y} (hg : HasCompactSupport g) (z : X × ℝ) :
    ∃ S : Finset ℤ, ∀ᶠ w in 𝓝 z, ∀ n ∉ S, g (w.1, w.2 + n) = 0 := by
  obtain ⟨N, hN⟩ := (hg.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  refine ⟨Finset.Icc ⌊-z.2 - N - 1⌋ ⌈-z.2 + N + 1⌉, ?_⟩
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (sub_one_lt z.2) (lt_add_one z.2))] with w hw n hn
  refine image_eq_zero_of_notMem_tsupport fun h ↦ hn ?_
  have hwn := hN ⟨_, h, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hwn
  simp only [mem_preimage, mem_Ioo] at hw
  refine Finset.mem_Icc.2 ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩ <;> linarith [hwn.1, hwn.2]

/-- **The periodization in the last coordinate of a compactly supported `C^k` map is `C^k`.** -/
theorem contDiff_tsum_add_intCast [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : WithTop ℕ∞} {f : E × ℝ → F} (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) : ContDiff ℝ k fun z : E × ℝ ↦ ∑' n : ℤ, f (z.1, z.2 + n) :=
  contDiff_iff_contDiffAt.2 fun z ↦ by
    obtain ⟨S, hS⟩ := exists_finset_eventually_eq_zero_add_intCast hc z
    exact S.contDiffAt_tsum_of_eventually_eq_zero
      (fun n _ ↦ (hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).contDiffAt) hS

/-- **The periodization in the last coordinate has period one**: shifting `t` by one shifts the
summation index. -/
theorem periodic_tsum_add_intCast {X Y : Type*} [AddCommMonoid Y] [TopologicalSpace Y]
    (f : X × ℝ → Y) (x : X) : Periodic (fun t : ℝ ↦ ∑' n : ℤ, f (x, t + n)) 1 := fun t ↦ by
  refine Eq.trans (tsum_congr fun n ↦ ?_) ((Equiv.addRight (1 : ℤ)).tsum_eq fun n ↦ f (x, t + n))
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring_nf

open Filter in
/-- **Periodization in the last coordinate.** The periodization `Σₙ f (x, t + n)` of a `C^k` map
`f` compactly supported in `E × (0, 1)` is a `C^k` map of period one in `t`, which vanishes for
`x` outside a compact set and agrees with `f` near `E × (0, 1)`. -/
theorem exists_contDiff_periodic_eventuallyEq [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : WithTop ℕ∞} {f : E × ℝ → F} (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) (hU : tsupport f ⊆ univ ×ˢ Ioo 0 1) :
    ∃ g : E × ℝ → F, ContDiff ℝ k g ∧ (∀ x t, g (x, t + 1) = g (x, t)) ∧
      (∀ᶠ z in comap Prod.fst (cocompact E), g z = 0) ∧
      ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, g =ᶠ[𝓝 z] f := by
  set φ : ℤ → E × ℝ → F := fun n z ↦ f (z.1, z.2 + n)
  have hh {n : ℤ} {z : E × ℝ} (hz : z.2 + n ∉ Ioo (0 : ℝ) 1) : φ n z = 0 :=
    image_eq_zero_of_notMem_tsupport (x := (z.1, z.2 + n)) fun h ↦ hz (hU h).2
  refine ⟨fun z ↦ ∑' n, φ n z, contDiff_tsum_add_intCast hf hc,
    fun x t ↦ periodic_tsum_add_intCast f x t, ?_, ?_⟩
  · -- Off the projection of the support of `f` to `E`, every term vanishes.
    filter_upwards [preimage_mem_comap (hc.isCompact.image continuous_fst).compl_mem_cocompact]
      with z hz
    exact (tsum_congr fun n : ℤ ↦ image_eq_zero_of_notMem_tsupport (f := f)
      (x := (z.1, z.2 + n)) fun h ↦ hz ⟨_, h, rfl⟩).trans tsum_zero
  · -- On `E × (0, 1)` only the term `n = 0` survives.
    intro z hz
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz] with w hw
    refine (tsum_eq_single 0 fun n hn ↦ hh fun h ↦ hn ?_).trans (by simp [φ])
    have h₁ : (-1 : ℝ) < n := by linarith [hw.2.2, h.1]
    have h₂ : (n : ℝ) < 1 := by linarith [hw.2.1, h.2]
    have h₁' : (-1 : ℤ) < n := by exact_mod_cast h₁
    have h₂' : n < 1 := by exact_mod_cast h₂
    omega

/-- The radial profile `Real.smoothTransition ((R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2))` is a
smooth function with values in `[0, 1]`, equal to one on `closedBall x₀ r` and with topological
support in `closedBall x₀ R`. -/
private theorem smoothTransition_radial_cutoff [InnerProductSpace ℝ E] {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (x₀ : E) :
    ContDiff ℝ ∞ (fun x : E => Real.smoothTransition ((R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2))) ∧
      range (fun x : E => Real.smoothTransition ((R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2))) ⊆
        Icc 0 1 ∧
      EqOn (fun x : E => Real.smoothTransition ((R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2))) 1
        (Metric.closedBall x₀ r) ∧
      tsupport (fun x : E => Real.smoothTransition ((R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2))) ⊆
        Metric.closedBall x₀ R := by
  have hD0 : 0 < R ^ 2 - r ^ 2 := by nlinarith
  -- The profile is the radial cutoff `ψ(a + b ‖x - x₀‖²)` with `a = R² / D`, `b = -1 / D`.
  have hf : (fun x : E => Real.smoothTransition ((R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2))) =
      fun x => Real.smoothTransition
        (R ^ 2 / (R ^ 2 - r ^ 2) + -1 / (R ^ 2 - r ^ 2) * ‖x - x₀‖ ^ 2) := by
    funext x
    congr 1
    ring
  refine ⟨hf ▸ Real.smoothTransition.contDiff_add_mul_norm_sub_sq x₀ _ _, ?_, fun x hx => ?_,
    (hf ▸ Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset x₀ _ _).trans
      fun x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hD0]
    nlinarith [norm_nonneg (x - x₀)]
  · have hx' : 0 ≤ (R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2) := by
      rw [Set.mem_ofPred_eq] at hx
      convert hx using 1
      ring
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [norm_nonneg (x - x₀), (le_div_iff₀ hD0).1 hx']

/-- **Radial cutoffs with quantitative derivative bounds.** There is a universal constant `c`
such that for every centre `x₀` and radii `0 ≤ r < R`, some smooth `ψ` with values in `[0, 1]`
equals one on `closedBall x₀ r`, has topological support in `closedBall x₀ R`, and satisfies

`‖∇ψ x‖ ≤ c / (R - r)` and `‖D(∇ψ) x‖ ≤ c / (R - r)²` for every `x`.

The inverse dependence on the gap `R - r` is what iteration arguments over families of balls with
geometrically shrinking gaps need; the second-derivative bound is what localizing a second-order
equation needs. The cutoff is `Real.smoothTransition ((R² - ‖x - x₀‖²) / (R² - r²))`, and `c` is
determined by bounds for the first two derivatives of `Real.smoothTransition`. -/
theorem exists_forall_contDiff_cutoff_closedBall [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x₀ : E) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (Metric.closedBall x₀ r) ∧
        tsupport ψ ⊆ Metric.closedBall x₀ R ∧ (∀ x, ‖∇ ψ x‖ ≤ c / (R - r)) ∧
        ∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ c / (R - r) ^ 2 := by
  -- The first two derivatives of `Real.smoothTransition` are bounded and vanish for `τ < 0`.
  set S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hS1 : ContDiff ℝ ∞ (deriv S) := hS.iterate_deriv 1
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  have hL₂0 : 0 ≤ L₂ := (norm_nonneg _).trans (hL₂ 0)
  have hS1neg : ∀ τ < 0, deriv S τ = 0 := fun τ hτ => Real.smoothTransition.deriv_of_nonpos hτ.le
  have hS2neg : ∀ τ < 0, deriv (deriv S) τ = 0 := fun τ hτ =>
    Real.smoothTransition.deriv_deriv_of_neg hτ
  refine ⟨2 * L₁ + 4 * L₂, by positivity, fun x₀ r R hr hrR => ?_⟩
  have hD0 := sq_sub_sq_pos_of_lt hr hrR
  have hD' := sub_sq_le_sq_sub_sq hr hrR.le
  have hRD := div_sq_sub_sq_le_one_div_sub hr hrR
  have hRD2 := sq_div_sq_sub_sq_sq_le_one_div_sub_sq hr hrR
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨hψ1, hψ2, hψ3, hψ4⟩ := smoothTransition_radial_cutoff hr hrR x₀
  set D := R ^ 2 - r ^ 2
  -- The gradient of the cutoff is `c (‖x - x₀‖ ^ 2) • (x - x₀)`; `c'` is the derivative of `c`.
  set c : ℝ → ℝ := fun τ => -(2 / D) * deriv S ((R ^ 2 - τ) / D)
  set c' : ℝ → ℝ := fun τ => 2 / D ^ 2 * deriv (deriv S) ((R ^ 2 - τ) / D)
  have hcd : ∀ τ, HasDerivAt c (c' τ) τ := fun τ =>
    ((((hS1.differentiable (by simp)) _).hasDerivAt.comp_sub_div (A := R ^ 2) (D := D)
      (τ := τ)).const_mul (-(2 / D))).congr_deriv (by simp only [c']; field_simp)
  have hgrad : ∇ (fun y : E => Real.smoothTransition ((R ^ 2 - ‖y - x₀‖ ^ 2) / D)) =
      fun y => c (‖y - x₀‖ ^ 2) • (y - x₀) := by
    funext x
    have hd := ((hS.differentiable (by simp)) ((R ^ 2 - ‖x - x₀‖ ^ 2) / D)).hasDerivAt.comp_sub_div
      (A := R ^ 2) (D := D) (τ := ‖x - x₀‖ ^ 2)
    refine (HasDerivAt.comp_hasGradientAt (g := fun y : E => ‖y - x₀‖ ^ 2) hd
      (hasGradientAt_norm_sq_sub x₀ x)).gradient.trans ?_
    rw [smul_smul]
    congr 1
    simp only [c]
    ring
  have hbound : ∀ (k : ℝ) {φ : ℝ → ℝ} {L : ℝ}, (∀ τ, ‖φ τ‖ ≤ L) →
      ∀ τ, |k * φ ((R ^ 2 - τ) / D)| ≤ |k| * L := fun k φ L h τ => by
    rw [abs_mul]
    gcongr
    simpa using h _
  have hD1 : 0 < 2 / D := div_pos two_pos hD0
  have hD2 : 0 < 2 / D ^ 2 := div_pos two_pos (pow_pos hD0 2)
  have hcb : ∀ τ, |c τ| ≤ 2 / D * L₁ := fun τ =>
    calc |c τ| ≤ |-(2 / D)| * L₁ := hbound (-(2 / D)) hL₁ τ
      _ = 2 / D * L₁ := by rw [abs_neg, abs_of_pos hD1]
  have hc'b : ∀ τ, |c' τ| ≤ 2 / D ^ 2 * L₂ := fun τ =>
    calc |c' τ| ≤ |2 / D ^ 2| * L₂ := hbound (2 / D ^ 2) hL₂ τ
      _ = 2 / D ^ 2 * L₂ := by rw [abs_of_pos hD2]
  have hc0 : ∀ τ, R ^ 2 < τ → c τ = 0 := fun τ hτ => by
    simp only [c, comp_sub_div_eq_zero_of_lt hS1neg hD0 hτ, mul_zero]
  have hc'0 : ∀ τ, R ^ 2 < τ → c' τ = 0 := fun τ hτ => by
    simp only [c', comp_sub_div_eq_zero_of_lt hS2neg hD0 hτ, mul_zero]
  refine ⟨_, hψ1, hψ2, hψ3, hψ4, fun x => ?_, fun x => ?_⟩
  · rw [hgrad]
    refine (norm_smul_sub_le_of_eq_zero_of_sq_lt hcb hc0 hR.le x₀ x).trans ?_
    calc 2 / D * L₁ * R = 2 * L₁ * (R / D) := by ring
      _ ≤ 2 * L₁ * (1 / (R - r)) := by gcongr
      _ ≤ (2 * L₁ + 4 * L₂) / (R - r) := by
          rw [mul_one_div]
          gcongr
          linarith
  · rw [hgrad, ((hcd _).hasFDerivAt_smul_sub_norm_sq x₀ x).fderiv]
    refine (norm_smul_id_add_smulRight_le_of_eq_zero_of_sq_lt hcb hc'b hc0 hc'0 hR.le x₀ x).trans ?_
    calc 2 / D * L₁ + 2 * (2 / D ^ 2 * L₂) * R ^ 2
        = 2 * L₁ * (1 / D) + 4 * L₂ * (R ^ 2 / D ^ 2) := by ring
      _ ≤ 2 * L₁ * (1 / (R - r) ^ 2) + 4 * L₂ * (1 / (R - r) ^ 2) := by gcongr
      _ = (2 * L₁ + 4 * L₂) / (R - r) ^ 2 := by ring

/-- **Smooth cutoffs between a closed ball and a larger open ball.** There is a universal `c ≥ 0`
such that for `0 ≤ r < R` some smooth `ψ` with values in `[0, 1]` equals `1` on the closed ball
of radius `r`, has compact topological support inside the open ball of radius `R`, and has
gradient at most `c / (R - r)`. This is `TauCeti.exists_forall_contDiff_cutoff_closedBall` with
the outer radius `(r + R) / 2`. -/
theorem exists_forall_contDiff_cutoff_ball [InnerProductSpace ℝ E] [ProperSpace E] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x₀ : E) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (Metric.closedBall x₀ r) ∧ tsupport ψ ⊆ Metric.ball x₀ R ∧
        ∀ x, ‖∇ ψ x‖ ≤ c / (R - r) := by
  obtain ⟨c, hc, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  refine ⟨2 * c, by positivity, fun x₀ r R hr hrR => ?_⟩
  obtain ⟨ψ, hψ, hψr, hψ1, hts, hgrad, -⟩ := hcut x₀ hr (show r < (r + R) / 2 by linarith)
  refine ⟨ψ, hψ, (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport _) hts, hψr,
    hψ1, hts.trans (Metric.closedBall_subset_ball (by linarith)), fun x => (hgrad x).trans_eq ?_⟩
  rw [show (r + R) / 2 - r = (R - r) / 2 by ring]
  field_simp

/-- **Radial cutoffs with small gradient.** For `0 ≤ r` and `0 < ε` there is `R₂ > r`, depending
only on `r` and `ε`, such that for every centre `x₀` some smooth `ψ` with values in `[0, 1]`
equals one on `closedBall x₀ r`, has topological support in `closedBall x₀ R₂`, and has derivative
at most `ε`. It is a cutoff from `exists_forall_contDiff_cutoff_closedBall` with a gap large enough
to make its gradient small. -/
theorem exists_contDiff_cutoff_closedBall_norm_fderiv_le [InnerProductSpace ℝ E] [CompleteSpace E]
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ R₂ > r, ∀ x₀ : E, ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
      EqOn ψ 1 (Metric.closedBall x₀ r) ∧ tsupport ψ ⊆ Metric.closedBall x₀ R₂ ∧
        ∀ x, ‖fderiv ℝ ψ x‖ ≤ ε := by
  obtain ⟨C, hC, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set K : ℝ := C / ε + 1
  have hK : 0 < K := by positivity
  refine ⟨r + K, lt_add_of_pos_right r hK, fun x₀ ↦ ?_⟩
  obtain ⟨ψ, hψ, hψr, hψ1, hψt, hψd, -⟩ := hcut x₀ hr (lt_add_of_pos_right r hK)
  refine ⟨ψ, hψ, hψr, hψ1, hψt, fun x ↦ ?_⟩
  have hg : ‖fderiv ℝ ψ x‖ ≤ C / K := by
    have := hψd x
    rwa [gradient, LinearIsometryEquiv.norm_map, add_sub_cancel_left] at this
  refine hg.trans ?_
  rw [div_le_iff₀ hK]
  have : C / ε * ε = C := div_mul_cancel₀ _ hε.ne'
  nlinarith

open Real in
/-- **A slowly rising angle.** For `0 ≤ R` and `0 < ε`, some smooth `θ` vanishes on the closed
ball of radius `R`, equals `π / 2` near every point outside a larger ball of radius `R₂`, and has
gradient at most `ε`. Then `cos θ` and `sin θ` form a partition of unity in the sense of squares
whose gradients are at most `ε`, as used in IMS-type localization. The angle is
`π / 2 * (1 - ψ)` for a radial cutoff `ψ` from `exists_contDiff_cutoff_closedBall_norm_fderiv_le`
with gradient at most `2 ε / π`. -/
theorem exists_contDiff_angle_cutoff [InnerProductSpace ℝ E] [CompleteSpace E] {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ R₂ > R, ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, ‖z‖ ≤ R → θ z = 0) ∧
      (∀ z, R₂ < ‖z‖ → θ =ᶠ[𝓝 z] fun _ ↦ π / 2) ∧ ∀ z, ‖fderiv ℝ θ z‖ ≤ ε := by
  obtain ⟨R₂, hR₂, hcut⟩ :=
    exists_contDiff_cutoff_closedBall_norm_fderiv_le (E := E) hR (by positivity : 0 < 2 * ε / π)
  obtain ⟨ψ, hψ, -, hψ1, hψt, hψd⟩ := hcut 0
  refine ⟨R₂, hR₂, fun z ↦ π / 2 * (1 - ψ z),
    contDiff_const.mul (contDiff_const.sub hψ), fun z hz ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · have : ψ z = 1 := hψ1 (by simpa using hz)
    simp [this]
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    have : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hψt h
      simp only [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    simp [this]
  · have hd : HasFDerivAt (fun z ↦ π / 2 * (1 - ψ z)) ((π / 2) • -fderiv ℝ ψ z) z :=
      (((hψ.differentiable (by simp)) z).hasFDerivAt.const_sub 1).const_mul (π / 2)
    rw [hd.fderiv, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc π / 2 * ‖fderiv ℝ ψ z‖ ≤ π / 2 * (2 * ε / π) := by gcongr; exact hψd z
      _ = ε := by field_simp

/-- A function `θ₀` on the line with derivative at most `ε`, composed with `Φ - s₀` for a
differentiable `Φ` with gradient at most one, has gradient at most `ε`. -/
theorem norm_fderiv_comp_sub_le [NormedSpace ℝ E] {θ₀ : ℝ → ℝ} {Φ : E → ℝ} {ε : ℝ} (s₀ : ℝ)
    (hθ₀ : Differentiable ℝ θ₀) (hΦ : Differentiable ℝ Φ) (hθ₀d : ∀ t, ‖fderiv ℝ θ₀ t‖ ≤ ε)
    (hΦd : ∀ z, ‖fderiv ℝ Φ z‖ ≤ 1) (z : E) :
    ‖fderiv ℝ (fun t ↦ θ₀ (Φ t - s₀)) z‖ ≤ ε := by
  have hd : HasFDerivAt (fun t ↦ θ₀ (Φ t - s₀))
      ((fderiv ℝ θ₀ (Φ z - s₀)).comp (fderiv ℝ Φ z)) z :=
    (hθ₀ _).hasFDerivAt.comp z ((hΦ z).hasFDerivAt.sub_const s₀)
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul (hθ₀d _) (hΦd z) (norm_nonneg _) ((norm_nonneg _).trans (hθ₀d 0))

open Real in
/-- An angle cutoff `θ₀` with gradient at most `ε` that equals `π / 2` near every `t` with
`R₂ < |t|`, composed with `Φ - s₀` for a differentiable `Φ` with gradient at most one, has
gradient at most `ε` and equals `π / 2` near every `z` with `R₂ < Φ z - s₀`. -/
theorem norm_fderiv_comp_sub_le_and_eventuallyEq [NormedSpace ℝ E] {θ₀ : ℝ → ℝ} {Φ : E → ℝ}
    {ε R₂ : ℝ} (s₀ : ℝ) (hθ₀ : Differentiable ℝ θ₀) (hΦ : Differentiable ℝ Φ)
    (hθ₀out : ∀ t, R₂ < ‖t‖ → θ₀ =ᶠ[𝓝 t] fun _ ↦ π / 2)
    (hθ₀d : ∀ t, ‖fderiv ℝ θ₀ t‖ ≤ ε) (hΦd : ∀ z, ‖fderiv ℝ Φ z‖ ≤ 1) :
    (∀ z, ‖fderiv ℝ (fun t ↦ θ₀ (Φ t - s₀)) z‖ ≤ ε) ∧
      ∀ z, R₂ < Φ z - s₀ → (fun t ↦ θ₀ (Φ t - s₀)) =ᶠ[𝓝 z] fun _ ↦ π / 2 :=
  ⟨norm_fderiv_comp_sub_le s₀ hθ₀ hΦ hθ₀d hΦd, fun z hz ↦
    ((hΦ z).sub_const s₀).continuousAt.eventually (hθ₀out _ (hz.trans_le (le_abs_self _)))⟩

/-- **A cutoff along a function.** For `0 ≤ r` and `0 < ε` there is `R₂ > r` with the following
property. For every smooth `Φ` with gradient at most one and every `s₀`, some smooth `b` with
values in `[0, 1]` and gradient at most `ε` equals one where `|Φ - s₀| ≤ r` and vanishes near
every point where `R₂ < |Φ - s₀|`. It is `ψ (Φ - s₀)` for a cutoff `ψ` on the line from
`exists_contDiff_cutoff_closedBall_norm_fderiv_le`; `R₂` depends only on `r` and `ε`. -/
theorem exists_contDiff_cutoff_comp_sub [NormedSpace ℝ E] {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ R₂ > r, ∀ {Φ : E → ℝ}, ContDiff ℝ ∞ Φ → (∀ z, ‖fderiv ℝ Φ z‖ ≤ 1) → ∀ s₀ : ℝ,
      ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ z, 0 ≤ b z ∧ b z ≤ 1) ∧
        (∀ z, |Φ z - s₀| ≤ r → b z = 1) ∧ (∀ z, R₂ < |Φ z - s₀| → b =ᶠ[𝓝 z] fun _ ↦ 0) ∧
        ∀ z, ‖fderiv ℝ b z‖ ≤ ε := by
  obtain ⟨R₂, hR₂, hcut⟩ := exists_contDiff_cutoff_closedBall_norm_fderiv_le (E := ℝ) hr hε
  obtain ⟨ψ, hψ, hψr, hψ1, hψt, hψd⟩ := hcut 0
  refine ⟨R₂, hR₂, fun {Φ} hΦ hΦd s₀ ↦ ?_⟩
  have hΦs : Continuous fun z ↦ Φ z - s₀ := hΦ.continuous.sub continuous_const
  refine ⟨fun z ↦ ψ (Φ z - s₀), hψ.comp (hΦ.sub contDiff_const), fun z ↦ hψr ⟨_, rfl⟩,
    fun z hz ↦ hψ1 (by simpa using hz), fun z hz ↦ ?_,
    norm_fderiv_comp_sub_le s₀ (hψ.differentiable (by simp)) (hΦ.differentiable (by simp)) hψd
      hΦd⟩
  filter_upwards [(isOpen_lt continuous_const hΦs.abs).mem_nhds hz] with w hw
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have := hψt h
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

/-- **A smooth cutoff of the identity on the line.** For `r < R`, some smooth `k : ℝ → ℝ`
equals the identity on `[-r, r]`, vanishes for `|s| ≥ R`, and has derivative `1` on `(-r, r)`.
For `0 < r` it is `s ↦ χ s * s` for a smooth bump `χ` equal to one on `[-r, r]` and supported in
`[-R, R]`; for `r ≤ 0` the constraints on `(-r, r)` are vacuous or trivial and `k = 0` serves. -/
theorem exists_contDiff_cutoff_id {r R : ℝ} (hrR : r < R) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ s, |s| ≤ r → k s = s) ∧ (∀ s, R ≤ |s| → k s = 0) ∧
      ∀ s, |s| < r → HasDerivAt k 1 s := by
  by_cases hr : 0 < r
  swap
  · refine ⟨0, contDiff_const, fun s hs ↦ ?_, fun s _ ↦ rfl, fun s hs ↦ ?_⟩
    · have : s = 0 := abs_nonpos_iff.1 (hs.trans (not_lt.1 hr))
      simp [this]
    · exact absurd ((abs_nonneg s).trans_lt hs) hr
  let χ : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  have hsmall : ∀ s, |s| ≤ r → χ s * s = s := by
    intro s hs
    have : χ s = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs)
    simp [this]
  refine ⟨fun s => χ s * s, χ.contDiff.mul contDiff_id, hsmall, fun s hs => ?_, fun s hs => ?_⟩
  · have : χ s = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
    simp [this]
  · refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with x hx
    exact hsmall x hx.le

open Metric in
/-- **A smooth cutoff of the identity into a ball.** For `0 < r < ε`, some smooth `c : E → E` maps
`E` into `ball x ε`, is the identity on `closedBall x r`, and equals `x` outside `ball x ε`. It is
`y ↦ x + χ y • (y - x)` for a smooth bump `χ` equal to one on `closedBall x r` and supported in
`closedBall x ε`. -/
theorem exists_contDiff_cutoff_self [NormedSpace ℝ E] [HasContDiffBump E] (x : E) {r ε : ℝ}
    (hr : 0 < r) (hrε : r < ε) :
    ∃ c : E → E, ContDiff ℝ ∞ c ∧ (∀ y, c y ∈ ball x ε) ∧ (∀ y ∈ closedBall x r, c y = y) ∧
      ∀ y ∉ ball x ε, c y = x := by
  let χ : ContDiffBump x := ⟨r, ε, hr, hrε⟩
  have hout (y : E) (hy : y ∉ ball x ε) : χ y = 0 := χ.zero_of_le_dist (not_lt.1 hy)
  refine ⟨fun y ↦ x + χ y • (y - x),
    contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const)), fun y ↦ ?_,
    fun y hy ↦ by simp [χ.one_of_mem_closedBall hy], fun y hy ↦ by simp [hout y hy]⟩
  by_cases hy : y ∈ ball x ε
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_ball_iff_norm.1 hy)
  · simpa [hout y hy] using mem_ball_self (x := x) (hr.trans hrε)

open Metric in
/-- **A smooth cutoff of an annulus.** For `0 < r` and any `R`, some smooth, even, compactly
supported `χ : E → ℝ` equals `1` on the annulus `r ≤ ‖ξ‖ ≤ R` and vanishes on the ball of radius
`r / 2`. It is a bump function of `‖ξ‖²`. -/
theorem exists_contDiff_cutoff_annulus [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ ξ, ‖ξ‖ < r / 2 → χ ξ = 0) ∧
      (∀ ξ, χ (-ξ) = χ ξ) ∧ ∀ ξ, r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → χ ξ = 1 := by
  set a : ℝ := r ^ 2
  set b : ℝ := (|R| + 2 * r) ^ 2
  have ha : 0 < a := by positivity
  have hab : a < b := pow_lt_pow_left₀ (by linarith [abs_nonneg R]) hr.le two_ne_zero
  let ρ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, b / 2, by linarith, by linarith⟩
  refine ⟨fun ξ ↦ ρ (‖ξ‖ ^ 2), ρ.contDiff.comp (contDiff_norm_sq ℝ), ?_, fun ξ hξ ↦ ?_,
    fun ξ ↦ by simp, fun ξ h₁ h₂ ↦ ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * (|R| + 2 * r)))
      fun ξ hξ ↦ ρ.zero_of_le_dist ?_
    have hξ' : 2 * (|R| + 2 * r) < ‖ξ‖ := by simpa using hξ
    have : 4 * b < ‖ξ‖ ^ 2 := by
      have := pow_lt_pow_left₀ hξ' (by positivity) two_ne_zero
      simp only [b]
      nlinarith
    rw [Real.dist_eq, le_abs]
    left
    simp only [ρ]
    linarith
  · refine ρ.zero_of_le_dist ?_
    have : ‖ξ‖ ^ 2 < a / 4 := by
      have := pow_lt_pow_left₀ hξ (norm_nonneg _) two_ne_zero
      simp only [a]
      nlinarith
    rw [Real.dist_eq, le_abs]
    right
    simp only [ρ]
    nlinarith [sq_nonneg ‖ξ‖]
  · refine ρ.one_of_mem_closedBall ?_
    have hlo : a ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hr.le h₁ 2
    have hhi : ‖ξ‖ ^ 2 ≤ b :=
      pow_le_pow_left₀ (norm_nonneg _) (h₂.trans ((le_abs_self R).trans (by linarith))) 2
    rw [mem_closedBall, Real.dist_eq, abs_le]
    simp only [ρ]
    constructor <;> linarith

open MeasureTheory Metric in
/-- **Smooth plateaus on the line with uniformly bounded derivative.** There is a constant `C`
such that around every centre `c` and for every radius `0 ≤ r`, some smooth `ψ : ℝ → ℝ` has
topological support in `closedBall c (r + 1)` and satisfies `2 r ≤ ∫ ψ²` and `∫ ψ'² ≤ C`. The
`L²` mass of the plateau grows with `r` while the energy of its derivative stays bounded, which is
what escaping approximate kernels of first-order operators need. The plateau is the radial cutoff
`TauCeti.exists_forall_contDiff_cutoff_closedBall` between radii `r` and `r + 1`. -/
theorem exists_forall_contDiff_plateau : ∃ C : ℝ, ∀ (c : ℝ) {r : ℝ}, 0 ≤ r → ∃ ψ : ℝ → ℝ,
    ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ closedBall c (r + 1) ∧
      2 * r ≤ ∫ s, ψ s ^ 2 ∧ ∫ s, deriv ψ s ^ 2 ≤ C := by
  obtain ⟨K, -, hK⟩ := exists_forall_contDiff_cutoff_closedBall (E := ℝ)
  refine ⟨2 * K ^ 2, fun c r hr ↦ ?_⟩
  obtain ⟨ψ, hψ, -, hψ1, hψt, hψd, -⟩ := hK c hr (lt_add_one r)
  have hψc : HasCompactSupport ψ := (isCompact_closedBall c _).of_isClosed_subset
    (isClosed_tsupport ψ) hψt
  refine ⟨ψ, hψ, hψt, ?_, ?_⟩
  · -- `ψ = 1` on `closedBall c r`.
    calc 2 * r = ∫ s in closedBall c r, ψ s ^ 2 := by
          rw [setIntegral_congr_fun (g := fun _ ↦ 1) measurableSet_closedBall
              fun s hs ↦ by simp [hψ1 hs],
            setIntegral_const, Real.volume_real_closedBall hr, smul_eq_mul, mul_one]
      _ ≤ ∫ s, ψ s ^ 2 := setIntegral_le_integral
          ((hψ.pow 2).continuous.integrable_of_hasCompactSupport
            (hψc.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num)))
          (.of_forall fun _ ↦ sq_nonneg _)
  · -- `ψ'` vanishes off the annulus `closedBall c (r + 1) \ ball c r`, where `|ψ'| ≤ K`.
    have h0 (s : ℝ) (hs : s ∉ closedBall c (r + 1) \ ball c r) : deriv ψ s ^ 2 = 0 := by
      rcases not_and_or.1 hs with hs | hs
      · simp [notMem_support.1 fun h ↦ hs (hψt (support_deriv_subset h))]
      · simp [(hψ1.eventuallyEq_of_mem (Filter.mem_of_superset
          (isOpen_ball.mem_nhds (not_not.1 hs)) ball_subset_closedBall)).deriv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := K ^ 2)
      ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top) fun s _ ↦ ?_).trans_eq ?_)
    · simpa [gradient_eq_deriv'] using pow_le_pow_left₀ (norm_nonneg _) (hψd s) 2
    · rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall
          (by linarith))) measurableSet_ball measure_closedBall_lt_top.ne,
        Real.volume_real_closedBall (by linarith), Real.volume_real_ball hr]
      ring

open MeasureTheory Metric in
/-- A function whose gradient is at most `K` on a closed ball and vanishes off it has
`∫_s ‖∇ψ‖² ≤ K² |B|` over every set `s`, where `B` is the closed ball. -/
theorem setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [IsFiniteMeasureOnCompacts mu] {s : Set E} {ψ : E → ℝ} {x₀ : E} {R K : ℝ}
    (hψts : tsupport ψ ⊆ closedBall x₀ R) (hψg : ∀ x ∈ closedBall x₀ R, ‖∇ ψ x‖ ≤ K) :
    ∫ x in s, ‖∇ ψ x‖ ^ 2 ∂mu ≤ K ^ 2 * mu.real (closedBall x₀ R) :=
  setIntegral_sq_le_of_support_subset_closedBall (ψ := fun x => ‖∇ ψ x‖)
    (fun x hx => hψts (support_fderiv_subset ℝ fun hfd => hx (by simp [_root_.gradient, hfd])))
    fun x hx => by simpa using hψg x hx

section ScaledCutoff

open Metric

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutoff functions.** There is `C ≥ 0`, depending only on `E`, such that for every `c` and
`r > 0` there is a smooth function `ρ : E → ℝ` with values in `[0, 1]`, equal to `1` on the closed
ball of radius `r` about `c` and to `0` off the closed ball of radius `2 r`, whose derivative has
norm at most `C * r⁻¹`, is continuous, and vanishes off the closed ball of radius `2 r`. -/
theorem exists_cutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : E) (r : ℝ), 0 < r → ∃ (ρ : E → ℝ) (ρ' : E → E →L[ℝ] ℝ),
      (∀ n : ℕ∞, ContDiff ℝ n ρ) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧ (∀ x ∈ closedBall c r, ρ x = 1) ∧
      (∀ x, 2 * r < dist x c → ρ x = 0) ∧ (∀ x, HasFDerivAt ρ (ρ' x) x) ∧
      (∀ x, ‖ρ' x‖ ≤ C * r⁻¹) ∧ Continuous ρ' ∧ ∀ x, 2 * r < dist x c → ρ' x = 0 := by
  let β : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : Continuous (fderiv ℝ β) := (β.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support (β.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun c r hr ↦ ?_⟩
  have hnorm (x : E) : ‖r⁻¹ • (x - c)‖ = r⁻¹ * dist x c := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), dist_eq_norm]
  refine ⟨fun x ↦ β (r⁻¹ • (x - c)), fun x ↦
    (fderiv ℝ β (r⁻¹ • (x - c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E), fun n ↦
    β.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    fun x ↦ ⟨β.nonneg, β.le_one⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    (hβ.comp (continuous_const.smul (continuous_id.sub continuous_const))).clm_comp
      continuous_const, fun x hx ↦ ?_⟩
  · refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right, hnorm]
    exact (inv_mul_le_one₀ hr).2 (mem_closedBall.1 hx)
  · refine β.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm]
    exact (le_inv_mul_iff₀ hr).2 (by simp only [β]; linarith)
  · exact ((β.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const c).const_smul r⁻¹)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
    refine (norm_smul_le r⁻¹ (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
  · dsimp only
    rw [fderiv_of_notMem_tsupport, ContinuousLinearMap.zero_comp]
    rw [β.tsupport_eq, mem_closedBall, dist_zero_right, hnorm, not_le, lt_inv_mul_iff₀' hr]
    exact hx

open Filter in
/-- **Expanding cutoffs.** There are smooth compactly supported functions `χ n : E → ℝ` with
`|χ n| ≤ 1`, tending to `1` pointwise as `n → ∞`, whose derivatives are bounded by constants
`C n → 0`: the cutoffs of `TauCeti.exists_cutoff_fderiv_bound` about the origin of radius `n + 1`,
with `C n = C / (n + 1)`. -/
theorem exists_expanding_cutoff :
    ∃ (χ : ℕ → E → ℝ) (C : ℕ → ℝ), Tendsto C atTop (𝓝 0) ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        ∀ x, ‖χ n x‖ ≤ 1 ∧ ‖fderiv ℝ (χ n) x‖ ≤ C n) ∧
      ∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := by
  obtain ⟨C, -, hcut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose χ χ' hχ hχ01 hχ1 hχ0 hd hdC _ _ using fun n : ℕ ↦ hcut 0 ((n : ℝ) + 1) (by positivity)
  refine ⟨χ, fun n ↦ C * ((n : ℝ) + 1)⁻¹,
    by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C, fun n ↦ ⟨hχ n ⊤,
      .intro (isCompact_closedBall 0 (2 * ((n : ℝ) + 1))) fun x hx ↦ hχ0 n x (not_le.1 hx),
      fun x ↦ ⟨?_, (hd n x).fderiv ▸ hdC n x⟩⟩, fun x ↦ tendsto_const_nhds.congr' ?_⟩
  · rw [Real.norm_of_nonneg (hχ01 n x).1]
    exact (hχ01 n x).2
  · filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    refine (hχ1 n x ?_).symm
    rw [mem_closedBall, dist_zero_right]
    linarith [Nat.le_ceil ‖x‖, (Nat.cast_le (α := ℝ)).2 hn]

open Filter in
/-- **Expanding cutoffs on the line with decaying derivative.** There are smooth compactly
supported functions `ρ n : ℝ → ℝ`, equal to `1` on `[-(n + 1), n + 1]`, with `|ρ n| ≤ 1` and
derivatives bounded by `C (1 + |s|)⁻¹` uniformly in `n`. At each point they are eventually `1`,
with derivative `0`. Unlike the uniform bound `C / (n + 1)` of `TauCeti.exists_expanding_cutoff`,
the bound decays in `s`, so the error term `ρ n' k` of a truncation is controlled by
`(1 + |s|)⁻¹ k`. -/
theorem exists_expanding_cutoff_abs_deriv_le :
    ∃ C : ℝ, ∃ ρ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n)) ∧ (∀ n, HasCompactSupport (ρ n)) ∧
      (∀ n s, |ρ n s| ≤ 1) ∧ (∀ n s, |deriv (ρ n) s| ≤ C * (1 + |s|)⁻¹) ∧
      ∀ s, ∀ᶠ n in atTop, ρ n s = 1 ∧ deriv (ρ n) s = 0 := by
  obtain ⟨C, hC0, hcut⟩ := exists_cutoff_fderiv_bound (E := ℝ)
  choose ρ ρ' hρ hρ01 hρ1 hρ0 hd hdC _ hd0 using
    fun n : ℕ ↦ hcut 0 ((n : ℝ) + 1) (by positivity)
  -- near a point of `(-(n + 1), n + 1)` the cutoff is constant
  have hloc (n : ℕ) (s : ℝ) (hs : |s| < (n : ℝ) + 1) : ρ n =ᶠ[𝓝 s] fun _ ↦ 1 := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds
      (show s ∈ ball (0 : ℝ) ((n : ℝ) + 1) by rwa [mem_ball, Real.dist_0_eq_abs]))
      fun y hy ↦ ?_
    exact hρ1 n y (ball_subset_closedBall hy)
  refine ⟨3 * C, ρ, fun n ↦ hρ n ⊤, fun n ↦ ?_, fun n s ↦ ?_, fun n s ↦ ?_, fun s ↦ ?_⟩
  · exact .intro (isCompact_closedBall 0 (2 * ((n : ℝ) + 1))) fun x hx ↦ hρ0 n x (not_le.1 hx)
  · rw [abs_of_nonneg (hρ01 n s).1]
    exact (hρ01 n s).2
  · rcases lt_or_ge |s| ((n : ℝ) + 1) with hs | -
    · rw [(hloc n s hs).deriv_eq, deriv_const, abs_zero]
      positivity
    rw [(hd n s).hasDerivAt.deriv]
    rcases lt_or_ge (2 * ((n : ℝ) + 1)) |s| with hs' | hs'
    · have h0 : ρ' n s 1 = 0 := by
        rw [hd0 n s (by rwa [Real.dist_0_eq_abs]), zero_apply]
      rw [h0, abs_zero]
      positivity
    -- on the annulus `n + 1 ≤ |s| ≤ 2 (n + 1)`, `C / (n + 1) ≤ 3 C / (1 + |s|)`
    have h₁ : |ρ' n s 1| ≤ C * ((n : ℝ) + 1)⁻¹ := by
      refine ((ρ' n s).le_opNorm 1).trans ?_
      rw [norm_one, mul_one]
      exact hdC n s
    refine h₁.trans ?_
    rw [mul_comm 3 C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 + |s|)⁻¹ * (1 + |s|) := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ (1 + |s|)⁻¹ * (3 * ((n : ℝ) + 1)) := by
          gcongr
          linarith
      _ = 3 * (1 + |s|)⁻¹ * ((n : ℝ) + 1) := by ring
  · filter_upwards [eventually_gt_atTop ⌈|s|⌉₊] with n hn
    have hs : |s| < (n : ℝ) + 1 := by
      have := Nat.le_ceil |s|
      have : (⌈|s|⌉₊ : ℝ) < n := by exact_mod_cast hn
      linarith
    exact ⟨(hloc n s hs).self_of_nhds, by rw [(hloc n s hs).deriv_eq, deriv_const]⟩

end ScaledCutoff

section CutoffDecay

open Metric

variable {G : Type*} [NormedSpace ℝ E] [NormedAddCommGroup G]

/-- **Cutoff derivative against decaying data.** Let `χ` equal `1` on the closed ball of radius
`R` about the origin and `0` outside radius `2 R`, with `‖Dχ‖ ≤ A`. If `‖x‖ ‖u x‖ ≤ M` for
`R ≤ ‖x‖ ≤ 2 R`, then `‖Dχ‖ ‖u‖` is at most `A (M / R)` on the closed ball of radius `2 R` and
vanishes outside it. -/
theorem norm_fderiv_mul_norm_le_indicator {χ : E → ℝ} {u : E → G} {R A M : ℝ}
    (hM : 0 ≤ M) (hχ1 : ∀ x ∈ closedBall (0 : E) R, χ x = 1)
    (hχ0 : ∀ x, 2 * R < dist x 0 → χ x = 0) (hA : ∀ x, ‖fderiv ℝ χ x‖ ≤ A)
    (hu : ∀ x : E, R ≤ ‖x‖ → ‖x‖ ≤ 2 * R → ‖x‖ * ‖u x‖ ≤ M) (x : E) :
    ‖fderiv ℝ χ x‖ * ‖u x‖ ≤ (closedBall (0 : E) (2 * R)).indicator (fun _ ↦ A * (M / R)) x := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  -- Off the annulus `R ≤ ‖x‖ ≤ 2 R` the cutoff is locally constant, so `Dχ x = 0`.
  have hzero : fderiv ℝ χ x = 0 → ‖fderiv ℝ χ x‖ * ‖u x‖ ≤
      (closedBall (0 : E) (2 * R)).indicator (fun _ ↦ A * (M / R)) x := fun h ↦ by
    rw [h, norm_zero, zero_mul]
    by_cases hx : x ∈ closedBall (0 : E) (2 * R)
    · have : 0 ≤ R := by linarith [mem_closedBall_zero_iff.1 hx, norm_nonneg x]
      rw [Set.indicator_of_mem hx]
      positivity
    · rw [Set.indicator_of_notMem hx]
  rcases lt_or_ge ‖x‖ R with hx | hx
  · refine hzero ?_
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
      exact hχ1 y (ball_subset_closedBall hy)
    rw [hev.fderiv_eq, fderiv_const_apply]
  rcases lt_or_ge (2 * R) ‖x‖ with hx' | hx'
  · refine hzero ?_
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : E | 2 * R < dist y 0} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      filter_upwards [hopen.mem_nhds (by simpa using hx')] with y hy
      exact hχ0 y hy
    rw [hev.fderiv_eq, fderiv_const_apply]
  rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hx')]
  have hR0 : 0 ≤ R := by linarith [norm_nonneg x]
  rcases hR0.eq_or_lt with rfl | hR
  · -- `R = 0`: the cutoff is `1` at the origin and `0` elsewhere, so it has no derivative there
    rw [div_zero, mul_zero]
    have hx0 : x = 0 := norm_le_zero_iff.1 (by linarith)
    subst hx0
    have : fderiv ℝ χ 0 = 0 := by
      rcases subsingleton_or_nontrivial E with hE | hE
      · exact ContinuousLinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]
      · refine fderiv_zero_of_not_differentiableAt fun hd ↦ ?_
        have h1 : Filter.Tendsto χ (𝓝[≠] (0 : E)) (𝓝 (χ 0)) :=
          hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h0 : Filter.Tendsto χ (𝓝[≠] (0 : E)) (𝓝 0) :=
          tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun y hy ↦
            (hχ0 y (by simpa using mem_compl_singleton_iff.1 hy)).symm
        have := tendsto_nhds_unique h1 h0
        simp [hχ1 0 (mem_closedBall_self le_rfl)] at this
    simp [this]
  have hux : ‖u x‖ ≤ M / R := by
    rw [le_div_iff₀ hR]
    calc ‖u x‖ * R ≤ ‖u x‖ * ‖x‖ := by gcongr
      _ = ‖x‖ * ‖u x‖ := mul_comm _ _
      _ ≤ M := hu x hx hx'
  exact mul_le_mul (hA x) hux (norm_nonneg _) hA0

end CutoffDecay

end TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space-time cut-off `(t, x) ↦ χ (s • x) * φ (t, x)` of a function vanishing outside the time
interval `(a, b)` has compact support, for every nonzero scale `s`. -/
theorem hasCompactSupport_cutoff_mul [FiniteDimensional ℝ E] {a b : ℝ} {φ : ℝ × E → ℝ}
    (χ : ContDiffBump (0 : E)) {s : ℝ} (hs : s ≠ 0)
    (hzero : ∀ q : ℝ × E, q.1 ∉ Ioo a b → φ q = 0) :
    HasCompactSupport fun q : ℝ × E ↦ χ (s • q.2) * φ q := by
  have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs
  refine HasCompactSupport.intro ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : E) (χ.rOut / ‖s‖))) fun q hq ↦ ?_
  by_cases ht : q.1 ∈ Icc a b
  · have hx : χ.rOut / ‖s‖ < ‖q.2‖ := by
      by_contra hle
      exact hq ⟨ht, by simpa using not_lt.1 hle⟩
    have : χ (s • q.2) = 0 := χ.zero_of_le_dist <| by
      rw [dist_zero_right, norm_smul]
      exact ((div_lt_iff₀ hs').1 hx).le.trans_eq (mul_comm _ _)
    simp [this]
  · simp [hzero q fun h ↦ ht (Ioo_subset_Icc_self h)]

variable [HasContDiffBump E]

/-- The derivative of a cut-off `p ↦ χ (s • A p) * φ p` at `q` in the direction `v`, for a
continuous linear map `A`. For `A = ContinuousLinearMap.snd ℝ ℝ E` and `v = (1, w)` this is a
cut-off in space of a function of time and space, for `A = ContinuousLinearMap.id ℝ E` a cut-off in
all variables. -/
theorem fderiv_cutoff_mul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → ℝ}
    {q : F} (hφd : DifferentiableAt ℝ φ q) (χ : ContDiffBump (0 : E)) (A : F →L[ℝ] E) (s : ℝ)
    (v : F) :
    fderiv ℝ (fun p ↦ χ (s • A p) * φ p) q v =
      χ (s • A q) * fderiv ℝ φ q v + φ q * fderiv ℝ χ (s • A q) (s • A v) := by
  have hc : HasFDerivAt (fun p ↦ χ (s • A p)) ((fderiv ℝ χ (s • A q)).comp (s • A)) q :=
    ((χ.contDiff (n := 1)).differentiable_one _).hasFDerivAt.comp q (A.hasFDerivAt.const_smul s)
  rw [fderiv_fun_mul hc.differentiableAt hφd, hc.fderiv]
  simp

/-- Multiplying by a value of a bump function does not increase the norm. -/
theorem norm_cutoff_mul_le (χ : ContDiffBump (0 : E)) (x : E) (c : ℝ) : ‖χ x * c‖ ≤ ‖c‖ := by
  rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

/-- A one-sided bound on the derivative of a cut-off `p ↦ χ (s • A p) * φ p` at `q` in the
direction `v`. If the derivative of `φ` in this direction is at most `l`, then that of the cut-off
is at most the positive part of `l` plus `B * (D * ‖s • A v‖)`, where `B` bounds `φ` at `q` and `D`
bounds the derivative of `χ` at `s • A q`. No bound on the derivative of `φ` from below, or in other
directions, is needed. -/
theorem fderiv_cutoff_mul_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → ℝ}
    {q : F} (hφd : DifferentiableAt ℝ φ q) (χ : ContDiffBump (0 : E)) (A : F →L[ℝ] E) {s B D l : ℝ}
    {v : F} (hB : ‖φ q‖ ≤ B) (hD : ‖fderiv ℝ χ (s • A q)‖ ≤ D) (hl : fderiv ℝ φ q v ≤ l) :
    fderiv ℝ (fun p ↦ χ (s • A p) * φ p) q v ≤ max l 0 + B * (D * ‖s • A v‖) := by
  rw [fderiv_cutoff_mul_apply hφd χ A s v]
  refine add_le_add ((mul_le_mul_of_nonneg_left (hl.trans (le_max_left _ _)) χ.nonneg).trans
    (mul_le_of_le_one_left (le_max_right _ _) χ.le_one)) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul hB ((fderiv ℝ χ (s • A q)).le_of_opNorm_le hD _) (abs_nonneg _)
    ((norm_nonneg _).trans hB)

/-- The bound on the expression
`χ (s • q.2) * fderiv ℝ φ q (1, w) + φ q * fderiv ℝ χ (s • q.2) (s • w)`, which
`ContDiffBump.fderiv_cutoff_mul_apply` identifies with the derivative at `q`, applied to `(1, w)`,
of the cut-off `(t, x) ↦ χ (s • x) * φ (t, x)` when `φ` is differentiable at `q`. The statement
itself assumes no differentiability: the cut-off does not increase the derivative of `φ`, whose
norm is at most `C`, and the derivative of `χ`, applied to `s • w`, contributes at most
`B * D * (1 + ‖w‖)`, where `B` bounds `φ` and `D` bounds the derivative of `χ` (for `‖s‖ ≤ 1`); so
the bound is `(C + B * D) * (1 + ‖w‖)`. -/
theorem norm_cutoff_fderiv_le (χ : ContDiffBump (0 : E)) {φ : ℝ × E → ℝ} {C D B : ℝ}
    {q : ℝ × E} (hC : ‖fderiv ℝ φ q‖ ≤ C) {s : ℝ} (hD : ‖fderiv ℝ χ (s • q.2)‖ ≤ D)
    (hB : ‖φ q‖ ≤ B) (hs : ‖s‖ ≤ 1) (w : E) :
    ‖χ (s • q.2) * fderiv ℝ φ q (1, w) + φ q * fderiv ℝ χ (s • q.2) (s • w)‖ ≤
      (C + B * D) * (1 + ‖w‖) := by
  have hsw : ‖s • w‖ ≤ 1 + ‖w‖ := by
    rw [norm_smul]
    nlinarith [norm_nonneg w, norm_nonneg s]
  simpa only [smul_eq_mul, one_mul, ← add_mul] using
    (fderiv ℝ φ q).norm_smul_apply_add_smul_apply_le (fderiv ℝ χ (s • q.2))
      (a := χ (s • q.2)) (b := φ q) (v := (1, w)) (w := s • w) (A := 1) (R := 1 + ‖w‖)
      (by simpa only [Real.norm_of_nonneg χ.nonneg] using χ.le_one) hB hC hD
      (norm_prod_le_iff.2 ⟨by simp, by simp⟩) hsw

/-- As the scale `s i` tends to `0` along a filter `l`, the cut-off factor `χ (s i • x)` tends to
`1` and the derivative term `fderiv ℝ χ (s i • x) (s i • w)` to `0`. -/
theorem tendsto_cutoff_fderiv_add (χ : ContDiffBump (0 : E)) {ι : Type*} {l : Filter ι}
    {s : ι → ℝ} (hs : Filter.Tendsto s l (𝓝 0)) (x w : E) (c d : ℝ) :
    Filter.Tendsto (fun i ↦ χ (s i • x) * c + d * fderiv ℝ χ (s i • x) (s i • w)) l
      (𝓝 c) := by
  have hDχ : Continuous (fderiv ℝ χ) := (χ.contDiff (n := 1)).continuous_fderiv one_ne_zero
  have hχ1 : Filter.Tendsto (fun i ↦ χ (s i • x)) l (𝓝 1) := by
    have hx : Filter.Tendsto (fun i ↦ s i • x) l (𝓝 0) := by simpa using hs.smul_const x
    have := (χ.continuous.tendsto 0).comp hx
    rwa [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] at this
  have hDχ0 : Filter.Tendsto (fun i ↦ fderiv ℝ χ (s i • x) (s i • w)) l (𝓝 0) := by
    have hcont : Continuous fun p : E × E ↦ fderiv ℝ χ p.1 p.2 :=
      (hDχ.comp continuous_fst).clm_apply continuous_snd
    have h0 : Filter.Tendsto (fun i ↦ (s i • x, s i • w)) l (𝓝 ((0 : E), (0 : E))) := by
      simpa using (hs.smul_const x).prodMk_nhds (hs.smul_const w)
    simpa only [Function.comp_def, map_zero] using (hcont.tendsto (0, 0)).comp h0
  simpa using (hχ1.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hDχ0)

end ContDiffBump
