/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.ZeroAtInfty
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import TauCeti.Analysis.Sobolev.GraphStep.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Superposition operators on Sobolev paths

Let `F` be a finite-dimensional normed space (the assumption is `ProperSpace F`), let `G` be a
Banach space, and let `ψ : ℝ × F → G` be a map depending on time. The superposition operator
`ξ ↦ (s ↦ ψ (s, ξ s))` acts on paths `ξ ∈ W^{1,p}(ℝ, F)`, `1 ≤ p < ∞`, read through their
continuous representatives `TauCeti.WeakDerivStep.toZeroAtInfty`. This file constructs it with
values in `W^{1,p}(ℝ, G)` and proves that it is smooth, when `ψ` is defined and smooth on an open
set `O ⊆ ℝ × F` and is stationary for `s ≤ a` and for `s ≥ b` (`TauCeti.IsStationaryAtEnds`), and
when it sends the zero path to the zero path near `±∞`: `ψ (a, 0) = 0` and `ψ (b, 0) = 0`.

These are the coordinate changes between charts on spaces of paths in a manifold: two charts along
paths with the same ends differ by a time-dependent change of coordinates which is stationary near
`±∞` and fixes the origin there. The line is not compact, so smoothness of `ψ` alone gives no
uniform control of its derivatives along a path. This control comes from stationarity: since `ξ`
vanishes at infinity, the points `(s, ξ s)`, with `s` moved into `[a, b]`, stay a positive distance
inside a compact subset of `O`. This is where `F` has to be finite-dimensional: closed balls of `F`
are then compact. The definition of the operator only needs `F` to be a Banach space.

## Main definitions

* `TauCeti.IsStationaryAtEnds`: a set `O ⊆ ℝ × F` and a map on it do not depend on the time `s` for
  `s ≤ a` and for `s ≥ b`, and `O` contains the origin at these times.
* `TauCeti.WeakDerivStep.lineSuperposition`: the superposition operator from `W^{1,p}(ℝ, F)` to
  `W^{1,p}(ℝ, G)`.
* `TauCeti.WeakDerivStep.lineMultiplication`: multiplication of `Lᵖ(ℝ, G)` by the values of an
  operator-valued map along a path in `W^{1,p}(ℝ, F)`.

## Main results

* `TauCeti.WeakDerivStep.isOpen_setOf_forall_mk_mem`: the paths with graph in `O` form an open set.
* `TauCeti.WeakDerivStep.toZeroAtInfty_lineSuperposition_apply`: the superposition operator is
  computed pointwise.
* `TauCeti.WeakDerivStep.weakFDeriv_lineSuperposition_ae`: the chain rule for its weak derivative.
* `TauCeti.WeakDerivStep.contDiffOn_lineSuperposition`: if `ψ` is `C^{n+1}` on `O`, then the
  superposition operator is `C^n` on the paths with graph in `O`.
* `TauCeti.WeakDerivStep.contDiffOn_prev_lineSuperposition`,
  `TauCeti.WeakDerivStep.hasFDerivAt_prev_lineSuperposition`: with values in `Lᵖ(ℝ, G)`, the
  superposition operator is as regular as `ψ`, and its derivative is multiplication by the partial
  derivative of `ψ` in space.
* `TauCeti.WeakDerivStep.contDiffOn_lineMultiplication`: if `c` is operator-valued, stationary at
  the ends and `C^n` on `O`, then multiplication by `s ↦ c (s, ξ s)` is a `C^n` function of `ξ`, as
  an operator between `Lᵖ` spaces.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A (superposition operators on Sobolev paths and the charts they give).
* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology ZeroAtInfty

namespace TauCeti

/-! ### Maps stationary at the ends -/

/-- A set `O ⊆ ℝ × F` and a map `ψ` on it are **stationary at the ends** `(-∞, a]` and `[b, ∞)` if
they do not depend on the time `s` for `s ≤ a` and for `s ≥ b`, and `O` contains the origin of `F`
at these times. The time `s` is moved into `[a, b]` by `s ↦ max a (min b s)`. -/
structure IsStationaryAtEnds {F G : Type*} [Zero F] (a b : ℝ) (O : Set (ℝ × F))
    (ψ : ℝ × F → G) : Prop where
  /-- The two ends do not overlap. -/
  le : a ≤ b
  /-- The slices of `O` are constant on each end. -/
  mk_mem_iff (s : ℝ) (v : F) : (s, v) ∈ O ↔ (max a (min b s), v) ∈ O
  /-- The map does not depend on the time on each end. -/
  apply_mk {s : ℝ} {v : F} (h : (s, v) ∈ O) : ψ (s, v) = ψ (max a (min b s), v)
  /-- The origin lies in the slice of `O` on the left end. -/
  left_mem : (a, (0 : F)) ∈ O
  /-- The origin lies in the slice of `O` on the right end. -/
  right_mem : (b, (0 : F)) ∈ O

namespace IsStationaryAtEnds

/-- Two times with the same truncation to `[a, b]` give the same slice of `O`. -/
theorem mk_mem_iff_of_clamp_eq {F G : Type*} [Zero F] {a b : ℝ} {O : Set (ℝ × F)}
    {ψ : ℝ × F → G} (h : IsStationaryAtEnds a b O ψ) {s t : ℝ}
    (hst : max a (min b s) = max a (min b t)) (v : F) : (s, v) ∈ O ↔ (t, v) ∈ O := by
  rw [h.mk_mem_iff s, hst, ← h.mk_mem_iff]

/-- The map takes the same value at two times with the same truncation to `[a, b]`. -/
theorem apply_mk_of_clamp_eq {F G : Type*} [Zero F] {a b : ℝ} {O : Set (ℝ × F)}
    {ψ : ℝ × F → G} (h : IsStationaryAtEnds a b O ψ) {s t : ℝ}
    (hst : max a (min b s) = max a (min b t)) {v : F} (hv : (s, v) ∈ O) :
    ψ (s, v) = ψ (t, v) := by
  rw [h.apply_mk hv, h.apply_mk ((h.mk_mem_iff_of_clamp_eq hst v).1 hv), hst]

/-- A map stationary at two ends is stationary at any smaller ends. -/
theorem mono {F G : Type*} [Zero F] {a b : ℝ} {O : Set (ℝ × F)} {ψ : ℝ × F → G}
    (h : IsStationaryAtEnds a b O ψ) {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    IsStationaryAtEnds a' b' O ψ := by
  have hc (s : ℝ) : max a (min b (max a' (min b' s))) = max a (min b s) := by
    have := h.le
    grind
  refine ⟨ha.trans (h.le.trans hb), fun s v ↦ h.mk_mem_iff_of_clamp_eq (hc s).symm v,
    fun hs ↦ h.apply_mk_of_clamp_eq (hc _).symm hs, ?_, ?_⟩
  · rw [h.mk_mem_iff, min_eq_right (ha.trans h.le), max_eq_left ha]
    exact h.left_mem
  · rw [h.mk_mem_iff, min_eq_left hb, max_eq_right h.le]
    exact h.right_mem

/-- The composite of a map stationary at the ends with any map is stationary at the ends. -/
theorem comp_left {F G Z : Type*} [Zero F] {a b : ℝ} {O : Set (ℝ × F)} {ψ : ℝ × F → G}
    (h : IsStationaryAtEnds a b O ψ) (g : G → Z) : IsStationaryAtEnds a b O (fun z ↦ g (ψ z)) :=
  { h with apply_mk := fun hs ↦ congrArg g (h.apply_mk hs) }

variable {F G : Type*} [NormedAddCommGroup F] {a b : ℝ} {O : Set (ℝ × F)} {ψ : ℝ × F → G}

/-- The points `(s, u s)` of a path `u` vanishing at infinity with graph in `O`, with `s` moved into
`[a, b]`, stay a positive distance inside a compact subset of `O`. -/
private theorem exists_isCompact_ball_subset [ProperSpace F] (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) {u : C₀(ℝ, F)} (hu : ∀ s, (s, u s) ∈ O) :
    ∃ δ > 0, ∃ K ⊆ O, IsCompact K ∧ ∀ s, ball (max a (min b s), u s) δ ⊆ K := by
  -- Far out, the points lie in small balls about `(a, 0)` and `(b, 0)`; the rest is compact.
  obtain ⟨ε, hε, hεa, hεb⟩ : ∃ ε > 0, closedBall (a, (0 : F)) ε ⊆ O ∧
      closedBall (b, (0 : F)) ε ⊆ O := by
    obtain ⟨ε₁, h₁, hs₁⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds h.left_mem)
    obtain ⟨ε₂, h₂, hs₂⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds h.right_mem)
    exact ⟨min ε₁ ε₂, lt_min h₁ h₂, (closedBall_subset_closedBall (min_le_left _ _)).trans hs₁,
      (closedBall_subset_closedBall (min_le_right _ _)).trans hs₂⟩
  obtain ⟨R, hR⟩ : ∃ R, ∀ s, R < |s| → ‖u s‖ < ε := by
    have hu₀ := u.zero_at_infty'
    rw [← cobounded_eq_cocompact] at hu₀
    obtain ⟨R, -, hR⟩ := ((hasBasis_cobounded_compl_closedBall (0 : ℝ)).tendsto_iff
      nhds_basis_ball).1 hu₀ ε hε
    exact ⟨R, fun s hs ↦ mem_ball_zero_iff.1 (hR s (by simpa using hs))⟩
  set T := max R (max |a| |b|)
  set C := (fun s ↦ (max a (min b s), u s)) '' Icc (-T) T ∪
    (closedBall (a, (0 : F)) ε ∪ closedBall (b, (0 : F)) ε)
  have hC : IsCompact C := (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
  have hCO : C ⊆ O := union_subset (by rintro _ ⟨s, -, rfl⟩; exact (h.mk_mem_iff s _).1 (hu s))
    (union_subset hεa hεb)
  have hmem (s : ℝ) : (max a (min b s), u s) ∈ C := by
    by_cases hs : |s| ≤ T
    · exact .inl ⟨s, abs_le.1 hs, rfl⟩
    have hs' := not_le.1 hs
    have hsmall := (hR s ((le_max_left _ _).trans_lt hs')).le
    have hb := (le_abs_self b).trans ((le_max_right _ _).trans (le_max_right R (max |a| |b|)))
    have ha' := (neg_abs_le a).trans' (neg_le_neg
      ((le_max_left _ _).trans (le_max_right R (max |a| |b|))))
    rcases lt_abs.1 hs' with hs' | hs'
    · refine .inr (.inr ?_)
      rw [min_eq_left (hb.trans hs'.le), max_eq_right h.le, mem_closedBall, Prod.dist_eq]
      simpa [hε.le] using hsmall
    · refine .inr (.inl ?_)
      have : s ≤ a := by linarith
      rw [min_eq_right (this.trans h.le), max_eq_left this, mem_closedBall, Prod.dist_eq]
      simpa [hε.le] using hsmall
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_cthickening_subset_open hO hCO
  exact ⟨δ, hδ, _, hδO, hC.cthickening, fun s ↦
    (ball_subset_thickening (hmem s) δ).trans (thickening_subset_cthickening _ _)⟩

variable [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On each end, the partial derivative of a stationary map in the time variable vanishes. -/
theorem fderiv_apply_one_zero (h : IsStationaryAtEnds a b O ψ) {s : ℝ} {v : F}
    (hs : s ≤ a ∨ b ≤ s) (hv : (s, v) ∈ O) : fderiv ℝ ψ (s, v) (1, 0) = 0 := by
  -- Where `ψ` is not differentiable, its derivative is zero by convention.
  by_cases hψ : DifferentiableAt ℝ ψ (s, v)
  swap
  · simp [fderiv_zero_of_not_differentiableAt hψ]
  -- Along the end, `ψ (·, v)` is constant, and an end is a set of unique differentiability.
  have hd : HasDerivAt (fun t : ℝ ↦ ψ (t, v)) (fderiv ℝ ψ (s, v) (1, 0)) s :=
    hψ.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))
  have key {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hsI : s ∈ I)
      (hclamp : ∀ t ∈ I, max a (min b s) = max a (min b t)) :
      fderiv ℝ ψ (s, v) (1, 0) = 0 := by
    have hc : ∀ t ∈ I, ψ (t, v) = ψ (s, v) := fun t ht ↦
      (h.apply_mk_of_clamp_eq (hclamp t ht) hv).symm
    exact (hI s hsI).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const s _ (ψ (s, v))).congr hc (hc s hsI))
  rcases hs with hs | hs
  · exact key (uniqueDiffOn_Iic a) hs fun t (ht : t ≤ a) ↦ by
      rw [min_eq_right (ht.trans h.le), max_eq_left ht, min_eq_right (hs.trans h.le),
        max_eq_left hs]
  · exact key (uniqueDiffOn_Ici b) hs fun t (ht : b ≤ t) ↦ by
      rw [min_eq_left ht, min_eq_left hs]

/-- The derivative of a map stationary at the ends is stationary at the ends. -/
theorem fderiv (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : DifferentiableOn ℝ ψ O) :
    IsStationaryAtEnds a b O (fderiv ℝ ψ) where
  le := h.le
  mk_mem_iff := h.mk_mem_iff
  left_mem := h.left_mem
  right_mem := h.right_mem
  apply_mk {s v} hv := by
    have hv' := (h.mk_mem_iff s v).1 hv
    have hd := hψ.differentiableAt (hO.mem_nhds hv)
    have hd' := hψ.differentiableAt (hO.mem_nhds hv')
    by_cases hs : a ≤ s ∧ s ≤ b
    · rw [min_eq_right hs.2, max_eq_right hs.1]
    have hs' : s ≤ a ∨ b ≤ s := by grind
    have hm : max a (min b s) ≤ a ∨ b ≤ max a (min b s) := by have := h.le; grind
    -- The time derivatives vanish, and the space derivatives are those of the same map.
    refine ContinuousLinearMap.prod_ext ?_ ?_
    · ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      rw [h.fderiv_apply_one_zero hs' hv, h.fderiv_apply_one_zero hm hv']
    · have hsp (t : ℝ) (ht : DifferentiableAt ℝ ψ (t, v)) :
          (_root_.fderiv ℝ ψ (t, v)).comp (.inr ℝ ℝ F) = _root_.fderiv ℝ (fun w ↦ ψ (t, w)) v :=
        (ht.hasFDerivAt.comp v (hasFDerivAt_prodMk_right t v)).fderiv.symm
      rw [hsp s hd, hsp _ hd']
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(Continuous.prodMk_right s).continuousAt.preimage_mem_nhds
        (hO.mem_nhds hv)] with w hw using h.apply_mk hw

/-- The partial derivative in the space variable of a map stationary at the ends is stationary at
the ends. -/
theorem spatialFDeriv (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    (hψ : DifferentiableOn ℝ ψ O) :
    IsStationaryAtEnds a b O fun z ↦ _root_.spatialFDeriv (𝕜 := ℝ) ψ z.2 z.1 := by
  simpa only [spatialFDeriv_def] using (h.fderiv hO hψ).comp_left fun A ↦ A.comp (.inr ℝ ℝ F)

end IsStationaryAtEnds

/-! ### Sobolev paths and their superposition with a map -/

namespace WeakDerivStep

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {F G Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {O : Set (ℝ × F)} {ψ : ℝ × F → G}

/-- The bounded path `s ↦ (max a (min b s), 0)`. -/
private def clampBCF (F : Type*) [NormedAddCommGroup F] (a b : ℝ) : ℝ →ᵇ ℝ × F :=
  .ofNormedAddCommGroup (fun s ↦ (max a (min b s), 0)) (by fun_prop) (|a| + |b|) fun s ↦ by
    have h₁ := neg_abs_le a
    have h₂ := le_abs_self a
    have h₃ := neg_abs_le b
    have h₄ := le_abs_self b
    have : |max a (min b s)| ≤ |a| + |b| := abs_le.2 (by grind)
    simpa [Prod.norm_def] using this

/-- The bounded path `s ↦ (max a (min b s), ξ s)` of a Sobolev path `ξ`. -/
private def graphBCF (hp : p ≠ ∞) (a b : ℝ) (ξ : SobolevPath p F) : ℝ →ᵇ ℝ × F :=
  clampBCF F a b + (ContinuousLinearMap.inr ℝ ℝ F).compLeftContinuousBounded ℝ
    (ZeroAtInftyContinuousMap.toBCFₗᵢ ℝ (toZeroAtInfty hp ξ))

private theorem graphBCF_apply (hp : p ≠ ∞) (ξ : SobolevPath p F) (s : ℝ) :
    graphBCF hp a b ξ s = (max a (min b s), toZeroAtInfty hp ξ s) := by
  simp [graphBCF, clampBCF]

private theorem contDiff_graphBCF (hp : p ≠ ∞) {n : WithTop ℕ∞} :
    ContDiff ℝ n (graphBCF (F := F) hp a b) :=
  contDiff_const.add (((ContinuousLinearMap.inr ℝ ℝ F).compLeftContinuousBounded ℝ).comp
    ((ZeroAtInftyContinuousMap.toBCFₗᵢ ℝ).toContinuousLinearMap.comp (toZeroAtInfty hp))).contDiff

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
/-- Around a Sobolev path with graph in `O`, the graphs of the nearby paths stay in one compact
subset of `O`, after moving the time into `[a, b]`. -/
private theorem exists_isCompact_eventually (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    ∃ δ > 0, ∃ K ⊆ O, IsCompact K ∧ (∀ s, ball (graphBCF hp a b ξ₀ s) δ ⊆ K) ∧
      ∀ᶠ ξ in 𝓝 ξ₀, ∀ s, graphBCF hp a b ξ s ∈ ball (graphBCF hp a b ξ₀ s) δ := by
  obtain ⟨δ, hδ, K, hKO, hK, hb⟩ := h.exists_isCompact_ball_subset hO hξ₀
  refine ⟨δ, hδ, K, hKO, hK, fun s ↦ by simpa only [graphBCF_apply] using hb s, ?_⟩
  filter_upwards [(contDiff_graphBCF (n := 0) hp).continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds _ hδ)] with ξ hξ s
  exact (BoundedContinuousFunction.dist_coe_le_dist s).trans_lt hξ

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
/-- **The Sobolev paths with graph in an open set form an open set**, when the open set is
stationary at the ends. -/
theorem isOpen_setOf_forall_mk_mem (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) :
    IsOpen {ξ : SobolevPath p F | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} := by
  refine isOpen_iff_mem_nhds.2 fun ξ₀ hξ₀ ↦ ?_
  obtain ⟨δ, -, K, hKO, -, hball, hev⟩ := exists_isCompact_eventually hp h hO hξ₀
  filter_upwards [hev] with ξ hξ s
  rw [h.mk_mem_iff, ← graphBCF_apply hp]
  exact hKO (hball s (hξ s))

omit [NormedSpace ℝ Z] in
/-- The superposition of a map stationary at the ends with a Sobolev path is computed
pointwise. -/
private theorem compLeft_graphBCF_apply (hp : p ≠ ∞) {c : ℝ × F → Z}
    (h : IsStationaryAtEnds a b O c) (hO : IsOpen O) (hc : ContinuousOn c O) {ξ : SobolevPath p F}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) (s : ℝ) :
    (graphBCF hp a b ξ).compLeft c s = c (s, toZeroAtInfty hp ξ s) := by
  obtain ⟨δ, hδ, K, hKO, hK, hball, -⟩ := exists_isCompact_eventually hp h hO hξ
  rw [BoundedContinuousFunction.compLeft_apply_of_isCompact hK (hc.mono hKO)
    fun s ↦ hball s (mem_ball_self hδ), graphBCF_apply, ← h.apply_mk (hξ s)]

/-- Superposition with a `C^n` map stationary at the ends is `C^n` into the bounded continuous
functions. -/
private theorem contDiffAt_compLeft_graphBCF (hp : p ≠ ∞) {c : ℝ × F → Z} {n : ℕ}
    (h : IsStationaryAtEnds a b O c) (hO : IsOpen O) (hc : ContDiffOn ℝ n c O)
    {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    ContDiffAt ℝ n (fun ξ ↦ (graphBCF hp a b ξ).compLeft c) ξ₀ := by
  obtain ⟨δ, hδ, K, hKO, hK, hball, -⟩ := exists_isCompact_eventually hp h hO hξ₀
  exact (BoundedContinuousFunction.contDiffAt_compLeft hc (hO.mem_nhdsSet.2 hKO) hK hδ
    hball).comp ξ₀ (contDiff_graphBCF hp).contDiffAt

/-! ### Multiplication by a map evaluated along a path -/

/-- The class in `Lᵠ` of the composite of a Sobolev path with a map, when it lies in `Lᵠ`. -/
private abbrev compLp (q : ℝ≥0∞) (hp : p ≠ ∞) (c : ℝ × F → Z) (ξ : SobolevPath p F) : Lp Z q μ₀ :=
  curryLp q μ₀ (fun z : SobolevPath p F × ℝ ↦ c (z.2, toZeroAtInfty hp z.1 z.2)) ξ

private theorem compLp_top_eq (hp : p ≠ ∞) {c : ℝ × F → Z} (h : IsStationaryAtEnds a b O c)
    (hO : IsOpen O) (hc : ContinuousOn c O) {ξ : SobolevPath p F}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    compLp ∞ hp c ξ = BoundedContinuousFunction.toLpTop μ₀ ℝ ((graphBCF hp a b ξ).compLeft c) := by
  have hae : BoundedContinuousFunction.toLpTop μ₀ ℝ ((graphBCF hp a b ξ).compLeft c) =ᵐ[μ₀]
      fun s ↦ c (s, toZeroAtInfty hp ξ s) :=
    (BoundedContinuousFunction.coeFn_toLpTop μ₀ _).trans
      (.of_forall (compLeft_graphBCF_apply hp h hO hc hξ))
  exact Lp.ext ((coeFn_curryLp ((Lp.memLp _).ae_eq hae)).trans hae.symm)

omit [ProperSpace F] in
/-- **Multiplication by an operator-valued map along a Sobolev path**: the operator
`η ↦ (s ↦ c (s, ξ s) (η s))` from `Lᵖ(ℝ, G)` to `Lᵖ(ℝ, Z)`, for a map `c : ℝ × F → (G →L[ℝ] Z)` and
a path `ξ ∈ W^{1,p}(ℝ, F)`, read through its continuous representative. It takes the value `0` at
the paths for which `s ↦ c (s, ξ s)` is not essentially bounded. If `F` is finite-dimensional
(proper) and `c` is continuous on an open set `O` and stationary at the ends, then
`TauCeti.WeakDerivStep.coeFn_lineMultiplication` excludes this for the paths with graph in `O`. -/
def lineMultiplication [CompleteSpace F] (hp : p ≠ ∞) (c : ℝ × F → G →L[ℝ] Z)
    (ξ : SobolevPath p F) :
    Lp G p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      Lp Z p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  Lp.operatorMultiplication p (compLp ∞ hp c ξ)

/-- Multiplication by a map along a Sobolev path is computed pointwise. -/
theorem coeFn_lineMultiplication (hp : p ≠ ∞) {c : ℝ × F → G →L[ℝ] Z}
    (h : IsStationaryAtEnds a b O c) (hO : IsOpen O) (hc : ContinuousOn c O) {ξ : SobolevPath p F}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O)
    (η : Lp G p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    lineMultiplication hp c ξ η =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ c (s, toZeroAtInfty hp ξ s) (η s) := by
  rw [lineMultiplication, compLp_top_eq hp h hO hc hξ]
  filter_upwards [Lp.operatorMultiplication_ae
      (BoundedContinuousFunction.toLpTop μ₀ ℝ ((graphBCF hp a b ξ).compLeft c)) η,
    BoundedContinuousFunction.coeFn_toLpTop μ₀ (𝕜 := ℝ) ((graphBCF hp a b ξ).compLeft c)]
    with s h₁ h₂
  rw [h₁, h₂, compLeft_graphBCF_apply hp h hO hc hξ]

private theorem contDiffAt_lineMultiplication (hp : p ≠ ∞) {c : ℝ × F → G →L[ℝ] Z} {n : ℕ}
    (h : IsStationaryAtEnds a b O c) (hO : IsOpen O) (hc : ContDiffOn ℝ n c O)
    {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    ContDiffAt ℝ n (lineMultiplication (p := p) hp c) ξ₀ := by
  refine (((Lp.operatorMultiplication (𝕜 := ℝ) (E := G) (F := Z) (μ := μ₀) p).comp
    (BoundedContinuousFunction.toLpTop μ₀ ℝ)).contDiff.contDiffAt.comp ξ₀
      (contDiffAt_compLeft_graphBCF hp h hO hc hξ₀)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀] with ξ hξ
  rw [lineMultiplication, compLp_top_eq hp h hO hc.continuousOn hξ, Function.comp_apply,
    ContinuousLinearMap.comp_apply]

/-- **Regularity of multiplication along Sobolev paths.** If `c` is `C^n` on the open set `O` and
stationary at the ends, then the operator of multiplication by `s ↦ c (s, ξ s)` on `Lᵖ` is a `C^n`
function of the Sobolev path `ξ` with graph in `O`, for the operator norm. No derivative is lost. -/
theorem contDiffOn_lineMultiplication (hp : p ≠ ∞) {c : ℝ × F → G →L[ℝ] Z} {n : ℕ∞}
    (h : IsStationaryAtEnds a b O c) (hO : IsOpen O) (hc : ContDiffOn ℝ n c O) :
    ContDiffOn ℝ n (lineMultiplication (p := p) hp c)
      {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} := by
  induction n using ENat.recTopCoe with
  | top =>
    exact contDiffOn_infty.2 fun n _ hξ ↦ (contDiffAt_lineMultiplication hp h hO
      (hc.of_le (by exact_mod_cast le_top)) hξ).contDiffWithinAt
  | coe n =>
    exact fun _ hξ ↦ (contDiffAt_lineMultiplication hp h hO (by exact_mod_cast hc) hξ)
      |>.contDiffWithinAt

/-! ### The value of the superposition operator -/

/-- Near `±∞`, the composite of a Sobolev path with a map stationary at the ends and vanishing at
the origin there is bounded by a multiple of the path. -/
private theorem isBigO_cocompact (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    (hψ : DifferentiableOn ℝ ψ O) (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0) {ξ : SobolevPath p F}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    (fun s ↦ ψ (s, toZeroAtInfty hp ξ s)) =O[cocompact ℝ] toZeroAtInfty hp ξ := by
  have hzero := (toZeroAtInfty hp ξ).zero_at_infty'
  -- At a fixed time `c`, the map `ψ (c, ·)` is differentiable at the origin and vanishes there.
  have key {c : ℝ} (hc : (c, (0 : F)) ∈ O) (hc₀ : ψ (c, 0) = 0) :
      (fun s ↦ ψ (c, toZeroAtInfty hp ξ s)) =O[cocompact ℝ] toZeroAtInfty hp ξ := by
    have hd : HasFDerivAt (fun v ↦ ψ (c, v)) _ (0 : F) :=
      (hψ.differentiableAt (hO.mem_nhds hc)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right c 0)
    simpa [hc₀, Function.comp_def] using hd.isBigO_sub.comp_tendsto hzero
  rw [cocompact_eq_atBot_atTop] at key ⊢
  refine Asymptotics.IsBigO.sup ?_ ?_
  · refine ((key h.left_mem ha).mono le_sup_left).congr' ?_ .rfl
    filter_upwards [eventually_le_atBot a] with s hs
    rw [h.apply_mk (hξ s), min_eq_right (hs.trans h.le), max_eq_left hs]
  · refine ((key h.right_mem hb).mono le_sup_right).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop b] with s hs
    rw [h.apply_mk (hξ s), min_eq_left hs, max_eq_right h.le]

/-- The composite of a Sobolev path with a map stationary at the ends and vanishing at the origin
there lies in `Lᵖ`. -/
private theorem memLp_apply_toZeroAtInfty (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) (hψ : DifferentiableOn ℝ ψ O) (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    MemLp (fun s ↦ ψ (s, toZeroAtInfty hp ξ s)) p μ₀ := by
  obtain ⟨C, hC₀, hC⟩ := (isBigO_cocompact hp h hO hψ ha hb hξ).exists_nonneg
  obtain ⟨t, ht, hCt⟩ := mem_cocompact.1 hC.bound
  set M := ‖(graphBCF hp a b ξ).compLeft ψ‖
  have hM (s : ℝ) : ‖ψ (s, toZeroAtInfty hp ξ s)‖ ≤ M := by
    rw [← compLeft_graphBCF_apply hp h hO hψ.continuousOn hξ s]
    exact BoundedContinuousFunction.norm_coe_le_norm _ s
  have hg : MemLp (fun s ↦ C * ‖prev _ ξ s‖ + t.indicator (fun _ ↦ M) s) p μ₀ :=
    ((Lp.memLp (prev _ ξ)).norm.const_mul C).add (memLp_indicator_const p
      ht.measurableSet.nullMeasurableSet M
      (.inr ((Measure.restrict_apply_le _ _).trans_lt ht.measure_lt_top).ne))
  refine hg.mono' ?_ ?_
  · exact (hψ.continuousOn.comp_continuous (by fun_prop) hξ).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp ξ)] with s hs
    rw [hs]
    by_cases hst : s ∈ t
    · rw [indicator_of_mem hst]
      exact (hM s).trans (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hst, add_zero]
      exact hCt hst

private theorem coeFn_compLp (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) (hψ : DifferentiableOn ℝ ψ O) (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    compLp p hp ψ ξ =ᵐ[μ₀] fun s ↦ ψ (s, toZeroAtInfty hp ξ s) :=
  coeFn_curryLp (memLp_apply_toZeroAtInfty hp h hO hψ ha hb hξ)

/-- The derivative of the superposition operator with values in `Lᵖ`: multiplication by the
partial derivative of `ψ` along the path. -/
private def valueFDeriv (hp : p ≠ ∞) (ψ : ℝ × F → G) (ξ : SobolevPath p F) :
    SobolevPath p F →L[ℝ] Lp G p μ₀ :=
  (lineMultiplication hp (fun z ↦ spatialFDeriv (𝕜 := ℝ) ψ z.2 z.1) ξ).comp (prevL _)

private theorem coeFn_valueFDeriv (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O) {ξ : SobolevPath p F}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) (η : SobolevPath p F) :
    valueFDeriv hp ψ ξ η =ᵐ[μ₀] fun s ↦
      spatialFDeriv (𝕜 := ℝ) ψ (toZeroAtInfty hp ξ s) s (toZeroAtInfty hp η s) := by
  filter_upwards [coeFn_lineMultiplication hp (h.spatialFDeriv hO (hψ.differentiableOn one_ne_zero))
      hO (hψ.spatialFDeriv_of_isOpen hO (m := 0) (by simp)).continuousOn hξ (prev _ η),
    ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp η)] with s h₁ h₂
  rw [valueFDeriv, ContinuousLinearMap.comp_apply, prevL_apply, h₁, h₂]

/-- The first-order remainder of `ψ` along a Sobolev path is small compared with the increment of
the path, uniformly in time. -/
private theorem eventually_norm_sub_sub_le (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O) {ξ₀ : SobolevPath p F}
    (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝 ξ₀, ∀ s, ‖ψ (s, toZeroAtInfty hp ξ s) - ψ (s, toZeroAtInfty hp ξ₀ s) -
      spatialFDeriv (𝕜 := ℝ) ψ (toZeroAtInfty hp ξ₀ s) s (toZeroAtInfty hp (ξ - ξ₀) s)‖ ≤
        ε * ‖toZeroAtInfty hp (ξ - ξ₀) s‖ := by
  obtain ⟨δ, hδ, K, hKO, hK, hball, -⟩ := exists_isCompact_eventually hp h hO hξ₀
  have hdiff := hψ.differentiableOn one_ne_zero
  have hs := h.spatialFDeriv hO hdiff
  -- The derivative of `ψ` is uniformly continuous on the compact set containing the graphs.
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff_le.1 (hK.uniformContinuousOn_of_continuous
    ((hψ.continuousOn_fderiv_of_isOpen hO le_rfl).mono hKO)) ε hε
  filter_upwards [(contDiff_graphBCF (a := a) (b := b) (n := 0) hp).continuous.continuousAt
    |>.preimage_mem_nhds (ball_mem_nhds _ (lt_min hδ hη)),
    (isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀] with ξ hξ hξO s
  have hz : graphBCF hp a b ξ s ∈ ball (graphBCF hp a b ξ₀ s) (min δ η) :=
    (BoundedContinuousFunction.dist_coe_le_dist s).trans_lt hξ
  have hsub : ball (graphBCF hp a b ξ₀ s) (min δ η) ⊆ K :=
    (ball_subset_ball (min_le_left _ _)).trans (hball s)
  have hz₀ := mem_ball_self (x := graphBCF hp a b ξ₀ s) (lt_min hδ hη)
  have key := (convex_ball (graphBCF hp a b ξ₀ s) (min δ η)).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := ψ) (φ := fderiv ℝ ψ (graphBCF hp a b ξ₀ s)) (C := ε)
    (fun z hz' ↦ hdiff.differentiableAt (hO.mem_nhds (hKO (hsub hz'))))
    (fun z hz' ↦ by
      rw [← dist_eq_norm]
      exact hunif z (hsub hz') _ (hsub hz₀)
        ((mem_ball.1 hz').le.trans (min_le_right _ _))) hz₀ hz
  have hincr : graphBCF hp a b ξ s - graphBCF hp a b ξ₀ s =
      (0, toZeroAtInfty hp (ξ - ξ₀) s) := by
    simp [graphBCF_apply]
  rw [hincr] at key
  rw [h.apply_mk (hξO s), h.apply_mk (hξ₀ s), hs.apply_mk (hξ₀ s), ← graphBCF_apply hp,
    ← graphBCF_apply hp]
  simpa [spatialFDeriv_def, Prod.norm_def] using key

private theorem hasFDerivAt_compLp (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    HasFDerivAt (compLp p hp ψ) (valueFDeriv hp ψ ξ₀) ξ₀ := by
  have hdiff := hψ.differentiableOn one_ne_zero
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  filter_upwards [eventually_norm_sub_sub_le hp h hO hψ hξ₀ hε,
    (isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀] with ξ hξ hξO
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := prev _ (ξ - ξ₀)) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_prev_le _ _) hε.le)
  filter_upwards [
    Lp.coeFn_sub (compLp p hp ψ ξ - compLp p hp ψ ξ₀) (valueFDeriv hp ψ ξ₀ (ξ - ξ₀)),
    Lp.coeFn_sub (compLp p hp ψ ξ) (compLp p hp ψ ξ₀), coeFn_compLp hp h hO hdiff ha hb hξO,
    coeFn_compLp hp h hO hdiff ha hb hξ₀, coeFn_valueFDeriv hp h hO hψ hξ₀ (ξ - ξ₀),
    ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp (ξ - ξ₀))] with s h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅, h₆]
  exact hξ s

private theorem contDiffAt_compLp (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    {n : ℕ} (hψ : ContDiffOn ℝ (n + 1) ψ O) (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    ContDiffAt ℝ (n + 1) (compLp p hp ψ) ξ₀ := by
  have hψ₁ : ContDiffOn ℝ 1 ψ O := hψ.of_le (by simp)
  refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨valueFDeriv hp ψ,
    ⟨_, (isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀, fun ξ hξ ↦
      hasFDerivAt_compLp hp h hO hψ₁ ha hb hξ⟩, ?_⟩
  exact (contDiffAt_lineMultiplication hp
    (h.spatialFDeriv hO (hψ₁.differentiableOn one_ne_zero)) hO
    (hψ.spatialFDeriv_of_isOpen hO (m := n) le_rfl) hξ₀).clm_comp contDiffAt_const

/-! ### The weak derivative of the superposition operator -/

/-- The partial derivative in the time variable. -/
private def timeFDeriv (ψ : ℝ × F → G) (z : ℝ × F) : ℝ →L[ℝ] G :=
  (fderiv ℝ ψ z).comp (.inl ℝ ℝ F)

/-- The weak derivative of the superposition: the partial derivative in time, which is supported in
`[a, b]`, plus the partial derivative in space applied to the weak derivative of the path. -/
private def derivLp (hp : p ≠ ∞) (a b : ℝ) (ψ : ℝ × F → G) (ξ : SobolevPath p F) :
    Lp (ℝ →L[ℝ] G) p μ₀ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.holderL μ₀ ∞ p p
      (BoundedContinuousFunction.toLpTop μ₀ ℝ ((graphBCF hp a b ξ).compLeft (timeFDeriv ψ)))
      (indicatorConstLp p (measurableSet_Icc (a := a) (b := b))
        ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne (1 : ℝ)) +
    (ContinuousLinearMap.compL ℝ ℝ F G).holderL μ₀ ∞ p p
      (BoundedContinuousFunction.toLpTop μ₀ ℝ
        ((graphBCF hp a b ξ).compLeft fun z ↦ spatialFDeriv (𝕜 := ℝ) ψ z.2 z.1))
      (weakFDeriv _ ξ)

omit [ProperSpace F] in
private theorem isStationaryAtEnds_timeFDeriv (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    (hψ : DifferentiableOn ℝ ψ O) : IsStationaryAtEnds a b O (timeFDeriv ψ) :=
  (h.fderiv hO hψ).comp_left fun A ↦ A.comp (.inl ℝ ℝ F)

omit [ProperSpace F] in
private theorem contDiffOn_timeFDeriv (hO : IsOpen O) {n : ℕ} (hψ : ContDiffOn ℝ (n + 1) ψ O) :
    ContDiffOn ℝ n (timeFDeriv ψ) O :=
  (hψ.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const

private theorem coeFn_derivLp (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    (hψ : ContDiffOn ℝ 1 ψ O) {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    derivLp hp a b ψ ξ =ᵐ[μ₀] fun s ↦ (fderiv ℝ ψ (s, toZeroAtInfty hp ξ s)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (weakFDeriv _ ξ s)) := by
  have hdiff := hψ.differentiableOn one_ne_zero
  have hψ' : ContDiffOn ℝ ((0 : ℕ) + 1) ψ O := by simpa using hψ
  set T := (graphBCF hp a b ξ).compLeft (timeFDeriv ψ) with hT
  set S := (graphBCF hp a b ξ).compLeft (fun z ↦ spatialFDeriv (𝕜 := ℝ) ψ z.2 z.1) with hS
  set χ : Lp ℝ p μ₀ := indicatorConstLp p (measurableSet_Icc (a := a) (b := b))
    ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne (1 : ℝ) with hχ
  rw [derivLp, ← hT, ← hS, ← hχ, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [Lp.coeFn_add ((ContinuousLinearMap.lsmul ℝ ℝ).flip.holder p
      (BoundedContinuousFunction.toLpTop μ₀ ℝ T) χ) ((ContinuousLinearMap.compL ℝ ℝ F G).holder p
      (BoundedContinuousFunction.toLpTop μ₀ ℝ S) (weakFDeriv _ ξ)),
    (ContinuousLinearMap.lsmul ℝ ℝ).flip.coeFn_holder (r := p)
      (BoundedContinuousFunction.toLpTop μ₀ ℝ T) χ,
    (ContinuousLinearMap.compL ℝ ℝ F G).coeFn_holder (r := p)
      (BoundedContinuousFunction.toLpTop μ₀ ℝ S) (weakFDeriv _ ξ),
    BoundedContinuousFunction.coeFn_toLpTop μ₀ (𝕜 := ℝ) T,
    BoundedContinuousFunction.coeFn_toLpTop μ₀ (𝕜 := ℝ) S,
    indicatorConstLp_coeFn (p := p) (μ := μ₀) (c := (1 : ℝ))
      (hs := (measurableSet_Icc (a := a) (b := b)))
      (hμs := ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne)]
    with s h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, hχ, h₆, hT, hS,
    compLeft_graphBCF_apply hp (isStationaryAtEnds_timeFDeriv h hO hdiff) hO
      (contDiffOn_timeFDeriv hO hψ').continuousOn hξ,
    compLeft_graphBCF_apply hp (h.spatialFDeriv hO hdiff) hO
      (hψ'.spatialFDeriv_of_isOpen hO (m := 0) le_rfl).continuousOn hξ]
  -- Outside `[a, b]` the partial derivative in time vanishes.
  have htime : (Icc a b).indicator (fun _ ↦ (1 : ℝ)) s • timeFDeriv ψ (s, toZeroAtInfty hp ξ s) =
      timeFDeriv ψ (s, toZeroAtInfty hp ξ s) := by
    by_cases hs : s ∈ Icc a b
    · rw [indicator_of_mem hs, one_smul]
    · rw [indicator_of_notMem hs, zero_smul]
      have hs' : s ≤ a ∨ b ≤ s := by rw [mem_Icc] at hs; grind
      ext
      simpa [timeFDeriv] using (h.fderiv_apply_one_zero hs' (hξ s)).symm
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, htime]
  ext
  simp [timeFDeriv, spatialFDeriv_def, ← map_add]

private theorem contDiffAt_derivLp (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    {n : ℕ} (hψ : ContDiffOn ℝ (n + 1) ψ O) {ξ₀ : SobolevPath p F}
    (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) : ContDiffAt ℝ n (derivLp hp a b ψ) ξ₀ := by
  have hdiff := hψ.differentiableOn (by simp)
  have hT := contDiffAt_compLeft_graphBCF hp (isStationaryAtEnds_timeFDeriv h hO hdiff) hO
    (contDiffOn_timeFDeriv hO hψ) hξ₀
  have hS := contDiffAt_compLeft_graphBCF hp (h.spatialFDeriv hO hdiff) hO
    (hψ.spatialFDeriv_of_isOpen hO (m := n) le_rfl) hξ₀
  refine ContDiffAt.add (𝕜 := ℝ) (F := Lp (ℝ →L[ℝ] G) p μ₀) ?_ ?_
  · exact ((((ContinuousLinearMap.lsmul ℝ ℝ).flip.holderL μ₀ ∞ p p).comp
      (BoundedContinuousFunction.toLpTop μ₀ ℝ)).contDiff.contDiffAt.comp ξ₀ hT).clm_apply
        contDiffAt_const
  · refine ((((ContinuousLinearMap.compL ℝ ℝ F G).holderL μ₀ ∞ p p).comp
      (BoundedContinuousFunction.toLpTop μ₀ ℝ)).contDiff.contDiffAt.comp ξ₀ hS).clm_apply ?_
    exact (contDiffAt_iff_prev_weakFDeriv.1 (contDiffAt_id (𝕜 := ℝ) (E := SobolevPath p F))).2

/-! ### The superposition operator -/

variable [CompleteSpace G]

omit [ProperSpace F] in
/-- **The superposition operator** `ξ ↦ (s ↦ ψ (s, ξ s))` from `W^{1,p}(ℝ, F)` to `W^{1,p}(ℝ, G)`,
for Banach spaces `F` and `G`, read through continuous representatives. It takes the value `0` at
the paths `ξ` for which `s ↦ ψ (s, ξ s)` does not represent an element of `W^{1,p}(ℝ, G)`. If `F`
is finite-dimensional (proper) and `ψ` is `C¹` on an open set `O`, stationary at the ends, and
vanishes at the origin there, then
`TauCeti.WeakDerivStep.toZeroAtInfty_lineSuperposition_apply` excludes this for the paths with
graph in `O`. -/
def lineSuperposition [CompleteSpace F] (hp : p ≠ ∞) (ψ : ℝ × F → G) (ξ : SobolevPath p F) :
    SobolevPath p G :=
  open Classical in
  if h : ∃ η : SobolevPath p G, ∀ s, toZeroAtInfty hp η s = ψ (s, toZeroAtInfty hp ξ s) then
    h.choose else 0

omit [ProperSpace F] in
/-- A Sobolev path represented by `s ↦ ψ (s, ξ s)` is the value of the superposition operator. -/
theorem lineSuperposition_eq_of_forall [CompleteSpace F] (hp : p ≠ ∞) {ξ : SobolevPath p F}
    {η : SobolevPath p G} (hη : ∀ s, toZeroAtInfty hp η s = ψ (s, toZeroAtInfty hp ξ s)) :
    lineSuperposition hp ψ ξ = η := by
  have h : ∃ η : SobolevPath p G, ∀ s, toZeroAtInfty hp η s = ψ (s, toZeroAtInfty hp ξ s) := ⟨η, hη⟩
  rw [lineSuperposition, dite_eq_left h]
  exact toZeroAtInfty_injective hp (ZeroAtInftyContinuousMap.ext fun s ↦
    (h.choose_spec s).trans (hη s).symm)

/-- The superposition, with its value and weak derivative. -/
private theorem exists_forall_toZeroAtInfty_eq (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ)
    (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    ∃ η : SobolevPath p G, (∀ s, toZeroAtInfty hp η s = ψ (s, toZeroAtInfty hp ξ s)) ∧
      prev _ η = compLp p hp ψ ξ ∧ weakFDeriv _ η = derivLp hp a b ψ ξ := by
  have hdiff := hψ.differentiableOn one_ne_zero
  have hval := coeFn_compLp hp h hO hdiff ha hb hξ
  have hweak : HasWeakFDerivOn volume ⊤ (toZeroAtInfty hp ξ) (weakFDeriv _ ξ) := by
    have h := hasWeakFDerivOn_base_prev _ ξ
    simp only [ContinuousLinearMap.id_apply] at h
    exact h.congr_ae (ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp ξ))
  have hcomp := hweak.contDiffOn_comp_graph (toZeroAtInfty hp ξ).continuous.continuousOn hO hψ
    fun s _ ↦ hξ s
  refine ⟨mk _ (compLp p hp ψ ξ) (derivLp hp a b ψ ξ) ?_, fun s ↦ ?_, prev_mk _ _ _ _,
    weakFDeriv_mk _ _ _ _⟩
  · rw [ContinuousLinearMap.id_apply]
    exact (hcomp.congr_ae hval.symm).congr_ae_deriv (coeFn_derivLp hp h hO hψ hξ).symm
  · refine congrFun (coe_toZeroAtInfty_eq_of_ae_eq hp
      (hψ.continuousOn.comp_continuous (by fun_prop) hξ) ?_) s
    rw [prev_mk]
    exact hval.filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge)

section

variable (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
include h hO

/-- **The superposition operator is computed pointwise** on the paths with graph in `O`. -/
theorem toZeroAtInfty_lineSuperposition_apply (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) (s : ℝ) :
    toZeroAtInfty hp (lineSuperposition hp ψ ξ) s = ψ (s, toZeroAtInfty hp ξ s) := by
  obtain ⟨η, hη, -⟩ := exists_forall_toZeroAtInfty_eq hp h hO hψ ha hb hξ
  rw [lineSuperposition_eq_of_forall hp hη, hη]

/-- **The chain rule for the superposition operator**: the weak derivative of `s ↦ ψ (s, ξ s)` is
`s ↦ Dψ (s, ξ s) ∘ (id, ξ' s)`. -/
theorem weakFDeriv_lineSuperposition_ae (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    weakFDeriv _ (lineSuperposition hp ψ ξ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      (fderiv ℝ ψ (s, toZeroAtInfty hp ξ s)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (weakFDeriv _ ξ s)) := by
  obtain ⟨η, hη, -, hη'⟩ := exists_forall_toZeroAtInfty_eq hp h hO hψ ha hb hξ
  rw [lineSuperposition_eq_of_forall hp hη, hη']
  exact coeFn_derivLp hp h hO hψ hξ

/-- Near a path with graph in `O`, the `Lᵖ` component of the superposition operator is the class of
the composite. -/
private theorem eventuallyEq_prev_lineSuperposition (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    (fun ξ ↦ prev _ (lineSuperposition hp ψ ξ)) =ᶠ[𝓝 ξ₀] compLp p hp ψ := by
  filter_upwards [(isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀] with ξ hξ
  obtain ⟨η, hη, hη₁, -⟩ := exists_forall_toZeroAtInfty_eq hp h hO hψ ha hb hξ
  rw [lineSuperposition_eq_of_forall hp hη, hη₁]

/-- **The derivative of the superposition operator with values in `Lᵖ`** is multiplication by the
partial derivative of `ψ` in the space variable. If `ψ` is `C¹` on `O`, stationary at the ends, and
vanishes at the origin there, then at a path `ξ₀` with graph in `O` the map `ξ ↦ ψ (·, ξ)` into
`Lᵖ(ℝ, G)` has derivative `L`, for the bounded operator `L` given almost everywhere by
`L η s = Dψ (s, ξ₀ s) (0, η s)`. -/
theorem hasFDerivAt_prev_lineSuperposition (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O)
    {L : SobolevPath p F →L[ℝ] Lp G p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hL : ∀ η, L η =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      fderiv ℝ ψ (s, toZeroAtInfty hp ξ₀ s) (0, toZeroAtInfty hp η s)) :
    HasFDerivAt (fun ξ ↦ prev _ (lineSuperposition hp ψ ξ)) L ξ₀ := by
  have hLeq : L = valueFDeriv hp ψ ξ₀ := by
    ext1 η
    refine Lp.ext ?_
    filter_upwards [hL η, coeFn_valueFDeriv hp h hO hψ hξ₀ η] with s h₁ h₂
    rw [h₁, h₂, spatialFDeriv_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hLeq]
  exact (hasFDerivAt_compLp hp h hO hψ ha hb hξ₀).congr_of_eventuallyEq
    (eventuallyEq_prev_lineSuperposition hp h hO hψ ha hb hξ₀)

/-- **Regularity of the superposition operator with values in `Lᵖ`.** Let `F` be finite-dimensional
(proper). If `ψ` is `C^n`, `n ≥ 1`, on the open set `O`, stationary at the ends, and vanishes at the
origin there, then `ξ ↦ ψ (·, ξ)` is `C^n` from the paths with graph in `O` to `Lᵖ(ℝ, G)`. Unlike in
`TauCeti.WeakDerivStep.contDiffOn_lineSuperposition`, no derivative is lost. -/
theorem contDiffOn_prev_lineSuperposition {n : ℕ∞} (hn : 1 ≤ n) (hψ : ContDiffOn ℝ n ψ O)
    (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0) :
    ContDiffOn ℝ n (fun ξ : SobolevPath p F ↦ prev _ (lineSuperposition hp ψ ξ))
      {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} := by
  have hψ₁ : ContDiffOn ℝ 1 ψ O := hψ.of_le (by exact_mod_cast hn)
  have key (k : ℕ) (hk : ContDiffOn ℝ (k + 1) ψ O) :
      ContDiffOn ℝ (k + 1) (fun ξ : SobolevPath p F ↦ prev _ (lineSuperposition hp ψ ξ))
        {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} := fun ξ₀ hξ₀ ↦
    ((contDiffAt_compLp hp h hO hk ha hb hξ₀).congr_of_eventuallyEq
      (eventuallyEq_prev_lineSuperposition hp h hO hψ₁ ha hb hξ₀)).contDiffWithinAt
  induction n using ENat.recTopCoe with
  | top =>
    exact contDiffOn_infty.2 fun k ↦ (key k (hψ.of_le (by exact_mod_cast le_top))).of_le (by simp)
  | coe n =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by exact_mod_cast hn : 1 ≤ n)
    exact_mod_cast key k (by exact_mod_cast hψ)

/-- The regularity of the superposition operator, for a finite order. -/
private theorem contDiffOn_lineSuperposition_nat {n : ℕ} (hψ : ContDiffOn ℝ (n + 1) ψ O)
    (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0) :
    ContDiffOn ℝ n (lineSuperposition (p := p) hp ψ)
      {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} := by
  intro ξ₀ hξ₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hψ₁ : ContDiffOn ℝ 1 ψ O := hψ.of_le (by simp)
  -- Near `ξ₀`, the two components of the superposition are the operators studied above.
  have hev : ∀ᶠ ξ in 𝓝 ξ₀, prev _ (lineSuperposition hp ψ ξ) = compLp p hp ψ ξ ∧
      weakFDeriv _ (lineSuperposition hp ψ ξ) = derivLp hp a b ψ ξ := by
    filter_upwards [(isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀] with ξ hξ
    obtain ⟨η, hη, hη₁, hη₂⟩ := exists_forall_toZeroAtInfty_eq hp h hO hψ₁ ha hb hξ
    rw [lineSuperposition_eq_of_forall hp hη]
    exact ⟨hη₁, hη₂⟩
  refine contDiffAt_iff_prev_weakFDeriv.2 ⟨?_, ?_⟩
  · exact ((contDiffAt_compLp hp h hO hψ ha hb hξ₀).of_le (by simp)).congr_of_eventuallyEq
      (hev.mono fun _ h ↦ h.1)
  · exact (contDiffAt_derivLp hp h hO hψ hξ₀).congr_of_eventuallyEq (hev.mono fun _ h ↦ h.2)

/-- **Regularity of the superposition operator.** Let `F` be finite-dimensional (proper). If `ψ` is
`C^{n+1}` on the open set `O`, stationary at the ends, and vanishes at the origin there, then the
superposition operator is `C^n` on the paths with graph in `O`. Properness of `F` keeps the graphs
of nearby paths in one compact subset of `O`, up to moving the time into `[a, b]`, on which the
derivatives of `ψ` are uniformly controlled. One derivative is lost to the weak derivative of the
composite. For `n = ∞`, the superposition operator of a smooth map is smooth. -/
theorem contDiffOn_lineSuperposition {n : ℕ∞}
    (hψ : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) :
    ContDiffOn ℝ n (lineSuperposition (p := p) hp ψ)
      {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} := by
  induction n using ENat.recTopCoe with
  | top =>
    exact contDiffOn_infty.2 fun n ↦ contDiffOn_lineSuperposition_nat hp h hO
      (hψ.of_le (by exact_mod_cast le_top)) ha hb
  | coe n => exact contDiffOn_lineSuperposition_nat hp h hO (by exact_mod_cast hψ) ha hb

end

end WeakDerivStep

end TauCeti
