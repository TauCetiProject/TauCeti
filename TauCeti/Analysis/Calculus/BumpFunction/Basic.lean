/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Bump functions with support in a ball

On a real normed space with smooth bump functions, every open ball contains the topological
support of a smooth bump function centred at its centre. This file defines the explicit concentric
bump parameters `TauCeti.ballBump` (`rIn = ρ / 4`, `rOut = ρ / 2`) together with the existential
witness `TauCeti.exists_contDiffBump_tsupport_subset_ball`. Multiplying the identity by such a bump
gives a smooth map into the ball that is the identity near its centre; composing with it turns a map
defined only on a ball into a globally defined map with the same germ at the centre. Conversely, the
rescaled bump `φ (R⁻¹ ·)` of a bump `φ` centred at `0` vanishes off the ball of radius `R φ.rOut`;
the complementary cutoff `1 - φ (R⁻¹ • (· - x₀))` is supported off the open ball of radius
`R φ.rIn` about `x₀`, and bounds on the derivatives of `φ` also bound those of `1 - φ`.

## Main definitions

* `TauCeti.ballBump`: smooth bump parameters centered at `x₀` with `rIn = ρ / 4` and `rOut = ρ / 2`.

A bump function centred at `0` can be dilated by any factor `c > 0`: scaling both radii by `c`
gives the bump function `ξ ↦ φ (c⁻¹ • ξ)`.

## Main results

* `TauCeti.exists_contDiffBump_tsupport_subset_ball`: a bump centred at `c` whose topological
  support lies in the ball of radius `r` around `c`.
* `TauCeti.exists_contDiffBump_and_isOpen_forall_ball_subset`: for a bounded set `Ω` with
  `closure Ω ⊆ W`, `W` open, a bump of outer radius at most `r₀` whose balls around the points of
  an open neighbourhood of `closure Ω` stay in `W`.
* `ContDiffBump.continuousWithinAt_of_mul`: recover continuity at the centre of a bump
  from continuity of its product with a function.
* `TauCeti.exists_contDiff_eventuallyEq_id_forall_mem_ball`: a smooth map into the ball of radius
  `r` about `0` which is the identity near `0`.
* `TauCeti.exists_contDiff_hasCompactSupport_even_of_isOpen`: in a nontrivial finite-dimensional
  space, a smooth, compactly supported, even, nonzero function vanishing at `0` and outside
  `U ∪ -U`, for a nonempty open set `U`.
* `ContDiff.exists_contDiff_bdd_deriv_eventuallyEq`: a `C¹` function on `ℝ` agrees near `[-M, M]`
  with a `C¹` function of bounded derivative.
* `ContDiffBump.apply_inv_smul_eq_zero_of_le_norm`, `ContDiffBump.ofReal_apply_inv_smul_eq_zero`:
  the rescaled bump `φ (R⁻¹ ·)`, `R > 0`, vanishes off the ball of radius `R φ.rOut`.
* `ContDiffBump.tsupport_one_sub_comp_inv_smul_sub_subset_compl_ball`: the support of the
  complementary cutoff `1 - φ (R⁻¹ • (· - x₀))`.
* `ContDiffBump.norm_iteratedFDeriv_one_sub_le`: bounds on the derivatives of `φ` also bound those
  of `1 - φ`.
* `ContDiffBump.apply_center`: a bump function is `1` at its centre.
* `ContDiffBump.dilate`: the dilation of a bump function centred at `0` by a factor `c > 0`, with
  `ContDiffBump.dilate_apply`: its value at `ξ` is `φ (c⁻¹ • ξ)`.
-/

public section

open Metric Filter Set
open scoped ContDiff NNReal Topology

namespace TauCeti

/-- Smooth bump parameters centered at `x₀` with inner radius `ρ / 4` and outer radius `ρ / 2`, so
`Metric.closedBall x₀ (ρ / 2)` sits strictly inside `Metric.ball x₀ ρ`. -/
noncomputable def ballBump {E : Type*} (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump x₀ :=
  ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩

@[simp]
theorem ballBump_rIn {E : Type*} (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (ballBump x₀ hρ).rIn = ρ / 4 :=
  (rfl)

@[simp]
theorem ballBump_rOut {E : Type*} (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (ballBump x₀ hρ).rOut = ρ / 2 :=
  (rfl)

/-- A smooth bump function centred at `c` whose topological support lies in the ball of radius
`r > 0` around `c`. -/
theorem exists_contDiffBump_tsupport_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ b : ContDiffBump c, tsupport b ⊆ ball c r :=
  ⟨ballBump c hr, by
    rw [ContDiffBump.tsupport_eq, ballBump_rOut]
    exact closedBall_subset_ball (half_lt_self hr)⟩

/-- A smooth self-map of a real normed space with smooth bump functions which is the identity near
`0` and takes values in the ball of radius `r > 0` about `0`. It is `x ↦ b(x) • x` for a bump `b`
equal to `1` near `0` and supported in that ball. -/
theorem exists_contDiff_eventuallyEq_id_forall_mem_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] {r : ℝ} (hr : 0 < r) :
    ∃ ρ : E → E, ContDiff ℝ ∞ ρ ∧ ρ =ᶠ[𝓝 0] id ∧ ∀ x, ρ x ∈ ball (0 : E) r := by
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x ↦ b x • x, b.contDiff.smul contDiff_id, ?_, fun x ↦ ?_⟩
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]
  · dsimp only
    rcases lt_or_ge ‖x‖ r with hx | hx
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg x) b.le_one).trans_lt hx
    · rw [b.zero_of_le_dist (by simpa using hx), zero_smul]
      exact mem_ball_self hr

/-- Given a bounded set `Ω` in a proper normed group whose closure lies in an open set `W`, and
`r₀ > 0`, there are a bump centred at `0` of outer radius at most `r₀` with `rOut ≤ 2 rIn` and an
open neighbourhood `W'` of `closure Ω` such that `B(y, rOut) ⊆ W` for every `y ∈ W'`. Mollifying
with such a bump only sees values on `W` at the points of `W'`. -/
theorem exists_contDiffBump_and_isOpen_forall_ball_subset {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {Ω W : Set E} (hΩ : Bornology.IsBounded Ω) (hW : IsOpen W)
    (hΩW : closure Ω ⊆ W) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ φ : ContDiffBump (0 : E), φ.rOut ≤ 2 * φ.rIn ∧ φ.rOut ≤ r₀ ∧ ∃ W' : Set E, IsOpen W' ∧
      closure Ω ⊆ W' ∧ ∀ y ∈ W', ball y φ.rOut ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := hΩ.isCompact_closure.exists_cthickening_subset_open hW hΩW
  have hρ : 0 < min (ε / 2) r₀ := lt_min (half_pos hε) hr₀
  refine ⟨⟨min (ε / 2) r₀ / 2, min (ε / 2) r₀, half_pos hρ, half_lt_self hρ⟩,
    (mul_div_cancel₀ _ two_ne_zero).ge,
    min_le_right _ _, thickening (ε / 2) (closure Ω), isOpen_thickening,
    self_subset_thickening (half_pos hε) _, fun y hy => ?_⟩
  refine (ball_subset_thickening hy _).trans ((thickening_thickening_subset _ _ _).trans
    ((thickening_mono ?_ _).trans ((thickening_subset_cthickening _ _).trans hεW)))
  linarith [min_le_left (ε / 2) r₀]

/-- A `C¹` function `Φ : ℝ → G` agrees near every point of `[-M, M]` with a `C¹` function whose
derivative is bounded, namely its product with a bump function equal to one on a neighbourhood of
`[-M, M]`. The product agrees with `Φ` at `0`. -/
theorem _root_.ContDiff.exists_contDiff_bdd_deriv_eventuallyEq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Φ : ℝ → G} (hΦ : ContDiff ℝ 1 Φ) (M : ℝ) :
    ∃ F : ℝ → G, ∃ K : ℝ≥0, ContDiff ℝ 1 F ∧ (∀ t, ‖deriv F t‖₊ ≤ K) ∧
      (∀ t, |t| ≤ M → F =ᶠ[𝓝 t] Φ) ∧ F 0 = Φ 0 := by
  set R := |M| + 1
  let ψ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, by positivity, by linarith⟩
  have hF : ContDiff ℝ 1 fun t => ψ t • Φ t := ψ.contDiff.smul hΦ
  obtain ⟨K, hK⟩ := (hF.continuous_deriv le_rfl).bounded_above_of_compact_support
    (ψ.hasCompactSupport.smul_right (f' := Φ)).deriv
  refine ⟨fun t => ψ t • Φ t, K.toNNReal, hF, fun t => ?_, fun t ht => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hK t).trans (Real.le_coe_toNNReal K)
  · have ht' : t ∈ ball (0 : ℝ) R := by
      rw [mem_ball, Real.dist_eq, sub_zero]
      linarith [le_abs_self M]
    filter_upwards [isOpen_ball.mem_nhds ht'] with s hs
    rw [ψ.one_of_mem_closedBall (ball_subset_closedBall hs), one_smul]
  · simp only [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le), one_smul]


/-- **Even bump functions in an open set.** In a nontrivial finite-dimensional real normed space,
every nonempty open set `U` carries a smooth, compactly supported, even real function `ψ` that
vanishes at `0` but not identically, and that vanishes at every `w` with neither `w` nor `-w` in
`U`.

Adapted from B. Braams, `lean-CKSD`,
`CKSD/Geometry/Kernels/Spectral.lean`
(`exists_even_smooth_bump_of_spectral_gap`),
<https://github.com/bjbraams/lean-CKSD>. -/
theorem exists_contDiff_hasCompactSupport_even_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ w, ψ (-w) = ψ w) ∧ ψ 0 = 0 ∧
      ψ ≠ 0 ∧ ∀ w, w ∉ U → -w ∉ U → ψ w = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨c, hc0, hcU⟩ : ∃ c : E, c ≠ 0 ∧ c ∈ U := by
    by_cases hx0 : x = 0
    · obtain ⟨c, hc⟩ := exists_norm_eq E (half_pos hr).le
      refine ⟨c, norm_ne_zero_iff.1 (hc.trans_ne (half_pos hr).ne'), hrU ?_⟩
      rw [mem_ball, hx0, dist_zero_right, hc]
      exact half_lt_self hr
    · exact ⟨x, hx0, hx⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU c hcU
  set ρ := min ε (‖c‖ / 2)
  have hρ : 0 < ρ := lt_min hε (half_pos (norm_pos_iff.2 hc0))
  let b : ContDiffBump c := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hb (w : E) (hw : w ∉ U) : b w = 0 :=
    b.zero_of_le_dist (not_lt.1 fun h ↦ hw (hεU (ball_subset_ball (min_le_left _ _) h)))
  have hb0 : b 0 = 0 := b.zero_of_le_dist (by
    rw [dist_zero_left]
    exact (min_le_right _ _).trans (half_le_self (norm_nonneg c)))
  have hbneg : HasCompactSupport fun w ↦ b (-w) :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.neg E)
  refine ⟨fun w ↦ b w + b (-w), b.contDiff.add (b.contDiff.comp contDiff_neg),
    b.hasCompactSupport.add hbneg, fun w ↦ by simp only [neg_neg, add_comm], by simp [hb0], ?_,
    fun w hw hnw ↦ by simp only [hb w hw, hb _ hnw, add_zero]⟩
  refine fun h ↦ (one_pos : (0 : ℝ) < 1).not_ge ?_
  have hc := congrFun h c
  rw [b.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ).le), Pi.zero_apply] at hc
  linarith [b.nonneg (x := -c)]

end TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E]

/-- A bump function is `1` at its centre. -/
theorem apply_center [NormedSpace ℝ E] [HasContDiffBump E] {c : E} (φ : ContDiffBump c) :
    φ c = 1 :=
  φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)

/-- Continuity of a bump-localized product at the center implies continuity of the
original function there, within the same set. -/
theorem continuousWithinAt_of_mul [NormedSpace ℝ E] [HasContDiffBump E]
    {g : E → ℝ} {s : Set E} {t₀ : E} (φ : ContDiffBump t₀)
    (hcont : ContinuousWithinAt (fun t ↦ φ t * g t) s t₀) :
    ContinuousWithinAt g s t₀ := by
  refine hcont.congr_of_eventuallyEq ?_
    (by rw [φ.eventuallyEq_one.eq_of_nhds, Pi.one_apply, one_mul])
  filter_upwards [φ.eventuallyEq_one.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht, Pi.one_apply, one_mul]

/-- The **dilation** of a bump function centred at `0` by a factor `c > 0`: the bump function with
radii `c * φ.rIn` and `c * φ.rOut`, whose value at `ξ` is `φ (c⁻¹ • ξ)`
(`ContDiffBump.dilate_apply`). -/
def dilate (φ : ContDiffBump (0 : E)) {c : ℝ} (hc : 0 < c) : ContDiffBump (0 : E) where
  rIn := c * φ.rIn
  rOut := c * φ.rOut
  rIn_pos := mul_pos hc φ.rIn_pos
  rIn_lt_rOut := mul_lt_mul_of_pos_left φ.rIn_lt_rOut hc

/-- The inner radius of `ContDiffBump.dilate`. -/
@[simp]
theorem dilate_rIn (φ : ContDiffBump (0 : E)) {c : ℝ} (hc : 0 < c) :
    (φ.dilate hc).rIn = c * φ.rIn :=
  (rfl)

/-- The outer radius of `ContDiffBump.dilate`. -/
@[simp]
theorem dilate_rOut (φ : ContDiffBump (0 : E)) {c : ℝ} (hc : 0 < c) :
    (φ.dilate hc).rOut = c * φ.rOut :=
  (rfl)

/-- The dilation of `φ` by `c` is `φ` evaluated at `c⁻¹ • ξ`. -/
@[simp]
theorem dilate_apply [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {c : ℝ}
    (hc : 0 < c) (ξ : E) : φ.dilate hc ξ = φ (c⁻¹ • ξ) := by
  have h₁ : (φ.dilate hc).rOut / (φ.dilate hc).rIn = φ.rOut / φ.rIn := by
    rw [dilate_rOut, dilate_rIn, mul_div_mul_left _ _ hc.ne']
  have h₂ : (φ.dilate hc).rIn⁻¹ = φ.rIn⁻¹ * c⁻¹ := by
    rw [dilate_rIn, mul_inv, mul_comm]
  simp only [ContDiffBump.apply, sub_zero, smul_smul, h₁, h₂]

section Rescale

variable [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E))

/-- The rescaled bump function `φ (R⁻¹ ·)`, `R > 0`, vanishes outside the open ball of radius
`R φ.rOut`. -/
theorem apply_inv_smul_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {ξ : E}
    (hξ : R * φ.rOut ≤ ‖ξ‖) : φ (R⁻¹ • ξ) = 0 :=
  φ.zero_of_le_dist (by
    rwa [dist_zero_right, TauCeti.norm_inv_smul_of_nonneg hR.le, le_div_iff₀ hR, mul_comm])

/-- The complex rescaled bump function `φ (R⁻¹ ·)`, `R > 0`, vanishes outside the closed ball of
radius `R φ.rOut`. -/
theorem ofReal_apply_inv_smul_eq_zero {R : ℝ} (hR : 0 < R) :
    ∀ ξ ∈ (Metric.closedBall (0 : E) (R * φ.rOut))ᶜ, (φ (R⁻¹ • ξ) : ℂ) = 0 := fun ξ hξ ↦ by
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  rw [φ.apply_inv_smul_eq_zero_of_le_norm hR hξ.le, Complex.ofReal_zero]

/-- For `R > 0`, the complementary cutoff `1 - φ (R⁻¹ • (· - x₀))` is supported off the open ball
of radius `R φ.rIn` about `x₀`. -/
theorem tsupport_one_sub_comp_inv_smul_sub_subset_compl_ball {R : ℝ} (hR : 0 < R) (x₀ : E) :
    tsupport (fun y ↦ 1 - φ (R⁻¹ • (y - x₀))) ⊆ (Metric.ball x₀ (R * φ.rIn))ᶜ :=
  closure_minimal (fun _ hy hyb ↦ hy <| sub_eq_zero.2 (φ.one_of_mem_closedBall
    ((TauCeti.inv_smul_sub_mem_closedBall_zero_iff hR).2 (Metric.ball_subset_closedBall hyb))).symm)
    Metric.isOpen_ball.isClosed_compl

/-- A bound `B` on the derivatives of `φ` through order `k` also bounds those of `1 - φ`. -/
theorem norm_iteratedFDeriv_one_sub_le {k : ℕ} {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ B) {i : ℕ} (hi : i ≤ k) (z : E) :
    ‖iteratedFDeriv ℝ i (fun z ↦ 1 - φ z) z‖ ≤ B := by
  rcases eq_or_ne i 0 with rfl | hi0
  · -- `|1 - φ z| ≤ 1 = |φ 0| ≤ B`.
    have h0 : ‖iteratedFDeriv ℝ 0 φ 0‖ = 1 := by simp [φ.apply_center]
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sub_nonneg.2 φ.le_one)]
    linarith [φ.nonneg (x := z), h0 ▸ hB 0 hi 0]
  · have hsub : (fun z ↦ 1 - φ z) = (fun _ : E ↦ (1 : ℝ)) - ⇑φ := (Pi.sub_def _ _).symm
    rw [hsub, iteratedFDeriv_sub_apply contDiffAt_const φ.contDiffAt,
      iteratedFDeriv_const_of_ne hi0, Pi.zero_apply, zero_sub, norm_neg]
    exact hB i hi z

end Rescale

end ContDiffBump
