/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.ConstantDirection
import TauCeti.Analysis.Normed.Module.InfDist

/-!
# Reifenberg-flat domains

A set `Ω` in a real inner product space is **`(δ, R)`-Reifenberg flat**
(`Set.IsReifenbergFlat Ω δ R`) if at every point `x` of its frontier and at every scale
`0 < r ≤ R` it is trapped between two parallel half-spaces at distance `δ r` from `x`: there is a
unit vector `ν`, depending on `x` and `r`, with

`B(x, r) ∩ {z | δ r < ⟪z - x, ν⟫} ⊆ Ω` and `B(x, r) ∩ Ω ⊆ {z | -δ r < ⟪z - x, ν⟫}`.

So at every scale up to `R` the frontier near `x` lies in the slab `|⟪z - x, ν⟫| ≤ δ r`, and `Ω`
lies on one side of it. This is the class of domains of Byun and Wang, on which the global
`W^{1,p}` estimate for divergence-form equations holds for every `1 < p < ∞` when the coefficients
have small mean oscillation; for small `δ` it is much larger than the class of `C¹` domains,
containing domains with fractal boundaries.

This file proves two properties of these domains.

* **Measure density.** For `δ < 1` a ball centred on the frontier contains balls of radius
  `(1 - δ) r / 2` inside `Ω` and outside it (`Set.IsReifenbergFlat.exists_ball_subset_inter_ball`,
  `Set.IsReifenbergFlat.exists_ball_subset_ball_diff`), so for an additive Haar measure `μ` on a
  finite-dimensional space of dimension `n`,

  `((1 - δ) / 2)ⁿ μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)` and `((1 - δ) / 2)ⁿ μ(B(x, r)) ≤ μ(B(x, r) \ Ω)`

  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter`,
  `Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_diff`). Every ball `B(z, r)` with
  `z` in the closure of `Ωᶜ` and `r ≤ 2 R`, centred on the frontier or not, has
  `((1 - δ) / 4)ⁿ μ(B(z, r)) ≤ μ(B(z, r) \ Ω)` when `0 ≤ δ < 1`
  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_diff_of_mem_closure_compl`, with
  the real-valued form
  `Set.IsReifenbergFlat.mul_measureReal_ball_le_measureReal_ball_diff_of_mem_closure_compl`).
  This exterior density condition is the geometric hypothesis of Meyers' higher integrability of the
  gradient up to the boundary (in the namespace `TauCeti.PDE`,
  `exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence`). Symmetrically, every ball
  `B(z, r)` with `z` in the closure of `Ω` and `r ≤ 2 R` has
  `((1 - δ) / 4)ⁿ μ(B(z, r)) ≤ μ(B(z, r) ∩ Ω)`
  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_closure`): `Ω` has
  density at least `((1 - δ) / 4)ⁿ` at each of its points, the density hypothesis of the Byun–Wang
  covering lemma `TauCeti.mul_measure_le_mul_measure_of_forall_ball` on `S = Ω`. For
  `δ ≤ 1/2` both densities are at least `8⁻ⁿ`, independently of `δ`
  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_closure_of_le_half`
  and, in the same namespace,
  `mul_measureReal_ball_le_measureReal_ball_diff_of_mem_closure_compl_of_le_half`).
* **`C¹` domains are Reifenberg flat with every `δ`.** If `Ω` has `C¹` graph boundary
  (`Set.HasC1GraphBoundary`) and compact frontier, then for every `δ > 0` it is `(δ, R)`-Reifenberg
  flat for some `R > 0` (`Set.HasC1GraphBoundary.exists_isReifenbergFlat`). Near a frontier point
  `x` the boundary is the graph `⟪z, ν⟫ = γ z` of a `C¹` function, and on a ball where `Dγ` differs
  from `Dγ(x)` by at most `δ` the mean value theorem traps the graph within `δ r` of its tangent
  hyperplane at `x`, whose unit normal is the normalization of `ν - ∇γ(x)`. Uniform continuity
  of the derivatives on the compact frontier, through a Lebesgue number of the cover by such balls,
  makes the scale uniform.

## References

* E. R. Reifenberg, *Solution of the Plateau problem for `m`-dimensional surfaces of varying
  topological type*, Acta Math. **104** (1960), 1–92.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310, Section 1 (the definition and the measure density of
  Reifenberg-flat domains).
-/

public section

open Metric Module MeasureTheory
open scoped InnerProductSpace

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {δ R : ℝ}

/-- A set `Ω` is **`(δ, R)`-Reifenberg flat** if at every point `x` of its frontier and every
scale `0 < r ≤ R` there is a unit vector `ν` such that `Ω` contains the part of the ball `B(x, r)`
above the hyperplane `{z | ⟪z - x, ν⟫ = δ r}` and lies, inside `B(x, r)`, above the hyperplane
`{z | ⟪z - x, ν⟫ = -δ r}`. The vector `ν` may depend on `x` and `r`. -/
def IsReifenbergFlat (Ω : Set E) (δ R : ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ R → ∃ ν : E, ‖ν‖ = 1 ∧
    ball x r ∩ {z | δ * r < ⟪z - x, ν⟫_ℝ} ⊆ Ω ∧ ball x r ∩ Ω ⊆ {z | -(δ * r) < ⟪z - x, ν⟫_ℝ}

/-- A set is `(δ, R)`-Reifenberg flat exactly when every ball of radius `0 < r ≤ R` about a
frontier point traps it between two hyperplanes at distance `δ r` from the centre. -/
theorem isReifenbergFlat_iff :
    Ω.IsReifenbergFlat δ R ↔ ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ R → ∃ ν : E, ‖ν‖ = 1 ∧
      ball x r ∩ {z | δ * r < ⟪z - x, ν⟫_ℝ} ⊆ Ω ∧ ball x r ∩ Ω ⊆ {z | -(δ * r) < ⟪z - x, ν⟫_ℝ} :=
  Iff.rfl

namespace IsReifenbergFlat

/-- Reifenberg flatness is weaker for a larger `δ` and a smaller scale `R`. -/
theorem mono (h : Ω.IsReifenbergFlat δ R) {δ' R' : ℝ} (hδ : δ ≤ δ') (hR : R' ≤ R) :
    Ω.IsReifenbergFlat δ' R' := by
  intro x hx r hr hrR
  obtain ⟨ν, hν, h₁, h₂⟩ := h x hx r hr (hrR.trans hR)
  have hδr : δ * r ≤ δ' * r := mul_le_mul_of_nonneg_right hδ hr.le
  refine ⟨ν, hν, fun z hz => h₁ ⟨hz.1, hδr.trans_lt hz.2⟩, fun z hz => ?_⟩
  have := h₂ hz
  simp only [mem_ofPred_eq] at this ⊢
  linarith

/-- A set with a frontier point is Reifenberg flat at a positive scale only for `δ ≥ 0`: the
frontier point itself lies between the two hyperplanes. -/
theorem nonneg (h : Ω.IsReifenbergFlat δ R) {x : E} (hx : x ∈ frontier Ω) (hR : 0 < R) :
    0 ≤ δ := by
  obtain ⟨ν, -, h₁, h₂⟩ := h x hx R hR le_rfl
  by_contra hδ
  have hxΩ : x ∈ Ω := h₁ ⟨mem_ball_self hR, by
    simp only [mem_ofPred_eq, sub_self, inner_zero_left]
    nlinarith⟩
  have := h₂ ⟨mem_ball_self hR, hxΩ⟩
  simp only [mem_ofPred_eq, sub_self, inner_zero_left] at this
  nlinarith

/-- The point at height `c` along a unit vector `ν` above `x`: every point within `ρ` of it is
within `c + ρ` of `x` and has height above `x` within `ρ` of `c`. -/
private theorem norm_sub_lt_and_abs_inner_sub_lt {x ν z : E} (hν : ‖ν‖ = 1) {c ρ : ℝ}
    (hc : 0 ≤ c) (hz : z ∈ ball (x + c • ν) ρ) :
    ‖z - x‖ < c + ρ ∧ |⟪z - x, ν⟫_ℝ - c| < ρ := by
  rw [mem_ball, dist_eq_norm] at hz
  have hsplit : z - x = (z - (x + c • ν)) + c • ν := by abel
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hc]
    linarith
  · rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    simpa using (abs_real_inner_le_norm _ ν).trans_lt (by rwa [hν, mul_one])

/-- **The interior corkscrew condition.** A ball `B(x, r)` centred on the frontier of a
`(δ, R)`-Reifenberg flat set, with `0 < r ≤ R`, contains a ball of radius `(1 - δ) r / 2` lying
in `Ω`. -/
theorem exists_ball_subset_inter_ball (h : Ω.IsReifenbergFlat δ R) {x : E} (hx : x ∈ frontier Ω)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : ∃ y, ball y ((1 - δ) / 2 * r) ⊆ ball x r ∩ Ω := by
  have hδ₀ := h.nonneg hx (hr.trans_le hrR)
  obtain ⟨ν, hν, h₁, -⟩ := h x hx r hr hrR
  refine ⟨x + ((1 + δ) / 2 * r) • ν, fun z hz => ?_⟩
  obtain ⟨hzx, hzν⟩ := norm_sub_lt_and_abs_inner_sub_lt hν (by positivity) hz
  have hzb : z ∈ ball x r := by rw [mem_ball, dist_eq_norm]; linarith
  exact ⟨hzb, h₁ ⟨hzb, by simp only [mem_ofPred_eq]; linarith [neg_abs_le (⟪z - x, ν⟫_ℝ -
    (1 + δ) / 2 * r)]⟩⟩

/-- **The exterior corkscrew condition.** A ball `B(x, r)` centred on the frontier of a
`(δ, R)`-Reifenberg flat set, with `0 < r ≤ R`, contains a ball of radius `(1 - δ) r / 2`
disjoint from `Ω`. -/
theorem exists_ball_subset_ball_diff (h : Ω.IsReifenbergFlat δ R) {x : E} (hx : x ∈ frontier Ω)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : ∃ y, ball y ((1 - δ) / 2 * r) ⊆ ball x r \ Ω := by
  have hδ₀ := h.nonneg hx (hr.trans_le hrR)
  obtain ⟨ν, hν, -, h₂⟩ := h x hx r hr hrR
  have hν' : ‖-ν‖ = 1 := by rwa [norm_neg]
  refine ⟨x + ((1 + δ) / 2 * r) • -ν, fun z hz => ?_⟩
  obtain ⟨hzx, hzν⟩ := norm_sub_lt_and_abs_inner_sub_lt hν' (by positivity) hz
  have hzb : z ∈ ball x r := by rw [mem_ball, dist_eq_norm]; linarith
  refine ⟨hzb, fun hzΩ => ?_⟩
  have := h₂ ⟨hzb, hzΩ⟩
  rw [inner_neg_right] at hzν
  simp only [mem_ofPred_eq] at this
  linarith [neg_abs_le (-⟪z - x, ν⟫_ℝ - (1 + δ) / 2 * r)]

/-- **The exterior corkscrew condition away from the frontier.** For a `(δ, R)`-Reifenberg flat
set with `0 ≤ δ`, every ball `B(z, r)` centred in the closure of `Ωᶜ`, with `0 < r ≤ 2 R`, contains
a ball of radius `(1 - δ) r / 4` disjoint from `Ω`. -/
theorem exists_ball_subset_ball_diff_of_mem_closure_compl (h : Ω.IsReifenbergFlat δ R) (hδ : 0 ≤ δ)
    {z : E} (hz : z ∈ closure Ωᶜ) {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ∃ y, ball y ((1 - δ) / 4 * r) ⊆ ball z r \ Ω := by
  have := TauCeti.exists_ball_subset_inter_ball_of_mem_closure (s := Ωᶜ) (c := (1 - δ) / 2)
    (by linarith) (fun x hx ρ hρ hρR => by
      rw [frontier_compl] at hx
      simpa only [sdiff_eq] using h.exists_ball_subset_ball_diff hx hρ hρR)
    hz hr hrR
  rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num, ← sdiff_eq] at this

/-- **The interior corkscrew condition away from the frontier.** For a `(δ, R)`-Reifenberg flat
set with `0 ≤ δ`, every ball `B(z, r)` centred in the closure of `Ω`, with `0 < r ≤ 2 R`, contains
a ball of radius `(1 - δ) r / 4` lying in `Ω`. -/
theorem exists_ball_subset_inter_ball_of_mem_closure (h : Ω.IsReifenbergFlat δ R) (hδ : 0 ≤ δ)
    {z : E} (hz : z ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ∃ y, ball y ((1 - δ) / 4 * r) ⊆ ball z r ∩ Ω := by
  have := TauCeti.exists_ball_subset_inter_ball_of_mem_closure (c := (1 - δ) / 2) (by linarith)
    (fun x hx ρ hρ hρR => h.exists_ball_subset_inter_ball hx hρ hρR) hz hr hrR
  rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at this

section Measure

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- A set `S` that contains a ball of radius `c r` when `r > 0` has measure at least `cⁿ` times that
of any ball of radius `r`, for an additive Haar measure on a space of dimension `n`. -/
private theorem ofReal_pow_mul_measure_ball_le {S : Set E} {c r : ℝ} {x : E} (hc : 0 < c)
    (h : 0 < r → ∃ y, ball y (c * r) ⊆ S) :
    ENNReal.ofReal (c ^ finrank ℝ E) * μ (ball x r) ≤ μ S := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  obtain ⟨y, hy⟩ := h hr
  rw [Measure.addHaar_ball_center μ x, ← Measure.addHaar_ball_mul_of_pos μ y hc]
  exact measure_mono hy

/-- **The measure density of a Reifenberg-flat set.** For a `(δ, R)`-Reifenberg flat set with
`δ < 1`, an additive Haar measure `μ` on a space of dimension `n`, a frontier point `x` and
`r ≤ R`, `((1 - δ) / 2)ⁿ μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)`. -/
theorem ofReal_mul_measure_ball_le_measure_ball_inter (h : Ω.IsReifenbergFlat δ R) (hδ : δ < 1)
    {x : E} (hx : x ∈ frontier Ω) {r : ℝ} (hrR : r ≤ R) :
    ENNReal.ofReal (((1 - δ) / 2) ^ finrank ℝ E) * μ (ball x r) ≤ μ (ball x r ∩ Ω) :=
  ofReal_pow_mul_measure_ball_le μ (by linarith) fun hr => h.exists_ball_subset_inter_ball hx hr hrR

/-- **The exterior measure density of a Reifenberg-flat set at its frontier.** For a
`(δ, R)`-Reifenberg flat set with `δ < 1`, an additive Haar measure `μ` on a space of dimension
`n`, a frontier point `x` and `r ≤ R`, `((1 - δ) / 2)ⁿ μ(B(x, r)) ≤ μ(B(x, r) \ Ω)`. -/
theorem ofReal_mul_measure_ball_le_measure_ball_diff (h : Ω.IsReifenbergFlat δ R) (hδ : δ < 1)
    {x : E} (hx : x ∈ frontier Ω) {r : ℝ} (hrR : r ≤ R) :
    ENNReal.ofReal (((1 - δ) / 2) ^ finrank ℝ E) * μ (ball x r) ≤ μ (ball x r \ Ω) :=
  ofReal_pow_mul_measure_ball_le μ (by linarith) fun hr => h.exists_ball_subset_ball_diff hx hr hrR

/-- **The exterior measure density of a Reifenberg-flat set.** For a `(δ, R)`-Reifenberg flat set
with `0 ≤ δ < 1` and an additive Haar measure `μ` on a space of dimension `n`, every ball `B(z, r)`
with `z` in the closure of `Ωᶜ` and `r ≤ 2 R` satisfies
`((1 - δ) / 4)ⁿ μ(B(z, r)) ≤ μ(B(z, r) \ Ω)`. -/
theorem ofReal_mul_measure_ball_le_measure_ball_diff_of_mem_closure_compl
    (h : Ω.IsReifenbergFlat δ R) (hδ₀ : 0 ≤ δ) (hδ : δ < 1) {z : E} (hz : z ∈ closure Ωᶜ) {r : ℝ}
    (hrR : r ≤ 2 * R) :
    ENNReal.ofReal (((1 - δ) / 4) ^ finrank ℝ E) * μ (ball z r) ≤ μ (ball z r \ Ω) :=
  ofReal_pow_mul_measure_ball_le μ (by linarith) fun hr =>
    h.exists_ball_subset_ball_diff_of_mem_closure_compl hδ₀ hz hr hrR

/-- **The measure density of a Reifenberg-flat set on its closure.** For a `(δ, R)`-Reifenberg
flat set with `0 ≤ δ < 1` and an additive Haar measure `μ` on a space of dimension `n`, every ball
`B(z, r)` with `z` in the closure of `Ω` and `r ≤ 2 R` satisfies
`((1 - δ) / 4)ⁿ μ(B(z, r)) ≤ μ(B(z, r) ∩ Ω)`. At the points of `Ω` this
is the density hypothesis on `S = Ω` of the Byun–Wang covering lemma
(`TauCeti.mul_measure_le_mul_measure_of_forall_ball`) and of the `Lᵖ` bound drawn from it
(`TauCeti.setLIntegral_rpow_le_of_forall_ball`), with `c = ((1 - δ) / 4)ⁿ` at every scale
up to `2 R`. -/
theorem ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_closure (h : Ω.IsReifenbergFlat δ R)
    (hδ₀ : 0 ≤ δ) (hδ : δ < 1) {z : E} (hz : z ∈ closure Ω) {r : ℝ} (hrR : r ≤ 2 * R) :
    ENNReal.ofReal (((1 - δ) / 4) ^ finrank ℝ E) * μ (ball z r) ≤ μ (ball z r ∩ Ω) :=
  ofReal_pow_mul_measure_ball_le μ (by linarith) fun hr =>
    h.exists_ball_subset_inter_ball_of_mem_closure hδ₀ hz hr hrR

/-- **The measure density of a Reifenberg-flat set on its closure, uniformly in `δ ≤ 1/2`.** For a
`(δ, R)`-Reifenberg flat set with `δ ≤ 1/2` and an additive Haar measure `μ` on a space of
dimension `n`, every ball `B(z, r)` with `z` in the closure of `Ω` and `r ≤ 2 R` satisfies
`8⁻ⁿ μ(B(z, r)) ≤ μ(B(z, r) ∩ Ω)`: the density constant `((1 - δ) / 4)ⁿ` of
`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_closure` is at least
`8⁻ⁿ`, independently of `δ`. -/
theorem ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_closure_of_le_half
    (h : Ω.IsReifenbergFlat δ R) (hδ : δ ≤ 1 / 2) {z : E} (hz : z ∈ closure Ω) {r : ℝ}
    (hrR : r ≤ 2 * R) :
    ENNReal.ofReal ((1 / 8) ^ finrank ℝ E) * μ (ball z r) ≤ μ (ball z r ∩ Ω) := by
  have h' := (h.mono hδ le_rfl).ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_closure μ
    (by norm_num) (by norm_num) hz hrR
  rwa [show ((1 : ℝ) - 1 / 2) / 4 = 1 / 8 by norm_num] at h'

/-- **The exterior measure density of a Reifenberg-flat set, in real form.** For a
`(δ, R)`-Reifenberg flat set with `0 ≤ δ < 1` and an additive Haar measure `μ` on a space of
dimension `n`, every ball `B(z, r)` with `z` in the closure of `Ωᶜ` and `r ≤ 2 R` satisfies
`((1 - δ) / 4)ⁿ μ(B(z, r)) ≤ μ(B(z, r) \ Ω)`, with real-valued measures. At the points
outside `Ω` this is the exterior density hypothesis of Meyers' estimates up to the boundary,
with `θ = ((1 - δ) / 4)ⁿ` and `r₀ = 2 R`. -/
theorem mul_measureReal_ball_le_measureReal_ball_diff_of_mem_closure_compl
    (h : Ω.IsReifenbergFlat δ R) (hδ₀ : 0 ≤ δ) (hδ : δ < 1) {z : E} (hz : z ∈ closure Ωᶜ) {r : ℝ}
    (hrR : r ≤ 2 * R) :
    ((1 - δ) / 4) ^ finrank ℝ E * μ.real (ball z r) ≤ μ.real (ball z r \ Ω) := by
  have hle := h.ofReal_mul_measure_ball_le_measure_ball_diff_of_mem_closure_compl μ hδ₀ hδ hz hrR
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (by positivity :
    (0 : ℝ) ≤ ((1 - δ) / 4) ^ finrank ℝ E), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne hle

/-- **The exterior measure density of a Reifenberg-flat set, in real form and uniformly in
`δ ≤ 1/2`.** For a `(δ, R)`-Reifenberg flat set with `δ ≤ 1/2` and an additive Haar measure `μ` on a
space of dimension `n`, every ball `B(z, r)` with `z` in the closure of `Ωᶜ` and `r ≤ 2 R` satisfies
`8⁻ⁿ μ(B(z, r)) ≤ μ(B(z, r) \ Ω)`, with real-valued measures. -/
theorem mul_measureReal_ball_le_measureReal_ball_diff_of_mem_closure_compl_of_le_half
    (h : Ω.IsReifenbergFlat δ R) (hδ : δ ≤ 1 / 2) {z : E} (hz : z ∈ closure Ωᶜ) {r : ℝ}
    (hrR : r ≤ 2 * R) :
    (1 / 8) ^ finrank ℝ E * μ.real (ball z r) ≤ μ.real (ball z r \ Ω) := by
  have h' := (h.mono hδ le_rfl).mul_measureReal_ball_le_measureReal_ball_diff_of_mem_closure_compl μ
    (by norm_num) (by norm_num) hz hrR
  rwa [show ((1 : ℝ) - 1 / 2) / 4 = 1 / 8 by norm_num] at h'

end Measure

end IsReifenbergFlat

/-- **A `C¹` graph patch is flat at the scale where the derivative barely varies.** Let `Ω` agree
on `B(x, ρ)` with the region `{z | γ z < ⟪z, ν⟫}` above the graph of a function `γ`, invariant
along the unit vector `ν` and differentiable on `B(x, ρ)`, through the point `x` of the graph. If
`‖Dγ(z) - Dγ(x)‖ ≤ δ` on `B(x, ρ)`, then `Ω` is trapped in `B(x, ρ)` between the hyperplanes at
distance `δ ρ` from `x` parallel to the tangent hyperplane at `x`. -/
private theorem exists_flat_of_norm_fderiv_sub_le [CompleteSpace E] {x ν : E} {γ : E → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hν : ‖ν‖ = 1) (hγ : ∀ z ∈ ball x ρ, DifferentiableAt ℝ γ z)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hx : ⟪x, ν⟫_ℝ = γ x)
    (hD : ∀ z ∈ ball x ρ, ‖fderiv ℝ γ z - fderiv ℝ γ x‖ ≤ δ)
    (hΩ : ball x ρ ∩ Ω = ball x ρ ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    ∃ n : E, ‖n‖ = 1 ∧ ball x ρ ∩ {z | δ * ρ < ⟪z - x, n⟫_ℝ} ⊆ Ω ∧
      ball x ρ ∩ Ω ⊆ {z | -(δ * ρ) < ⟪z - x, n⟫_ℝ} := by
  have hδ : 0 ≤ δ := by simpa using hD x (mem_ball_self hρ)
  -- The gradient `g` of `γ` at `x` is orthogonal to `ν`, so `m = ν - g` has norm at least `1`.
  set g := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ γ x)
  have hg : ∀ w, ⟪g, w⟫_ℝ = fderiv ℝ γ x w := fun _ => InnerProductSpace.toDual_symm_apply
  have hgν : ⟪g, ν⟫_ℝ = 0 := by
    rw [hg]
    exact TauCeti.fderiv_apply_eq_zero_of_apply_add_smul_neg ν fun t => by rw [hγν, hγν]
  set m := ν - g
  have hmν : ⟪m, ν⟫_ℝ = 1 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hν, hgν]
    norm_num
  have hm : 1 ≤ ‖m‖ := by simpa [hν, hmν] using real_inner_le_norm m ν
  have hm0 : 0 < ‖m‖ := one_pos.trans_le hm
  -- In terms of `m`, the height above the tangent hyperplane is `⟪z - x, ν⟫ - Dγ(x) (z - x)`.
  have hinner : ∀ z, ⟪z - x, ‖m‖⁻¹ • m⟫_ℝ =
      ‖m‖⁻¹ * (⟪z, ν⟫_ℝ - γ x - fderiv ℝ γ x (z - x)) := fun z => by
    rw [real_inner_smul_right, inner_sub_right, real_inner_comm g, hg, inner_sub_left, hx]
  -- The mean value theorem: the graph stays within `δ ρ` of the tangent hyperplane.
  have hmv : ∀ z ∈ ball x ρ, |γ z - γ x - fderiv ℝ γ x (z - x)| ≤ δ * ρ := fun z hz => by
    have h := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le' hγ hD (mem_ball_self hρ) hz
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ)
    exact (mem_ball_iff_norm.1 hz).le
  have hk0 : 0 < ‖m‖⁻¹ := inv_pos.2 hm0
  have hk1 : ‖m‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
  refine ⟨‖m‖⁻¹ • m, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'], ?_, ?_⟩
  · rintro z ⟨hzb, hz⟩
    simp only [mem_ofPred_eq, hinner] at hz
    have hmvz := (abs_le.1 (hmv z hzb)).2
    have hzΩ : z ∈ ball x ρ ∩ {z | γ z < ⟪z, ν⟫_ℝ} := ⟨hzb, by
      simp only [mem_ofPred_eq]
      nlinarith [mul_nonneg hδ hρ.le]⟩
    exact (hΩ ▸ hzΩ).2
  · intro z hz
    have hzΩ : γ z < ⟪z, ν⟫_ℝ := ((hΩ ▸ hz : z ∈ ball x ρ ∩ {z | γ z < ⟪z, ν⟫_ℝ})).2
    have hmvz := (abs_le.1 (hmv z hz.1)).1
    simp only [mem_ofPred_eq, hinner]
    nlinarith [mul_nonneg hδ hρ.le]

/-- **A domain with `C¹` boundary is Reifenberg flat with every `δ > 0`.** If `Ω` has `C¹` graph
boundary and compact frontier, for instance if it is bounded in a finite-dimensional space, then
for every `δ > 0` there is `R > 0` such that `Ω` is `(δ, R)`-Reifenberg flat. -/
theorem HasC1GraphBoundary.exists_isReifenbergFlat [CompleteSpace E] (hΩ : Ω.HasC1GraphBoundary)
    (hK : IsCompact (frontier Ω)) (hδ : 0 < δ) : ∃ R, 0 < R ∧ Ω.IsReifenbergFlat δ R := by
  choose! ν γ G r hν hγ hγν _ hr hpatch using hasC1GraphBoundary_iff.1 hΩ
  -- At each frontier point `x₀`, a radius `s x₀ ≤ r x₀` on which `Dγ` moves by less than `δ / 2`.
  have hs : ∀ x₀ ∈ frontier Ω, ∃ s, 0 < s ∧ s ≤ r x₀ ∧
      ∀ z ∈ ball x₀ s, ‖fderiv ℝ (γ x₀) z - fderiv ℝ (γ x₀) x₀‖ < δ / 2 := by
    intro x₀ hx₀
    obtain ⟨s, hs, hsub⟩ := Metric.continuous_iff.1 ((hγ x₀ hx₀).continuous_fderiv one_ne_zero) x₀
      (δ / 2) (half_pos hδ)
    exact ⟨min s (r x₀), lt_min hs (hr x₀ hx₀), min_le_right _ _, fun z hz => by
      rw [← dist_eq_norm]
      exact hsub z (lt_of_lt_of_le hz (min_le_left _ _))⟩
  choose! s hs0 hsr hsD using hs
  -- A Lebesgue number of the cover of the frontier by the balls `B(x₀, s x₀)` is the scale.
  obtain ⟨R, hR, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x₀ : frontier Ω => ball (x₀ : E) (s x₀)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hs0 x hx)⟩)
  refine ⟨R, hR, fun x hx ρ hρ hρR => ?_⟩
  obtain ⟨⟨x₀, hx₀⟩, hsub⟩ := hleb x hx
  have hρs : ball x ρ ⊆ ball x₀ (s x₀) := (ball_subset_ball hρR).trans hsub
  have hρr : ball x ρ ⊆ ball x₀ (r x₀) := hρs.trans (ball_subset_ball (hsr x₀ hx₀))
  have hγd : Differentiable ℝ (γ x₀) := (hγ x₀ hx₀).differentiable one_ne_zero
  -- The frontier point `x` lies on the graph of the chart at `x₀`.
  have hxg : ⟪x, ν x₀⟫_ℝ = γ x₀ x := by
    have hxU : x ∈ ball x₀ (r x₀) := hρr (mem_ball_self hρ)
    have := (Set.ext_iff.1 (TauCeti.inter_frontier_eq_inter_setOf_inner_eq isOpen_ball
      (norm_ne_zero_iff.1 (by rw [hν x₀ hx₀]; exact one_ne_zero)) hγd.continuous.continuousOn
      (hγν x₀ hx₀) (hpatch x₀ hx₀)) x).1 ⟨hxU, hx⟩
    exact this.2
  refine exists_flat_of_norm_fderiv_sub_le hρ (hν x₀ hx₀) (fun z _ => hγd z) (hγν x₀ hx₀) hxg
    (fun z hz => ?_) ?_
  · calc ‖fderiv ℝ (γ x₀) z - fderiv ℝ (γ x₀) x‖
        ≤ ‖fderiv ℝ (γ x₀) z - fderiv ℝ (γ x₀) x₀‖ + ‖fderiv ℝ (γ x₀) x - fderiv ℝ (γ x₀) x₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans_eq (by rw [norm_sub_rev (fderiv ℝ _ x₀)])
      _ ≤ δ / 2 + δ / 2 :=
          add_le_add (hsD x₀ hx₀ z (hρs hz)).le (hsD x₀ hx₀ x (hρs (mem_ball_self hρ))).le
      _ = δ := add_halves δ
  · rw [← inter_eq_left.2 hρr, inter_assoc, hpatch x₀ hx₀, ← inter_assoc, inter_eq_left.2 hρr]

end Set
