/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.TwoVector
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Measure.Hausdorff.LocalInverse
import TauCeti.Order.Interval.Finite

/-!
# A pseudoholomorphic disc through a point meeting a set of finite area in a compact set

Let `F` be a finite-dimensional complex inner product space of dimension at least `2`, such as
`ℂ²` for a chart of an almost complex four-manifold, and let `J : F → (F →L[ℝ] F)` be an almost
complex structure of class `C²` near `0`, standard at `0`. Let `Z ⊆ F` have finite
two-dimensional Hausdorff measure near `0`. This file shows that some nonconstant
`J`-holomorphic disc `u` through `0` meets `Z` only inside a compact subdisc of its domain: there
is `ρ < 1` with `‖z‖ ≤ ρ` whenever `‖z‖ < 1` and `u z ∈ Z`, and there are only countably many
such `z` (`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem`). When `Z` is
closed, the preimage of `Z` in the unit disc is then closed in the closed disc of radius `ρ`, hence
compact. Positive cohomology assignments (`TauCeti.PositiveCohomologyAssignment`) assign integers
exactly to the discs whose preimage of `Z` is compact, and are positive on the nonconstant
pseudoholomorphic ones meeting `Z`. For closed `Z`, such a disc through each point of `Z` is what
turns that positivity into information at every point of `Z`. In Taubes's analysis of the
large-parameter limits of the Seiberg–Witten equations, such discs are the input that shows that
the zero set of a limit whose integers all vanish is empty, and they start his reconstruction of
a pseudoholomorphic curve from the limit.

The disc is chosen in the pencil of discs through `0` whose first jets span a complex plane.
Take orthonormal `ξ₀, η` and the discs `u_ξ` through `0` with first jets
`ξ(s) = (ξ₀ + s η) / 2`, `|s| < 1/2`, of
`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_and_apply_smul_eq`.
Their derivatives are close to those of the complex lines `w ↦ w ξ`, and so is their dependence on
the first jet: `Du_ξ - Du_{ξ'}` is within `‖ξ - ξ'‖ / 8` of the derivative of `w ↦ w (ξ - ξ')`.
For the complex lines, the map `(s, z) ↦ z ξ(s)` is antilipschitz on the region `ρ < |z| < ε`,
since `ξ₀` and `η` are orthonormal; the two closeness estimates keep it so for the discs
(`TauCeti.norm_sub_add_mul_norm_sub_le_mul_norm_sub`). Antilipschitz maps do not decrease Hausdorff
measure by more than a constant factor, so the set `S` of parameters `(s, z)` in this region with
`u_{ξ(s)}(z) ∈ Z` has finite two-dimensional Hausdorff measure. By Eilenberg's inequality
(`TauCeti.ae_finite_preimage_prodMk`), for almost every `s` the slice of `S` over `s` is finite:
the disc `u_{ξ(s)}` meets `Z` in finitely many points with `ρ < |z| < ε`. Taking a sequence of
radii `ρ` tending to `0`, almost every disc meets `Z` in countably many points. A circle of radius
`ρ₂ ∈ (ρ, ε)` beyond the last of those inside it, at radius `ρ₁ < ρ₂`, then bounds a disc
`w ↦ u_{ξ(s)}(ρ₂ w)` whose preimage of `Z` lies in the closed disc of radius `ρ₁ / ρ₂`.

The theorem itself needs no closedness of `Z`; closedness only enters in deducing that the
preimage of `Z` is compact. The disc stays inside any prescribed ball about `0` in which `Z` has
finite measure.

The same holds through any point `p` of a finite-dimensional real normed space of dimension at
least `4`, for a structure of class `C²` near `p` that need not be standard there
(`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank`):
a real-linear frame `Φ : ℂⁿ → E` with `J(p) Φ = Φ i` reads `J` near `p` as a structure on `ℂⁿ`
standard at `0`, and the affine map `x ↦ p + Φ x` carries the disc found there back. This is the
form in which the disc is read in a chart of an almost complex manifold.

## Main results

* `TauCeti.IsNearLinearDiscFamily`: a family of maps `u_ξ` through `0`, indexed by vectors
  `‖ξ‖ ≤ 1`, that are differentiable on a disc, with derivatives uniformly close to those of the
  complex lines `w ↦ w ξ`, and likewise for the differences `u_ξ - u_{ξ'}`.
* `TauCeti.norm_sub_add_mul_norm_sub_le_mul_norm_sub`: the pencil of the maps `u_ξ` of such a
  family with parameters `ξ = (ξ₀ + s η) / 2` is antilipschitz in `(s, z)` on `ρ ≤ |z| < ε`.
* `TauCeti.IsNearLinearDiscFamily.exists_ne_zero_forall_norm_le_of_mem`: in such a family, some
  `u_ξ` with nonzero parameter `‖ξ‖ < 1` meets `Z` in countably many points and misses it on an
  annulus.
* `TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem`: a nonconstant
  `J`-holomorphic disc through `0` whose preimage of a set `Z` of finite two-dimensional Hausdorff
  measure near `0` is countable and lies in a closed disc of radius less than `1`.
* `TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank`:
  the same through any point of a real chart of dimension at least `4`.
* `ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top`:
  the affine coordinates at a point `p` used for this, in which `J` is standard at the centre and
  the preimage of a set of finite Hausdorff measure near `p` has finite Hausdorff measure on a ball.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* H. Federer, *Geometric Measure Theory*, 2.10.25.
-/

public section

noncomputable section

open Complex Metric Set Filter MeasureTheory Module
open scoped NNReal ENNReal Topology InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The parameters `(ξ₀ + s η) / 2` of the pencil have norm less than `1` for unit `ξ₀, η` and
`|s| < 1/2`. -/
private theorem norm_two_inv_smul_add_smul_lt {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1) (hη : ‖η‖ = 1) {s : ℂ}
    (hs : ‖s‖ < 2⁻¹) : ‖(2⁻¹ : ℂ) • (ξ₀ + s • η)‖ < 1 := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have := (norm_add_le ξ₀ (s • η)).trans_eq (by rw [norm_smul, h₀, hη, mul_one])
  linarith

/-- A family of maps `u_ξ : ℂ → F`, indexed by vectors `‖ξ‖ ≤ 1`, that are close to the complex
lines `w ↦ w ξ` on the disc of radius `ε`: each `u_ξ` is differentiable there and passes through
`0`, its derivative is within `κ` of the derivative of `w ↦ w ξ`, and its dependence on `ξ` is
close to that of the complex lines, in that `Du_ξ - Du_{ξ'}` is within `‖ξ - ξ'‖ / 8` of the
derivative of `w ↦ w (ξ - ξ')`. The parameter `ξ` need not be the first jet of `u_ξ` at `0`, which
is only within `κ` of it. The `J`-holomorphic discs of
`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_and_apply_smul_eq`
form such a family, and have first jet `ξ`. -/
structure IsNearLinearDiscFamily (u : F → ℂ → F) (ε κ : ℝ) : Prop where
  /-- Each `u_ξ` is differentiable on the disc of radius `ε`. -/
  differentiableOn : ∀ ξ : F, ‖ξ‖ ≤ 1 → DifferentiableOn ℝ (u ξ) (ball 0 ε)
  /-- Each `u_ξ` passes through `0`. -/
  apply_zero : ∀ ξ : F, ‖ξ‖ ≤ 1 → u ξ 0 = 0
  /-- The derivative of `u_ξ` is within `κ` of that of the complex line `w ↦ w ξ`. -/
  norm_fderiv_sub_le : ∀ ξ : F, ‖ξ‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε,
    ‖fderiv ℝ (u ξ) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ
  /-- `Du_ξ - Du_{ξ'}` is within `‖ξ - ξ'‖ / 8` of the derivative of `w ↦ w (ξ - ξ')`. -/
  norm_fderiv_sub_fderiv_sub_le : ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε,
    ‖fderiv ℝ (u ξ) z - fderiv ℝ (u ξ') z -
      (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖

namespace IsNearLinearDiscFamily

variable {u : F → ℂ → F} {ε κ : ℝ}

/-- A family close to the complex lines within `κ` on a disc is so within every `κ' ≥ κ` on every
smaller disc. -/
theorem mono (hu : IsNearLinearDiscFamily u ε κ) {ε' κ' : ℝ} (hε : ε' ≤ ε) (hκ : κ ≤ κ') :
    IsNearLinearDiscFamily u ε' κ' where
  differentiableOn ξ hξ := (hu.differentiableOn ξ hξ).mono (ball_subset_ball hε)
  apply_zero := hu.apply_zero
  norm_fderiv_sub_le ξ hξ z hz := (hu.norm_fderiv_sub_le ξ hξ z (ball_subset_ball hε hz)).trans hκ
  norm_fderiv_sub_fderiv_sub_le ξ ξ' hξ hξ' z hz :=
    hu.norm_fderiv_sub_fderiv_sub_le ξ ξ' hξ hξ' z (ball_subset_ball hε hz)

/-- Each map of the family is differentiable at every point of the open disc. -/
private theorem differentiableAt (hu : IsNearLinearDiscFamily u ε κ) {ξ : F} (hξ : ‖ξ‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ε) : DifferentiableAt ℝ (u ξ) z :=
  (hu.differentiableOn ξ hξ).differentiableAt (isOpen_ball.mem_nhds hz)

/-- `u_ξ - (w ↦ w ξ)` is `κ`-Lipschitz on the disc of radius `ε`. -/
private theorem norm_sub_smul_sub_sub_smul_le (hu : IsNearLinearDiscFamily u ε κ) {ξ : F}
    (hξ : ‖ξ‖ ≤ 1) {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) ε) (hz' : z' ∈ ball (0 : ℂ) ε) :
    ‖(u ξ z - z • ξ) - (u ξ z' - z' • ξ)‖ ≤ κ * ‖z - z'‖ := by
  rw [sub_sub_sub_comm]
  simpa [sub_smul] using Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw ↦ hu.differentiableAt hξ hw) (hu.norm_fderiv_sub_le ξ hξ) (convex_ball _ _) hz' hz

/-- `u_ξ(z) - u_{ξ'}(z)` is within `‖ξ - ξ'‖ ‖z‖ / 8` of `z (ξ - ξ')` on the disc of radius `ε`. -/
private theorem norm_sub_sub_smul_sub_le (hu : IsNearLinearDiscFamily u ε κ) {ξ ξ' : F}
    (hξ : ‖ξ‖ ≤ 1) (hξ' : ‖ξ'‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ε) :
    ‖u ξ z - u ξ' z - z • (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := fun w ↦ u ξ w - u ξ' w)
    (fun w hw ↦ (hu.differentiableAt hξ hw).fun_sub (hu.differentiableAt hξ' hw))
    (fun w hw ↦ by
      rw [fderiv_fun_sub (hu.differentiableAt hξ hw) (hu.differentiableAt hξ' hw)]
      exact hu.norm_fderiv_sub_fderiv_sub_le ξ ξ' hξ hξ' w hw)
    (convex_ball _ _) (mem_ball_self (pos_of_mem_ball hz)) hz
  simpa [hu.apply_zero ξ hξ, hu.apply_zero ξ' hξ'] using h

/-- A map of the family is bounded by `(1 + κ) ‖z‖` on the disc of radius `ε`. -/
private theorem norm_apply_le (hu : IsNearLinearDiscFamily u ε κ) {ξ : F} (hξ : ‖ξ‖ ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ε) : ‖u ξ z‖ ≤ (1 + κ) * ‖z‖ := by
  have h := hu.norm_sub_smul_sub_sub_smul_le hξ hz (mem_ball_self (pos_of_mem_ball hz))
  rw [hu.apply_zero ξ hξ, zero_smul, sub_zero, sub_zero, sub_zero] at h
  calc ‖u ξ z‖ = ‖(u ξ z - z • ξ) + z • ξ‖ := by rw [sub_add_cancel]
    _ ≤ κ * ‖z‖ + ‖z‖ * ‖ξ‖ := (norm_add_le _ _).trans (add_le_add h (norm_smul z ξ).le)
    _ ≤ (1 + κ) * ‖z‖ := by nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_left hξ (norm_nonneg z)]

end IsNearLinearDiscFamily

section Pencil

variable {u : F → ℂ → F} {ε κ : ℝ}

/-- **The pencil of discs through `0` is antilipschitz away from `0`.** Let `ξ₀, η` be orthonormal
and let `u_ξ`, for `‖ξ‖ ≤ 1`, be a family of maps through `0` on the disc of radius `ε` close to the
complex lines (`TauCeti.IsNearLinearDiscFamily`): differentiable, with derivatives within
`κ ≤ 1 / 16` of those of the complex lines `w ↦ w ξ`, and with dependence on `ξ` within
`‖ξ - ξ'‖ / 8` of that of the complex lines. Then the pencil `(s, z) ↦ u_{ξ(s)}(z)` with
`ξ(s) = (ξ₀ + s η) / 2` satisfies, for `|s|, |s'| < 1/2`, `z, z'` in the disc of radius `ε` and
`ρ ≤ |z|`,

`|z - z'| + ρ |s - s'| ≤ 16 ‖u_{ξ(s)}(z) - u_{ξ(s')}(z')‖`. -/
theorem norm_sub_add_mul_norm_sub_le_mul_norm_sub {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1) (hη : ‖η‖ = 1)
    (h : ⟪ξ₀, η⟫_ℂ = 0) (hκ : κ ≤ 16⁻¹) (hu : IsNearLinearDiscFamily u ε κ)
    {s s' : ℂ} (hs : ‖s‖ < 2⁻¹) (hs' : ‖s'‖ < 2⁻¹) {ρ : ℝ} {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) ε)
    (hz' : z' ∈ ball (0 : ℂ) ε) (hρ : ρ ≤ ‖z‖) :
    ‖z - z'‖ + ρ * ‖s - s'‖ ≤
      16 * ‖u ((2⁻¹ : ℂ) • (ξ₀ + s • η)) z - u ((2⁻¹ : ℂ) • (ξ₀ + s' • η)) z'‖ := by
  set ξ := (2⁻¹ : ℂ) • (ξ₀ + s • η)
  set ξ' := (2⁻¹ : ℂ) • (ξ₀ + s' • η)
  have hnorm : ∀ t : ℂ, ‖t‖ < 2⁻¹ → ‖(2⁻¹ : ℂ) • (ξ₀ + t • η)‖ ≤ 1 := fun t ht ↦
    (norm_two_inv_smul_add_smul_lt h₀ hη ht).le
  have hξξ : ξ - ξ' = (2⁻¹ * (s - s')) • η := by simp only [ξ, ξ', mul_smul]; module
  have hnξ : ‖ξ - ξ'‖ = 2⁻¹ * ‖s - s'‖ := by
    rw [hξξ, norm_smul, norm_mul, norm_inv, Complex.norm_ofNat, hη, mul_one]
  -- The error terms: the dependence on `ξ` at `z` and the closeness of `u_{ξ'}` to its line.
  have hA := hu.norm_sub_sub_smul_sub_le (hnorm s hs) (hnorm s' hs') hz
  have hB := hu.norm_sub_smul_sub_sub_smul_le (hnorm s' hs') hz hz'
  -- The main term is the difference of the complex lines, in coordinates along `ξ₀` and `η`.
  have hmain := norm_add_norm_le_two_mul_norm_smul_add_smul h₀ hη h (z - z')
    (z * (s - s') + (z - z') * s')
  have hsplit : u ξ z - u ξ' z' = (u ξ z - u ξ' z - z • (ξ - ξ')) +
      ((u ξ' z - z • ξ') - (u ξ' z' - z' • ξ')) +
        (2⁻¹ : ℂ) • ((z - z') • ξ₀ + (z * (s - s') + (z - z') * s') • η) := by
    simp only [ξ, ξ']; module
  have hlow : ‖z‖ * ‖s - s'‖ - 2⁻¹ * ‖z - z'‖ ≤ ‖z * (s - s') + (z - z') * s'‖ := by
    have h1 := norm_sub_norm_le (z * (s - s')) (-((z - z') * s'))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul] at h1
    nlinarith [norm_nonneg (z - z')]
  have hfin : ‖(2⁻¹ : ℂ) • ((z - z') • ξ₀ + (z * (s - s') + (z - z') * s') • η)‖ ≤
      ‖u ξ z - u ξ' z'‖ + 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ + κ * ‖z - z'‖ := by
    rw [show (2⁻¹ : ℂ) • ((z - z') • ξ₀ + (z * (s - s') + (z - z') * s') • η) =
        (u ξ z - u ξ' z') - (u ξ z - u ξ' z - z • (ξ - ξ')) -
          ((u ξ' z - z • ξ') - (u ξ' z' - z' • ξ')) by rw [hsplit]; abel]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hA)) hB)
  rw [norm_smul, norm_inv, Complex.norm_ofNat] at hfin
  rw [hnξ] at hfin
  nlinarith [norm_nonneg (z - z'), norm_nonneg (s - s'), mul_nonneg (norm_nonneg z)
    (norm_nonneg (s - s')), mul_le_mul_of_nonneg_right hρ (norm_nonneg (s - s')),
    mul_le_mul_of_nonneg_right hκ (norm_nonneg (z - z'))]

/-- **The parameters of the pencil meeting `Z` form a set of finite area.** Under the hypotheses of
`TauCeti.norm_sub_add_mul_norm_sub_le_mul_norm_sub`, let `0 < ρ ≤ 1` and let `Z` have finite
two-dimensional Hausdorff measure in the ball of radius `r ≥ 2 ε`. Then the parameters `(s, z)`
with `|s| < 1/2` and `ρ < |z| < ε` at which the disc `u_{ξ(s)}` meets `Z` form a set of finite
two-dimensional Hausdorff measure: the pencil is antilipschitz there and maps into that ball. -/
private theorem hausdorffMeasure_setOf_pencil_mem_ne_top [MeasurableSpace F] [BorelSpace F]
    {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1) (hη : ‖η‖ = 1) (h : ⟪ξ₀, η⟫_ℂ = 0) (hκ : κ ≤ 16⁻¹)
    (hu : IsNearLinearDiscFamily u ε κ) {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hεr : 2 * ε ≤ r)
    {Z : Set F} (hZ : μH[2] (Z ∩ ball 0 r) ≠ ∞) :
    μH[2] {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ρ < ‖p.2‖ ∧ ‖p.2‖ < ε ∧
      u ((2⁻¹ : ℂ) • (ξ₀ + p.1 • η)) p.2 ∈ Z} ≠ ∞ := by
  set R := {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ρ < ‖p.2‖ ∧ ‖p.2‖ < ε}
  set f : R → F := fun p ↦ u ((2⁻¹ : ℂ) • (ξ₀ + p.val.1 • η)) p.val.2
  have hf : AntilipschitzWith (Real.toNNReal (16 / ρ)) f := by
    refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
    obtain ⟨hp1, hp2, hp3⟩ := p.property
    obtain ⟨hq1, -, hq3⟩ := q.property
    have key := norm_sub_add_mul_norm_sub_le_mul_norm_sub h₀ hη h hκ hu hp1 hq1
      (mem_ball_zero_iff.2 hp3) (mem_ball_zero_iff.2 hq3) hp2.le
    replace key : ‖p.val.2 - q.val.2‖ + ρ * ‖p.val.1 - q.val.1‖ ≤ 16 * ‖f p - f q‖ := key
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hρ]
    have hmax := max_le_add_of_nonneg (norm_nonneg (p.val.1 - q.val.1))
      (norm_nonneg (p.val.2 - q.val.2))
    nlinarith [norm_nonneg (p.val.1 - q.val.1), norm_nonneg (p.val.2 - q.val.2),
      mul_le_mul_of_nonneg_right hmax hρ.le,
      mul_le_mul_of_nonneg_right hρ1 (norm_nonneg (p.val.2 - q.val.2))]
  have hball : ∀ p : R, f p ∈ ball (0 : F) r := fun p ↦ by
    obtain ⟨hp1, -, hp3⟩ := p.property
    have hb : ‖f p‖ ≤ (1 + κ) * ‖p.val.2‖ :=
      hu.norm_apply_le (norm_two_inv_smul_add_smul_lt h₀ hη hp1).le (mem_ball_zero_iff.2 hp3)
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg p.val.2, mul_le_mul_of_nonneg_right hκ (norm_nonneg p.val.2)]
  have hset : {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ρ < ‖p.2‖ ∧ ‖p.2‖ < ε ∧
      u ((2⁻¹ : ℂ) • (ξ₀ + p.1 • η)) p.2 ∈ Z} = Subtype.val '' (f ⁻¹' (Z ∩ ball 0 r)) := by
    ext p
    refine ⟨fun ⟨h1, h2, h3, hZp⟩ ↦ ⟨⟨p, h1, h2, h3⟩, ⟨hZp, hball _⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨hZq, -⟩, rfl⟩
    exact ⟨q.property.1, q.property.2.1, q.property.2.2, hZq⟩
  rw [hset, isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_two)]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top) hZ)
    (hf.hausdorffMeasure_preimage_le zero_le_two _)

/-- **A disc of the pencil meeting `Z` only inside a smaller circle.** Let `F` have dimension at
least `2`, let `u_ξ`, for `‖ξ‖ ≤ 1`, be a family of maps through `0` on the disc of radius `ε₀`
close to the complex lines within `1 / 16` (`TauCeti.IsNearLinearDiscFamily`), and let `Z` have
finite two-dimensional Hausdorff measure in the ball of radius `r`. Then there are `ε ≤ ε₀` with
`2 ε ≤ r`, a nonzero parameter `‖ξ‖ < 1` and radii `0 ≤ ρ₁ < ρ₂ < ε` such that `u_ξ` meets `Z` at
countably many points of the disc of radius `ε`, and every `z` with `‖z‖ < ρ₂` and `u_ξ(z) ∈ Z` has
`‖z‖ ≤ ρ₁`. -/
theorem IsNearLinearDiscFamily.exists_ne_zero_forall_norm_le_of_mem
    [MeasurableSpace F] [BorelSpace F] (hF : 2 ≤ finrank ℂ F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hu : IsNearLinearDiscFamily u ε₀ 16⁻¹) {Z : Set F} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball 0 r) ≠ ∞) :
    ∃ ε ≤ ε₀, 2 * ε ≤ r ∧ ∃ ξ : F, ‖ξ‖ < 1 ∧ ξ ≠ 0 ∧ (ball 0 ε ∩ u ξ ⁻¹' Z).Countable ∧
      ∃ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < ε ∧ ∀ z : ℂ, ‖z‖ < ρ₂ → u ξ z ∈ Z → ‖z‖ ≤ ρ₁ := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  -- An orthonormal pair `ξ₀, η` spanning the parameters of the pencil.
  set b := stdOrthonormalBasis ℂ F
  have h₀ : ‖b ⟨0, by omega⟩‖ = 1 := b.orthonormal.1 _
  have hη : ‖b ⟨1, by omega⟩‖ = 1 := b.orthonormal.1 _
  have h : ⟪b ⟨0, by omega⟩, b ⟨1, by omega⟩⟫_ℂ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff])
  set ξ₀ := b ⟨0, by omega⟩
  set η := b ⟨1, by omega⟩
  -- Shrink the discs to radius `ε = min ε₀ (min (r / 2) 2)`, so that `ρ = ε / (n + 2) ≤ 1`.
  set ε := min ε₀ (min (r / 2) 2)
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) two_pos)
  have hεr : 2 * ε ≤ r := by linarith [min_le_right ε₀ (min (r / 2) 2), min_le_left (r / 2) 2]
  have hε2 : ε ≤ 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- Almost every disc of the pencil meets `Z` finitely often in each `ε / (n + 2) < |z| < ε`.
  have hS (n : ℕ) : μH[(finrank ℝ ℂ : ℝ)] {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ε / (n + 2) < ‖p.2‖ ∧
      ‖p.2‖ < ε ∧ u ((2⁻¹ : ℂ) • (ξ₀ + p.1 • η)) p.2 ∈ Z} ≠ ∞ := by
    rw [Complex.finrank_real_complex, Nat.cast_ofNat]
    exact hausdorffMeasure_setOf_pencil_mem_ne_top h₀ hη h le_rfl
      (hu.mono (min_le_left _ _) le_rfl) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])) hεr hZ
  obtain ⟨s, hs, hfins⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 2⁻¹)).ne'
    (ae_restrict_of_ae (ae_all_iff.2 fun n ↦ ae_finite_preimage_prodMk volume (hS n)))
  rw [mem_ball_zero_iff] at hs
  have hfin := hfins 0
  rw [Nat.cast_zero, zero_add] at hfin
  -- The norms of that finite set beyond `ε / 2` are at least some `c > ε / 2`.
  obtain ⟨c, hc, hle⟩ := exists_lt_forall_le_of_finite_inter_Ioo
    (show ε / 2 < 3 * ε / 4 by linarith) ((hfin.image (‖·‖)).subset inter_subset_left)
  refine ⟨ε, min_le_left _ _, hεr, (2⁻¹ : ℂ) • (ξ₀ + s • η),
    norm_two_inv_smul_add_smul_lt h₀ hη hs, fun h0 ↦ ?_, ?_, ε / 2, min c (3 * ε / 4), by linarith,
    lt_min hc (by linarith), (min_le_right _ _).trans_lt (by linarith), fun z hz hzZ ↦ ?_⟩
  · -- The parameter is nonzero, since its coordinate along `ξ₀` is `1 / 2`.
    have := norm_add_norm_le_two_mul_norm_smul_add_smul h₀ hη h 1 s
    rw [one_smul, show ξ₀ + s • η = (2 : ℂ) • ((2⁻¹ : ℂ) • (ξ₀ + s • η)) by simp [smul_smul],
      h0, smul_zero, norm_zero, norm_one] at this
    linarith [norm_nonneg s]
  · -- The annuli exhaust the punctured disc.
    refine ((countable_singleton (0 : ℂ)).union
      (countable_iUnion fun n ↦ (hfins n).countable)).mono fun z ⟨hz, hzZ⟩ ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · exact .inl rfl
    obtain ⟨n, hn⟩ := exists_nat_gt (ε / ‖z‖)
    refine .inr (mem_iUnion.2 ⟨n, hs, ?_, mem_ball_zero_iff.1 hz, hzZ⟩)
    rw [div_lt_iff₀ (norm_pos_iff.2 hz0)] at hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  · by_contra! hρz
    have hz' : ‖z‖ < 3 * ε / 4 := hz.trans_le (min_le_right _ _)
    linarith [hle _ ⟨z, ⟨hs, hρz, by linarith, hzZ⟩, rfl⟩ hρz, min_le_left c (3 * ε / 4)]

end Pencil

/-- **A pseudoholomorphic disc through a point meeting a set of finite area in a compact set.** Let
`F` be a finite-dimensional complex inner product space of dimension at least `2` and let
`J : F → (F →L[ℝ] F)` be of class `C²` near `0`, with `J(0) v = i v` and `J(x)² = -1` near `0`,
as for an almost complex structure in coordinates centred at a point where it is standard. Let
`Z ⊆ F` have finite two-dimensional Hausdorff measure in the ball of radius `r > 0` about `0`. Then
there are `R > 1` and a map `u : ℂ → F`, `C¹` on the disc of radius `R`, with `u(0) = 0` and nonzero
first jet `∂ₛu(0)`, solving `∂ₛu + J(u) ∂ₜu = 0` on that disc and mapping it into the ball of
radius `r`, together with `ρ < 1` such that every `z` in the unit disc with `u(z) ∈ Z` has
`‖z‖ ≤ ρ`; moreover there are only countably many such `z`. So the restriction of `u` to the unit
disc is a nonconstant `J`-holomorphic disc through `0` whose preimage of `Z` is countable and lies
in a compact subdisc. -/
theorem exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem [FiniteDimensional ℂ F]
    [MeasurableSpace F] [BorelSpace F] (hF : 2 ≤ finrank ℂ F) {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {Z : Set F} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball 0 r) ≠ ∞) :
    ∃ R > 1, ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 R) ∧ u 0 = 0 ∧ fderiv ℝ u 0 1 ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      MapsTo u (ball 0 R) (ball 0 r) ∧ (ball 0 1 ∩ u ⁻¹' Z).Countable ∧
        ∃ ρ < 1, ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Z → ‖z‖ ≤ ρ := by
  -- The discs `u_ξ` through `0`, within `1/16` of complex lines, and one of them meeting `Z` only
  -- within radius `ρ₁` inside the disc of radius `ρ₂`.
  obtain ⟨ε₀, hε₀, u, hu, -, hjet⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_and_apply_smul_eq
      hJ hJ0 hJJ (κ := 16⁻¹) (by norm_num)
  have hfam : IsNearLinearDiscFamily u ε₀ 16⁻¹ := ⟨fun ξ hξ ↦ (hu ξ hξ).1.differentiableOn
    one_ne_zero, fun ξ hξ ↦ (hu ξ hξ).2.1, fun ξ hξ ↦ (hu ξ hξ).2.2.2.2, hjet⟩
  obtain ⟨ε, hεε₀, hεr, ξ, hξ, hξ0, hcount, ρ₁, ρ₂, hρ₁, hρ₁₂, hρ₂ε, hT⟩ :=
    hfam.exists_ne_zero_forall_norm_le_of_mem hF hε₀ hr hZ
  replace hξ := hξ.le
  obtain ⟨huC, hu0, hu1, heq, -⟩ := hu ξ hξ
  have hρ₂ : 0 < ρ₂ := by linarith
  have hεsub : ball (0 : ℂ) ε ⊆ ball 0 ε₀ := ball_subset_ball hεε₀
  -- The disc `w ↦ u_ξ(ρ₂ w)`, on the disc of radius `ε / ρ₂ > 1`.
  have hmapsε : MapsTo (fun w : ℂ ↦ ρ₂ • w) (ball 0 (ε / ρ₂)) (ball 0 ε) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ₂.le]
    rw [mem_ball_zero_iff, lt_div_iff₀ hρ₂] at hw
    linarith
  have hmaps := hmapsε.mono_right hεsub
  have hfd : ∀ w ∈ ball (0 : ℂ) (ε / ρ₂), fderiv ℝ (fun w ↦ u ξ (ρ₂ • w)) w =
      (fderiv ℝ (u ξ) (ρ₂ • w)).comp (ρ₂ • ContinuousLinearMap.id ℝ ℂ) := fun w hw ↦
    (hfam.differentiableAt hξ (hmaps hw)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_smul ρ₂) |>.fderiv
  refine ⟨ε / ρ₂, (one_lt_div hρ₂).2 hρ₂ε, fun w ↦ u ξ (ρ₂ • w),
    huC.comp (contDiff_const_smul ρ₂).contDiffOn hmaps, by simpa using hu0, ?_, fun w hw ↦ ?_,
    fun w hw ↦ ?_, ?_, ρ₁ / ρ₂, (div_lt_one hρ₂).2 hρ₁₂, fun w hw hwZ ↦ ?_⟩
  · rw [hfd 0 (mem_ball_self (div_pos (by linarith) hρ₂))]
    simpa [hu1] using smul_ne_zero hρ₂.ne' hξ0
  · rw [hfd w hw]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      ← smul_add]
    rw [heq _ (hmaps hw), smul_zero]
  · have hb := (hfam.mono hεε₀ le_rfl).norm_apply_le hξ (hmapsε hw)
    rw [mem_ball_zero_iff]
    linarith [mem_ball_zero_iff.1 (hmapsε hw)]
  · refine (hcount.preimage (smul_right_injective ℂ hρ₂.ne')).mono fun w hw ↦ ?_
    exact ⟨hmapsε (ball_subset_ball ((one_lt_div hρ₂).2 hρ₂ε).le hw.1), hw.2⟩
  · -- A point of `Z` on the disc lies within `ρ₁` of `0` in the parameter of `u_ξ`.
    have hz := hT (ρ₂ • w) (by
      rw [norm_smul, Real.norm_of_nonneg hρ₂.le]
      nlinarith [mem_ball_zero_iff.1 hw]) hwZ
    rw [le_div_iff₀ hρ₂, mul_comm]
    rwa [norm_smul, Real.norm_of_nonneg hρ₂.le] at hz

/-- **Adapted affine coordinates at a point, with a set of finite Hausdorff measure.** Let
`J : E → (E →L[ℝ] E)`, on a finite-dimensional real normed space `E`, be of class `C^m` near `p`
with `J(x)² = -1` near `p`, and let `Z ⊆ E` have finite `d`-dimensional Hausdorff measure, `d ≥ 0`,
in the ball of radius `r > 0` about `p`. In a frame `Φ : ℂⁿ → E` as in
`ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg`, the structure `J'`
read through the affine chart `x ↦ p + Φ x` is of class `C^m` near `0`, standard at `0`, and squares
to `-1` near `0`, and the chart carries solutions of the Cauchy–Riemann equation for `J'` to
solutions for `J`. Moreover the chart maps some ball about `0` into the ball about `p`, and the
preimage of `Z` has finite `d`-dimensional Hausdorff measure in it. -/
theorem _root_.ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {J : E → E →L[ℝ] E} {p : E} {m : WithTop ℕ∞}
    (hJ : ContDiffAt ℝ m J p) (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) {Z : Set E} {r d : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d) (hZ : μH[d] (Z ∩ ball p r) ≠ ∞) :
    ∃ (n : ℕ) (Φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E)
      (J' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)),
      ContDiffAt ℝ m J' 0 ∧ (∀ v, J' 0 v = I • v) ∧ (∀ᶠ x in 𝓝 0, ∀ v, J' x (J' x v) = -v) ∧
      (∀ (u : ℂ → EuclideanSpace ℂ (Fin n)) (z : ℂ),
        fderiv ℝ (fun w ↦ p + Φ (u w)) z = (Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) ∘L
          fderiv ℝ u z ∧
        (fderiv ℝ u z 1 + J' (u z) (fderiv ℝ u z I) = 0 →
          fderiv ℝ (fun w ↦ p + Φ (u w)) z 1 +
            J (p + Φ (u z)) (fderiv ℝ (fun w ↦ p + Φ (u w)) z I) = 0)) ∧
      ∃ r' > 0, MapsTo (fun x ↦ p + Φ x) (ball 0 r') (ball p r) ∧
        μH[d] ((fun x ↦ p + Φ x) ⁻¹' Z ∩ ball 0 r') ≠ ∞ := by
  obtain ⟨n, Φ, J', hΦJ, hJ', hJ'0, htr⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg hJJ.self_of_nhds
  refine ⟨n, Φ, J', hJ', hJ'0, ?_, htr,
    Φ.exists_pos_mapsTo_ball_and_hausdorffMeasure_preimage_inter_ne_top hr hd hZ⟩
  have hA : Tendsto (fun x ↦ p + Φ x) (𝓝 0) (𝓝 p) := by
    have h : Continuous fun x ↦ p + Φ x := by fun_prop
    exact h.tendsto' 0 p (by simp)
  filter_upwards [hA.eventually hJJ] with x hx v
  exact Φ.injective (by rw [hΦJ, hΦJ, hx, map_neg])

/-- **A pseudoholomorphic disc through any point of a real chart.** Let `E` be a finite-dimensional
real normed space of dimension at least `4`, such as a chart of an almost complex four-manifold,
and let `J : E → (E →L[ℝ] E)` be of class `C²` near `p`, with `J(x)² = -1` near `p`. Let `Z ⊆ E`
have finite two-dimensional Hausdorff measure in the ball of radius `r > 0` about `p`. Then there
are `R > 1` and a map `u : ℂ → E`, `C¹` on the disc of radius `R`, with `u(0) = p` and nonzero
first jet `∂ₛu(0)`, solving `∂ₛu + J(u) ∂ₜu = 0` on that disc and mapping it into the ball of
radius `r` about `p`, together with `ρ < 1` such that every `z` in the unit disc with `u(z) ∈ Z`
has `‖z‖ ≤ ρ`, and there are only countably many such `z`. Unlike
`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem`, the structure need not
be standard at `p`: a real-linear frame `ℂⁿ → E` carrying `i` to `J(p)`
(`ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg`) reduces to that
case. -/
theorem exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 4 ≤ finrank ℝ E) {J : E → E →L[ℝ] E} {p : E}
    (hJ : ContDiffAt ℝ 2 J p) (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) {Z : Set E} {r : ℝ}
    (hr : 0 < r) (hZ : μH[2] (Z ∩ ball p r) ≠ ∞) :
    ∃ R > 1, ∃ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 R) ∧ u 0 = p ∧ fderiv ℝ u 0 1 ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      MapsTo u (ball 0 R) (ball p r) ∧ (ball 0 1 ∩ u ⁻¹' Z).Countable ∧
        ∃ ρ < 1, ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Z → ‖z‖ ≤ ρ := by
  -- A complex frame `Φ : ℂⁿ → E` with `J(p) Φ = Φ i`, and `J` read through `x ↦ p + Φ x`.
  obtain ⟨n, Φ, J', hJ', hJ'0, hJJ', htr, r', hr', hAball, hZ'⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top hJJ hr
      zero_le_two hZ
  have hF : 2 ≤ finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    have h := Φ.toLinearEquiv.finrank_eq
    rw [finrank_real_of_complex] at h
    omega
  obtain ⟨R, hR, u, huC, hu0, hu1, hCR, hmaps, hcount, ρ, hρ, hT⟩ :=
    exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem hF hJ' hJ'0 hJJ' hr' hZ'
  -- The disc `w ↦ p + Φ (u w)`, whose derivative is `Φ` applied to that of `u`.
  refine ⟨R, hR, fun w ↦ p + Φ (u w), contDiffOn_const.add (Φ.contDiff.comp_contDiffOn huC),
    by simp [hu0], ?_, fun z hz ↦ (htr u z).2 (hCR z hz), fun z hz ↦ hAball (hmaps hz), hcount, ρ,
    hρ, hT⟩
  rw [(htr u 0).1, ContinuousLinearMap.comp_apply]
  exact fun h ↦ hu1 (Φ.injective (by simpa using h))

end TauCeti
