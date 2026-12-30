/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Operator norms from bounds on a ball

A real continuous linear map `f` bounded by `A` on a closed ball `closedBall d ρ`, about any
centre `d`, has operator norm at most `2 A / ρ`, since every vector of norm `ρ` is the difference
of two points of the ball (`ContinuousLinearMap.opNorm_le_of_forall_mem_closedBall_norm_apply_le`).

A symmetric real continuous bilinear map `B` whose quadratic map `w ↦ B w w` is bounded by `A` on
such a ball has norm at most `4 A / ρ²`
(`ContinuousLinearMap.opNorm_le_of_forall_mem_closedBall_norm_apply_self_le`). The quadratic map is
first bounded by `2 A` on the ball of radius `ρ` about `0`, through
`B z z = (B (d + z) (d + z) + B (d - z) (d - z)) / 2 - B d d`, and then `B` is bounded on pairs of
vectors by the polarization identity `4 B v w = B (v + w) (v + w) - B (v - w) (v - w)`.

Conversely, `f` sends the closed ball of radius `δ / (‖f‖ + 1)` about `0` into that of radius `δ`
(`ContinuousLinearMap.norm_apply_le_of_norm_le_div`).

These bounds turn estimates of first and second derivatives in the directions of a cone, which is
all that is available at a boundary point of a domain, into estimates of the full derivatives.

An affine map `x ↦ f x + b` carrying an open ball of radius `r > 0` into a bounded set `s` has
linear part of operator norm at most `diam s / (2 r)`
(`ContinuousLinearMap.opNorm_le_diam_div_of_mapsTo_ball`): for a unit vector `v`, the images of
the two antipodal points `y ± r v` of the closed ball lie in the closure of `s` and differ by
`2 r f v`. Applied to the inverse, if the affine equivalence `F x = B x + b` and a set `s`
containing an open ball of radius `r > 0` have a bounded preimage `F ⁻¹' s`, then
`‖B⁻¹‖ ≤ diam (F ⁻¹' s) / (2 r)` (`ContinuousLinearEquiv.opNorm_symm_le_diam_preimage_div`).
These are Ciarlet's bounds on the linear part of an affine map between two domains in terms of
their diameters and of the radii of balls they contain, which control how Sobolev seminorms
scale under the map.

## References

* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM, 2002, Theorem 3.1.3.
-/

public section

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A real continuous linear map bounded by `A` on a closed ball of radius `ρ > 0`, about any
centre, has operator norm at most `2 A / ρ`: every vector of norm `ρ` is the difference of two
points of the ball. -/
theorem opNorm_le_of_forall_mem_closedBall_norm_apply_le {f : E →L[ℝ] F} {d : E} {ρ A : ℝ}
    (hρ : 0 < ρ) (hf : ∀ w ∈ Metric.closedBall d ρ, ‖f w‖ ≤ A) : ‖f‖ ≤ 2 * A / ρ := by
  have hd := hf d (Metric.mem_closedBall_self hρ.le)
  have hA : 0 ≤ A := (norm_nonneg _).trans hd
  refine opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hmem : d + ρ • v ∈ Metric.closedBall d ρ := by
    simp [norm_smul, hv, abs_of_pos hρ]
  have h : ρ * ‖f v‖ ≤ 2 * A := by
    calc ρ * ‖f v‖ = ‖f (d + ρ • v) - f d‖ := by
          rw [map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hρ.le]
      _ ≤ ‖f (d + ρ • v)‖ + ‖f d‖ := norm_sub_le _ _
      _ ≤ 2 * A := by linarith [hf _ hmem]
  rw [le_div_iff₀ hρ]
  linarith

/-- **Polarization bound.** A symmetric real continuous bilinear map `B` whose quadratic map
`w ↦ B w w` is bounded by `A` on a closed ball of radius `ρ > 0`, about any centre `d`, has norm at
most `4 A / ρ²`. -/
theorem opNorm_le_of_forall_mem_closedBall_norm_apply_self_le {B : E →L[ℝ] E →L[ℝ] F}
    (hB : ∀ v w, B v w = B w v) {d : E} {ρ A : ℝ} (hρ : 0 < ρ)
    (hf : ∀ w ∈ Metric.closedBall d ρ, ‖B w w‖ ≤ A) : ‖B‖ ≤ 4 * A / ρ ^ 2 := by
  have hd := hf d (Metric.mem_closedBall_self hρ.le)
  have hA : 0 ≤ A := (norm_nonneg _).trans hd
  -- The quadratic map is bounded by `2 A` on the ball of radius `ρ` about `0`.
  have h0 : ∀ z : E, ‖z‖ ≤ ρ → ‖B z z‖ ≤ 2 * A := fun z hz => by
    have hp : d + z ∈ Metric.closedBall d ρ := by simpa using hz
    have hm : d - z ∈ Metric.closedBall d ρ := by simpa using hz
    have heq : B z z = (2 : ℝ)⁻¹ • (B (d + z) (d + z) + B (d - z) (d - z)) - B d d := by
      simp only [map_add, map_sub, add_apply, sub_apply]
      module
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (B (d + z) (d + z)) (B (d - z) (d - z)), hf _ hp, hf _ hm]
  -- Polarization bounds `B` on pairs of vectors of norm `c = ρ / 2`.
  refine opNorm_le_of_unit_norm (by positivity) fun v hv => opNorm_le_of_unit_norm
    (by positivity) fun w hw => ?_
  set c : ℝ := ρ / 2 with hcdef
  have hc : 0 < c := half_pos hρ
  have hpol : B (c • v) (c • w) = (4 : ℝ)⁻¹ •
      (B (c • v + c • w) (c • v + c • w) - B (c • v - c • w) (c • v - c • w)) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hB (c • w) (c • v)]
    module
  have hle : ∀ z : E, ‖z‖ ≤ ‖c • v‖ + ‖c • w‖ → ‖z‖ ≤ ρ := fun z hz => by
    rw [norm_smul, norm_smul, hv, hw, Real.norm_of_nonneg hc.le] at hz
    linarith
  have hb : c * c * ‖B v w‖ ≤ A := by
    have := congrArg norm hpol
    simp only [map_smul, smul_apply, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)] at this
    have h1 := h0 _ (hle _ (norm_add_le _ _))
    have h2 := h0 _ (hle _ (norm_sub_le _ _))
    have h3 := norm_sub_le (B (c • v + c • w) (c • v + c • w)) (B (c • v - c • w) (c • v - c • w))
    nlinarith
  have hcc : c * c = ρ ^ 2 / 4 := by rw [hcdef]; ring
  rw [hcc] at hb
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Ciarlet's bound on the linear part of an affine map.** If the affine map `x ↦ f x + b`
carries an open ball of radius `r > 0` into a bounded set `s`, then `‖f‖ ≤ diam s / (2 r)`. -/
theorem opNorm_le_diam_div_of_mapsTo_ball {f : E →L[ℝ] F} {b : F} {s : Set F} {y : E} {r : ℝ}
    (hr : 0 < r) (hs : Bornology.IsBounded s)
    (h : Set.MapsTo (fun x ↦ f x + b) (Metric.ball y r) s) :
    ‖f‖ ≤ Metric.diam s / (2 * r) := by
  -- By continuity the closed ball is carried into the closure of `s`, of the same diameter.
  have hcl : Set.MapsTo (fun x ↦ f x + b) (Metric.closedBall y r) (closure s) := by
    rw [← closure_ball y hr.ne']
    exact h.closure (by fun_prop)
  refine opNorm_le_of_unit_norm (div_nonneg Metric.diam_nonneg (by positivity)) fun v hv ↦ ?_
  have hp : y + r • v ∈ Metric.closedBall y r := by simp [norm_smul, hv, abs_of_pos hr]
  have hm : y - r • v ∈ Metric.closedBall y r := by simp [norm_smul, hv, abs_of_pos hr]
  have hd := Metric.dist_le_diam_of_mem hs.closure (hcl hp) (hcl hm)
  rw [Metric.diam_closure] at hd
  have hsub : (f (y + r • v) + b) - (f (y - r • v) + b) = (2 * r) • f v := by
    simp only [map_add, map_sub, map_smul]
    module
  rw [le_div_iff₀ (by positivity)]
  calc ‖f v‖ * (2 * r) = dist (f (y + r • v) + b) (f (y - r • v) + b) := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    _ ≤ Metric.diam s := hd

/-- A continuous linear map `f` sends the closed ball of radius `δ / (‖f‖ + 1)` about `0` into the
closed ball of radius `δ`. The denominator `‖f‖ + 1` is positive, unlike `‖f‖`, so this radius is
positive for every `δ > 0`. -/
theorem norm_apply_le_of_norm_le_div {𝕜 𝕜₂ E' F' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F']
    [NormedSpace 𝕜 E'] [NormedSpace 𝕜₂ F'] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]
    (f : E' →SL[σ₁₂] F') {x : E'} {δ : ℝ} (hx : ‖x‖ ≤ δ / (‖f‖ + 1)) : ‖f x‖ ≤ δ :=
  calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ (‖f‖ + 1) * (δ / (‖f‖ + 1)) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hx (norm_nonneg x) (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Ciarlet's bound on the inverse of the linear part of an affine equivalence.** If a set `s`
contains an open ball of radius `r > 0` and its preimage under the affine equivalence
`x ↦ B x + b` is bounded, then `‖B⁻¹‖ ≤ diam ((fun x ↦ B x + b) ⁻¹' s) / (2 r)`. -/
theorem opNorm_symm_le_diam_preimage_div {B : E ≃L[ℝ] F} {b : F} {s : Set F} {z : F} {r : ℝ}
    (hr : 0 < r) (hs : Bornology.IsBounded ((fun x ↦ B x + b) ⁻¹' s))
    (h : Metric.ball z r ⊆ s) :
    ‖(B.symm : F →L[ℝ] E)‖ ≤ Metric.diam ((fun x ↦ B x + b) ⁻¹' s) / (2 * r) :=
  ContinuousLinearMap.opNorm_le_diam_div_of_mapsTo_ball (b := -B.symm b) hr hs fun x hx ↦ by
    simpa using h hx

end ContinuousLinearEquiv
