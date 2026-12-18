/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Perron.Barrier
public import TauCeti.Analysis.SpecialFunctions.Complex.Log.Reciprocal
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# The logarithmic barrier at the end of a slit in the plane

In the plane a single boundary point is too small to be seen by harmonic functions: an isolated
boundary point is irregular (`TauCeti.not_isBarrier_of_mem_nhdsNE`). A segment is not. This file
gives an explicit barrier at a point `ξ` that is an endpoint of a slit outside a set in the plane
(`TauCeti.isBarrier_neg_inv_log_re`). No exterior cone need touch `ξ`: on the disc slit along a
radius, the slit has empty interior, and the exterior cone condition
(`TauCeti.exists_isBarrier_of_exterior_cone`) fails at every point of the slit inside the disc.
That every point of a nondegenerate continuum outside an open set, and in particular every point
of a segment, admits a barrier is `TauCeti.exists_isBarrier_of_isPreconnected` in
`TauCeti.Analysis.PDE.Perron.Continuum`.

## The barrier

Let `L` be a linear isometry of a two-dimensional real inner product space `E` onto `ℂ`, and put
`z = L (x - ξ)`. On a set whose image under `x ↦ L (x - ξ)` lies in the slit plane, where the
principal logarithm is holomorphic, the barrier is

`w x = -Re (1 / log z) = -log ‖z‖ / ((log ‖z‖)² + (arg z)²)`.

It is a barrier relative to any set inside a ball of radius less than `1` about `ξ` whose image
under `x ↦ L (x - ξ)` lies in the slit plane (`TauCeti.isBarrier_neg_inv_log_re`). It is harmonic
there, being the real part of the holomorphic function `-1 / log z`. It is positive on the
punctured disc `0 < ‖z‖ < 1`, and it is continuous on the whole closure of the set, including the
points of the slit, because it depends on the argument only through `(arg z)²`, which does not jump
across the negative real axis, and it tends to `0` at `ξ`, where `log ‖z‖ → -∞`.

## Main declarations

* `TauCeti.isBarrier_neg_inv_log_re`: the logarithmic barrier relative to a set inside a ball of
  radius less than `1` about `ξ` that misses the slit.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8 (barriers and regular boundary points).
* T. Ransford, *Potential Theory in the Complex Plane*, London Mathematical Society Student
  Texts 28, Cambridge University Press, 1995, Section 4.2 (barriers built from `1 / log`, and
  regularity at points of nondegenerate components of the complement).
-/

public section

namespace TauCeti

open InnerProductSpace Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {ξ : E}

/-- **The logarithmic barrier at the end of a slit.** Let `L` be a linear isometry of `E` onto
`ℂ`, and let `Ω` lie in a ball of radius `r < 1` about `ξ`, with `L (x - ξ)` in the slit plane for
every `x ∈ Ω`. Then `x ↦ -Re (1 / log (L (x - ξ)))` is a barrier at `ξ` relative to `Ω`. Points of
`closure Ω` on the slit are allowed. -/
theorem isBarrier_neg_inv_log_re (L : E ≃ₗᵢ[ℝ] ℂ) {r : ℝ} (hr : r < 1) (hΩ : Ω ⊆ ball ξ r)
    (hslit : ∀ x ∈ Ω, L (x - ξ) ∈ Complex.slitPlane) :
    IsBarrier Ω ξ fun x ↦ -(Complex.log (L (x - ξ)))⁻¹.re := by
  -- On `closure Ω`, `‖L (x - ξ)‖ = dist x ξ ≤ r < 1`.
  have hcl : ∀ x ∈ closure Ω, ‖L (x - ξ)‖ < 1 := fun x hx ↦ by
    rw [L.norm_map, ← dist_eq_norm]
    exact (mem_closedBall.1 (closure_ball_subset_closedBall (closure_mono hΩ hx))).trans_lt hr
  have hne : ∀ x ∈ closure Ω, L (x - ξ) ≠ 1 := fun x hx h ↦ by simpa [h] using hcl x hx
  refine ⟨?_, fun x hx ↦ ?_, by simp, fun x hx hxξ ↦ ?_⟩
  · have hneg : (-fun x ↦ -(Complex.log (L (x - ξ)))⁻¹.re) =
        fun x ↦ (Complex.log (L (x - ξ)))⁻¹.re := by
      ext x
      simp
    rw [hneg]
    refine HarmonicOnNhd.subharmonicOn fun x hx ↦ ?_
    exact harmonicAt_comp_sub_right_iff.2 <| (harmonicAt_comp_linearIsometryEquiv_right_iff L).2 <|
      Complex.harmonicAt_inv_log_re (hslit x hx) (hne x (subset_closure hx))
  · exact ((Complex.continuousAt_inv_log_re (hne x hx)).comp (f := fun y ↦ L (y - ξ))
      (by fun_prop)).neg.continuousWithinAt
  · have hz : L (x - ξ) ≠ 0 := L.map_ne_zero_iff.2 (sub_ne_zero.2 hxξ)
    exact neg_pos.2 (Complex.inv_log_re_neg hz (hcl x hx))

end TauCeti
