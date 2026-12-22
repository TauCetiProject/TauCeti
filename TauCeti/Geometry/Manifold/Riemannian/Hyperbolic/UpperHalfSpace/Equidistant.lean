/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.WeightedEquidistant

/-!
# Equidistant sets in the upper half-space are null

Let `p` and `q` be points of the upper half-space model `UpperHalfSpace E` of hyperbolic space,
for a real inner product space `E`, with heights `s` and `t`. By the closed formula
`cosh (dist p x) = 1 + ‖p - x‖² / (2 s height x)` (`TauCeti.UpperHalfSpace.cosh_dist`), where
`‖·‖` is the Euclidean product norm of `WithLp 2 (E × ℝ)`, a point `x` is at equal hyperbolic
distance from `p` and `q` exactly when `t * ‖x - p‖² = s * ‖x - q‖²` in `WithLp 2 (E × ℝ)`
(`TauCeti.UpperHalfSpace.dist_eq_dist_iff_height_mul_dist_sq_eq`). For `p ≠ q` this set is the
intersection of a vertical hyperplane with the upper half-space if `s = t`, and it is contained in
a sphere centred at height zero if `s ≠ t`.

If `E` is finite-dimensional and `p ≠ q`, this set is null for Lebesgue measure on
`WithLp 2 (E × ℝ)` (`MeasureTheory.Measure.addHaar_setOfPred_mul_dist_sq_eq_mul_dist_sq`). The
hyperbolic volume is absolutely continuous with respect to Lebesgue measure
(`TauCeti.UpperHalfSpace.volume_preimage_coe_null`), so the set is null for the hyperbolic
volume too. This is the counterpart in every dimension of
`UpperHalfPlane.volume_setOf_dist_eq_dist`.

## Main statements

* `TauCeti.UpperHalfSpace.volume_setOfPred_dist_eq_dist`: for `p ≠ q`, the points equidistant
  from `p` and `q` form a null set.

## References

* Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, for fundamental polyhedra and
  Dirichlet domains.
-/

public section

open MeasureTheory Set

namespace TauCeti.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)

variable [FiniteDimensional ℝ E]

/-- **Equidistant sets are null.** For distinct points `p` and `q` of the upper half-space model
of hyperbolic space, the points equidistant from `p` and `q` form a set of hyperbolic volume
zero. It lies in a vertical hyperplane or in a sphere centred at height zero. -/
theorem volume_setOfPred_dist_eq_dist {p q : UpperHalfSpace E} (hpq : p ≠ q) :
    volume {x : UpperHalfSpace E | dist x p = dist x q} = 0 := by
  borelize E
  have h : {x : UpperHalfSpace E | dist x p = dist x q} =
      coe ⁻¹' {y : P | height q * dist y p ^ 2 = height p * dist y q ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact dist_eq_dist_iff_height_mul_dist_sq_eq x
  rw [h]
  exact volume_preimage_coe_null (Measure.addHaar_setOfPred_mul_dist_sq_eq_mul_dist_sq volume
    (Or.inr ⟨(height_pos p).ne', coe_injective.ne hpq⟩))

end TauCeti.UpperHalfSpace
