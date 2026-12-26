/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.GNS
import TauCeti.Analysis.InnerProductSpace.Contraction.Basic

/-!
# GNS error estimates for completely positive retractions

Let `E` be a subunital completely positive map decreasing the given positive functionals.
Wherever its GNS contraction preserves the norm, a small displacement after applying `E`
controls the original displacement on the ball of that radius. In particular, for a
trace-preserving conditional expectation this recovers an estimate on the larger algebra
from a bound for the compression. This is the quantitative step in passing rigidity to
a larger ambient algebra.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A GNS contraction preserves distances up to a square-root bound from a point `x`
where it preserves the norm, for points no farther from the origin than `x`. -/
theorem dist_toGNS_sq_le_of_norm_eq (E : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hE : E 1 ≤ 1) (hfg : ∀ a, 0 ≤ a → g (E a) ≤ f a) {x y : A}
    (hx : ‖g.toGNS (E x)‖ = ‖f.toGNS x‖) (hy : ‖f.toGNS y‖ ≤ ‖f.toGNS x‖) :
    dist (f.toGNS y) (f.toGNS x) ^ 2 ≤
      2 * ‖f.toGNS x‖ * dist (g.toGNS (E y)) (g.toGNS (E x)) := by
  have hnorm : ‖E.gnsMap f g (f.toGNS x)‖ = ‖f.toGNS x‖ := by
    rw [E.gnsMap_apply_toGNS f g hE hfg, hx]
  have h := ContinuousLinearMap.re_inner_le_norm_mul_norm_apply
    (E.norm_gnsMap_le_one f g hE hfg) hnorm (f.toGNS x - f.toGNS y)
  simp only [inner_sub_left, map_sub, inner_self_eq_norm_sq, E.gnsMap_apply_toGNS f g hE hfg] at h
  rw [dist_eq_norm, @norm_sub_sq ℂ, dist_comm, dist_eq_norm]
  linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy]

end CompletelyPositiveMap
