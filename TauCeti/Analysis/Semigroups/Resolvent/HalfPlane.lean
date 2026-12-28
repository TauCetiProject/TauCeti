/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A half-plane resolvent estimate for contraction orbits

For a curve `u` with `‖u t‖ ≤ ‖u 0‖` for `t ≥ 0`, we bound `‖z • u 0 + u' 0‖` from below
using the right derivative at zero. This yields dissipativity for real contraction semigroups
and the left half-plane estimate used in the complex sector bound.
-/

public section

open Filter Set

namespace TauCeti.Semigroups

/-- **Left half-plane bound.** A curve starting at `x` with right derivative `-y` and staying
in the closed ball of radius `‖x‖` about zero satisfies `-Re z * ‖x‖ ≤ ‖z x - y‖`. For an orbit
of a contraction semigroup with `y = A x` this gives the resolvent bound `1 / |Re z|` when
`Re z < 0`. -/
theorem neg_re_mul_norm_le_norm_smul_sub {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {x y : F} {u : ℝ → F}
    (hu : ∀ t, 0 ≤ t → ‖u t‖ ≤ ‖x‖)
    (hu0 : u 0 = x) (hd : HasDerivWithinAt u (-y) (Ici 0) 0) (z : 𝕜) :
    -RCLike.re z * ‖x‖ ≤ ‖z • x - y‖ := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hd.Ioi_of_Ici
  rw [sub_eq_add_neg]
  refine ge_of_tendsto (hlim.const_add (z • x)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  -- Compare the curve to the line (1 - t z) x before passing to the right derivative.
  have heq : t • (z • x + slope u 0 t) = u t - (1 - t * z) • x := by
    have hs : t • slope u 0 t = u t - x := by simpa [hu0] using sub_smul_slope u 0 t
    rw [smul_add, hs, sub_smul, one_smul, ← RCLike.real_smul_eq_coe_mul, smul_assoc]
    abel
  have h := norm_sub_norm_le ((1 - t * z) • x) (u t)
  rw [norm_sub_rev, ← heq, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at h
  have hre := mul_le_mul_of_nonneg_right (RCLike.re_le_norm (1 - t * z)) (norm_nonneg x)
  rw [map_sub, RCLike.one_re, RCLike.re_ofReal_mul] at hre
  apply le_of_mul_le_mul_left _ ht'
  linarith [hu t ht'.le]

end TauCeti.Semigroups
