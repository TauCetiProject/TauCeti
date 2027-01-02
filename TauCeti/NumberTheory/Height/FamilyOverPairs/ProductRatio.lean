/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic

/-!
# Heights from a scaled product identity

In the cost of one theta lift, a Gram determinant times a compression determinant is a fixed
nonzero constant times a power of a scalar ratio. Dividing the product identity for the
reference twist by that for each local twist expresses the Gram determinant ratio in terms of
the compression determinant ratio and a power of the inverse scalar ratio.

The cancellation step is adapted from `New.Data.liftDeterminant_one_div_eq` and its use in
`New.Data.heightLe_liftDeterminant_ratio` in the [RH formalization][rh].

[rh]: https://github.com/leanprover-community/riemann-hypothesis/blob/88160911b051d5cbaf3141fa25b3d0840f200ec8/src/New/OneLift/LiftVolumeHeight.lean
-/

public section

namespace TauCeti.PrimePadicIso

/-- If the product `u ι * v ι` is the reference product `u₀ * v₀` rescaled by `ρ ι ^ d`,
the height of `u₀ / u ι` is bounded by the height of the forward ratio `v ι / v₀` plus
`d` times the height of the inverse scalar `(ρ ι)⁻¹`. -/
theorem HeightLe.div_of_mul_eq_mul_pow
    {u v ρ : PrimePadicIso → ℂ} {u₀ v₀ : ℂ} {d : ℕ} {A B : ℝ}
    (h₀ : u₀ * v₀ ≠ 0) (hρ : ∀ ι, ρ ι ^ d ≠ 0)
    (hfactor : ∀ ι, u ι * v ι = (u₀ * v₀) * ρ ι ^ d)
    (hv : HeightLe (fun ι ↦ v ι / v₀) A)
    (hscale : HeightLe (fun ι ↦ (ρ ι)⁻¹) B) :
    HeightLe (fun ι ↦ u₀ / u ι) (A + d * B) := by
  have hv₀ : v₀ ≠ 0 := right_ne_zero_of_mul h₀
  refine (hv.mul (hscale.pow d)).mono le_rfl fun ι ↦ ?_
  have hu : u ι ≠ 0 := left_ne_zero_of_mul ((hfactor ι).trans_ne (mul_ne_zero h₀ (hρ ι)))
  have hratio : u₀ / u ι = v ι / v₀ * (ρ ι)⁻¹ ^ d := by
    rw [inv_pow, ← div_eq_mul_inv, div_div]
    apply (div_eq_div_iff hu (mul_ne_zero hv₀ (hρ ι))).2
    rw [← mul_assoc, ← hfactor ι]
    exact mul_comm _ _
  rw [Pi.mul_apply, Pi.pow_apply, hratio]

end TauCeti.PrimePadicIso
