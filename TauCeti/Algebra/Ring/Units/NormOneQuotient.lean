/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Explicit norm-one quotient for a ring homomorphism

Let `σ : R →+* R` be a ring homomorphism of a semiring `R`, and let `u : Rˣ` be a unit with
`σ u * u = 1`. For a unit `w : Rˣ` with value `1 + u`, the quotient `w / σ w` equals `u`.

## Main results

* `TauCeti.div_map_eq_of_map_mul_eq_one`: the quotient of `w` by its image under `σ` is `u`.

## References

* YZ19, appendix A.3.3, p. 524, as cited by the roadmap item for local Hilbert 90 with root
  normalization.
-/

public section

namespace TauCeti

/-- For a ring homomorphism `σ`, a unit `u` with `σ u * u = 1`, and a unit `w` with value
`1 + u`, the quotient `w / σ w` equals `u`. -/
theorem div_map_eq_of_map_mul_eq_one {R : Type*} [Semiring R] (u : Rˣ) (σ : R →+* R)
    (hu : σ (u : R) * (u : R) = 1) (w : Rˣ) (hw : (w : R) = 1 + (u : R)) :
    w / Units.map σ.toMonoidHom w = u := by
  have hσ : σ (u : R) = ((u⁻¹ : Rˣ) : R) := by
    calc σ (u : R)
        = σ (u : R) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by rw [Units.mul_inv, mul_one]
      _ = (σ (u : R) * (u : R)) * ((u⁻¹ : Rˣ) : R) := by rw [mul_assoc]
      _ = ((u⁻¹ : Rˣ) : R) := by rw [hu, one_mul]
  have hu' : (u : R) * σ (u : R) = 1 := by rw [hσ, Units.mul_inv]
  -- The coercion of `σ.toMonoidHom` agrees with `σ` by definition.
  have hval : ((Units.map σ.toMonoidHom w : Rˣ) : R) = σ (1 + (u : R)) :=
    (Units.coe_map σ.toMonoidHom w).trans (congrArg σ.toMonoidHom hw)
  refine (div_eq_iff_eq_mul).2 (Units.ext ?_)
  rw [Units.val_mul, hval, hw, map_add, map_one, mul_add, mul_one, hu', add_comm]

end TauCeti
