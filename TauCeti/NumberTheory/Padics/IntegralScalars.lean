/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# Integral scalars of `p`-adic places

For a ring homomorphism `j : A →+* K` into a seminormed ultrametric `ℚ_[p]`-algebra with
`‖(1 : K)‖ = 1`, the prime `p` has norm strictly less than `1` in `K`, so `(p : A)` cannot be
a unit in the integral scalar subring `j.integralScalarSubring`.

## Main results

* `RingHom.not_isUnit_natCast_integralScalarSubring`: `(p : j.integralScalarSubring)` is not a
  unit.
-/

public section

namespace RingHom

/-- In the integral scalar subring of a ring homomorphism `j : A →+* K` into a seminormed
ultrametric `ℚ_[p]`-algebra with `‖(1 : K)‖ = 1`, the prime `p` is not a unit. -/
theorem not_isUnit_natCast_integralScalarSubring {A K : Type*} [Ring A]
    [SeminormedRing K] [NormOneClass K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (j : A →+* K) :
    ¬ IsUnit (p : j.integralScalarSubring) := by
  rintro ⟨u, hu⟩
  have h1 : (p : K) * j (u.inv : A) = 1 := by
    have h := congrArg (fun x : j.integralScalarSubring ↦ j (x : A)) u.val_inv
    simp only [Subring.coe_mul, map_mul, hu, Subring.coe_natCast, map_natCast,
      Subring.coe_one, map_one] at h
    exact h
  have hle : (1 : ℝ) ≤ ‖(p : K)‖ * ‖j (u.inv : A)‖ := by
    rw [← norm_one (α := K), ← h1]
    exact norm_mul_le _ _
  have hu_le : ‖j (u.inv : A)‖ ≤ 1 := RingHom.mem_integralScalarSubring.mp u.inv.property
  have hp_lt : ‖(p : K)‖ < 1 := TauCeti.norm_natCast_p_lt_one (K := K) (p := p)
  have hmul : ‖(p : K)‖ * ‖j (u.inv : A)‖ ≤ ‖(p : K)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hu_le
  linarith

end RingHom
