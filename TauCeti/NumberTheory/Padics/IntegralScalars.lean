/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Ring.UnitBall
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
    ¬ IsUnit (p : j.integralScalarSubring) := fun hp ↦ by
  have h1 := TauCeti.norm_map_eq_one_of_isUnit (φ := j.comp j.integralScalarSubring.subtype)
    (fun x ↦ j.mem_integralScalarSubring.mp x.property) hp
  rw [map_natCast] at h1
  exact (TauCeti.norm_natCast_p_lt_one (K := K) (p := p)).ne h1

end RingHom
