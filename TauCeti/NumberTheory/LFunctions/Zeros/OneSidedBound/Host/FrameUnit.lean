/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# An integral idele of conjugate norm `-1` in the host field

The host field `P.hostField s` contains primitive fourth and seventh roots of unity, so `-1` is the
conjugate norm `conj ν · ν` of a unit `ν` of the integral finite adeles
(`IsCMField.exists_star_mul_self_eq_neg_one`). `Parameters.frameUnit` fixes one such `ν`; it gives
the finite frames on the negative coordinates of the descent spaces and of the spaces of the theta
chain.

## Main definitions

* `TauCeti.OneSidedBound.Parameters.frameUnit`: the integral idele `ν`.

## Main results

* `TauCeti.OneSidedBound.Parameters.exists_integralIdele_star_mul_self_eq_neg_one`: such a `ν`
  exists.
* `TauCeti.OneSidedBound.Parameters.star_frameUnit_mul_self`: `conj ν · ν = -1`.
-/

public noncomputable section

open IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The host contains fourth and seventh roots of unity of exact order, so that `-1`
is the conjugate norm of an integral finite idele. -/
theorem exists_integralIdele_star_mul_self_eq_neg_one :
    ∃ ν : (integralAdeles (𝓞 (P.hostField s)) (P.hostField s))ˣ, star ν * ν = -1 := by
  obtain ⟨_, h₄⟩ := P.exists_isPrimitiveRoot_hostField s
    ((by norm_num : 4 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  obtain ⟨_, h₇⟩ := P.exists_isPrimitiveRoot_hostField s
    ((by norm_num : 7 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  exact exists_star_mul_self_eq_neg_one h₄ h₇

/-- A single integral finite idele of conjugate norm `-1`, used for all negative coordinates of the
descent spaces and of the spaces of the theta chain. -/
def frameUnit : (integralAdeles (𝓞 (P.hostField s)) (P.hostField s))ˣ :=
  (P.exists_integralIdele_star_mul_self_eq_neg_one s).choose

/-- `conj ν * ν = -1` for `ν = P.frameUnit s`. -/
theorem star_frameUnit_mul_self :
    star (P.frameUnit s) * P.frameUnit s = -1 := by
  rw [frameUnit]
  exact (P.exists_integralIdele_star_mul_self_eq_neg_one s).choose_spec

end TauCeti.OneSidedBound.Parameters
