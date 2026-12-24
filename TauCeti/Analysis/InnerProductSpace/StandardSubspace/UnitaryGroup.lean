/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Projection

/-!
# Modular time for a standard real subspace

For the real projections `p` onto `K` and `q` onto `iK`, write `P = (p + q) / 2`
and `V = |p - q| / 2`. The phase `((1 - s) / s)^(it)` on the open spectral interval
determines a unitary group. The strip extension of `U t (P x)` gives the three
values used in the weighted integral formula for modular orbits. The values of
the phase at `0` and `1` can be chosen arbitrarily because `P (1 - P)` has dense range.

See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.
-/

namespace StandardSubspace

open ClosedSubmodule TauCeti.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The average of the projections onto `K` and `iK` determines a strongly continuous
unitary group. Any bounded Borel extension of the phase across the endpoints
produces this same group. It fixes the half-eigenspace of `P` pointwise.
The orbit of `P x` extends to the strip with values `U t (V x)` on the midline
and `U t (x - P x)` on the lower boundary. -/
public theorem exists_modularUnitaryGroup (S : StandardSubspace H) :
    let K := S.toClosedSubmodule
    let p := K.toSubmodule.starProjection
    let q := K.mulI.toSubmodule.starProjection
    ∃ (P V : H →L[ℂ] H) (U : ℝ → H ≃ₗᵢ[ℂ] H),
      (∀ x, P x = (2 : ℝ)⁻¹ • (p x + q x)) ∧
      (∀ x, V x = (2 : ℝ)⁻¹ • (p - q).modulus x) ∧
      (∀ x, U 0 x = x) ∧ (∀ s t x, U (s + t) x = U s (U t x)) ∧
      (∀ x, Continuous fun t => U t x) ∧ HasRegularizedStripExtension U P V ∧
      (∀ x, P x = x - P x → ∀ t, U t x = x) ∧
      ∃ hP : IsSelfAdjoint P, ∀ t (f : TauCeti.BoundedBorelFunction (spectrum ℂ P)),
        (∀ z : spectrum ℂ P, (z : ℂ) ≠ 0 → (z : ℂ) ≠ 1 → f z = P.borelPhase t z) →
        let : IsStarNormal P := hP.isStarNormal
        (U t).toContinuousLinearEquiv.toContinuousLinearMap = P.borelCalculus f := by
  intro K p q
  let R := K.projectionSum
  let T := K.projectionSubModulus
  let P := (2 : ℝ)⁻¹ • R
  let V := (2 : ℝ)⁻¹ • T
  obtain ⟨hP, hV, vsq, vd, hdense⟩ := S.projectionSubModulus_normalizedPair
  obtain ⟨U, zero, add, cont, reg, _, _, fixed, mult⟩ :=
    P.exists_unitaryGroup_of_denseRange V hP hV vsq vd
  refine ⟨P, V, U, fun x => congrArg ((2 : ℝ)⁻¹ • ·) (K.projectionSum_apply x),
    fun x => congrArg ((2 : ℝ)⁻¹ • ·) (K.projectionSubModulus_apply x),
    zero, add, cont, reg, fixed, hP, ?_⟩
  intro t f hf
  let := hP.isStarNormal
  exact P.eq_borelCalculus_of_regularized hdense _ t (mult t) f hf

end StandardSubspace
