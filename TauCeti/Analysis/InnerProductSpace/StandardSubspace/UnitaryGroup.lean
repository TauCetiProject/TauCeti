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

open ClosedSubmodule TauCeti.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- The spectral group of the projection average commutes with the halved modulus
for every closed real subspace. -/
public theorem ClosedSubmodule.apply_inv_two_smul_projectionSubModulus_of_hasBorelPhase
    (K : ClosedSubmodule ℝ H) [IsStarNormal K.toSubmodule.starProjection.complexLinearPart]
    (h : K.toSubmodule.starProjection.complexLinearPart.HasBorelPhase U) (t : ℝ) (x : H) :
    U t (((2 : ℝ)⁻¹ • K.projectionSubModulus) x) =
      ((2 : ℝ)⁻¹ • K.projectionSubModulus) (U t x) :=
  h.apply_of_sq_eq_mul_one_sub (smul_nonneg (by positivity) K.projectionSubModulus_nonneg)
    K.inv_two_smul_projectionSubModulus_sq t x

namespace StandardSubspace

/-- The spectral group of the projection average has a bounded strip extension
with the halved modulus as midline operator. -/
public theorem hasRegularizedStripExtension_of_hasBorelPhase (S : StandardSubspace H)
    [IsStarNormal S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart]
    (h : S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart.HasBorelPhase U) :
    HasRegularizedStripExtension U S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
      ((2 : ℝ)⁻¹ • S.toClosedSubmodule.projectionSubModulus) := by
  have hp := S.toClosedSubmodule.projectionSum_nonneg.isSelfAdjoint
  rw [projectionSum_def, IsSelfAdjoint.smul_iff (IsSelfAdjoint.ofNat 2)
    (isUnit_iff_ne_zero.mpr two_ne_zero)] at hp
  exact h.hasRegularizedStripExtension hp
    (smul_nonneg (by positivity) S.toClosedSubmodule.projectionSubModulus_nonneg)
    S.toClosedSubmodule.inv_two_smul_projectionSubModulus_sq
    S.denseRange_inv_two_smul_projectionSubModulus

end StandardSubspace
