/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.StripExtension
public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Data

/-!
# Strip extension of the modular group of a standard real subspace

For the real projections `p` onto `K` and `q` onto `iK`, write `P = (p + q) / 2`
and `V = |p - q| / 2`. The modular orbit of `P x` extends to the strip
`-1 ≤ im z ≤ 0`. The two boundary values and the midline value enter the
weighted integral formula for modular orbits.

See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.
-/

open ClosedSubmodule TauCeti.Modular

namespace StandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The modular group has a bounded strip extension with the projection average
as upper boundary operator and the halved modulus as midline operator. -/
public theorem hasRegularizedStripExtension_modularGroup (S : StandardSubspace H) :
    HasRegularizedStripExtension S.modularGroup
      S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
      ((2 : ℝ)⁻¹ • S.toClosedSubmodule.projectionSubModulus) := by
  refine S.hasBorelPhase_modularGroup.hasRegularizedStripExtension
    S.toClosedSubmodule.isSelfAdjoint_complexLinearPart_starProjection
    (smul_nonneg (by positivity) S.toClosedSubmodule.projectionSubModulus_nonneg)
    S.toClosedSubmodule.inv_two_smul_projectionSubModulus_sq ?_
  simpa only [FunLike.coe_mul_eq_comp, Function.comp_def, sub_apply, one_apply_eq_self] using
    S.denseRange_complexLinearPart_starProjection_mul_one_sub

end StandardSubspace
