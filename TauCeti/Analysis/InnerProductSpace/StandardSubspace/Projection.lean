/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Complex.Modulus

/-!
# The projection difference of a standard real subspace

For a standard real subspace `K` admitting orthogonal projection, the difference of the projections
onto `K` and `iK` is injective. In a Hilbert space its modulus is injective with dense
range. These properties give an antiunitary polar factor on the whole space.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Proposition 2.2(1)–(2).
-/

namespace StandardSubspace

open ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (S : StandardSubspace H)

section

variable [S.toClosedSubmodule.toSubmodule.HasOrthogonalProjection]

/-- If a standard subspace admits orthogonal projection, the difference between its projection
and that of its imaginary translate is injective. -/
public theorem injective_starProjection_sub_starProjection_mulI :
    Function.Injective (S.toClosedSubmodule.toSubmodule.starProjection -
      S.toClosedSubmodule.mulI.toSubmodule.starProjection) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
    Submodule.ker_starProjection_sub_starProjection]
  simp only [← toSubmodule_orthogonal_eq, ← toSubmodule_inf, S.IsSeparating,
    ClosedSubmodule.inf_orthogonal, S.IsCyclic, top_orthogonal_eq_bot, toSubmodule_bot, sup_bot_eq]

end

variable [CompleteSpace H]

/-- Taking the symplectic complement commutes with passing to the underlying closed subspace. -/
@[simp]
public theorem toClosedSubmodule_symplComp :
    S.symplComp.toClosedSubmodule = S.toClosedSubmodule.symplComp := rfl

/-- The complex-linear modulus of a standard subspace is injective. -/
public theorem injective_projectionSubModulus :
    Function.Injective S.toClosedSubmodule.projectionSubModulus := by
  rw [funext S.toClosedSubmodule.projectionSubModulus_apply, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.ker_eq_bot, ContinuousLinearMap.ker_modulus, LinearMap.ker_eq_bot,
    ContinuousLinearMap.coe_coe]
  exact S.injective_starProjection_sub_starProjection_mulI

/-- The complex-linear modulus has dense range. -/
public theorem denseRange_projectionSubModulus :
    DenseRange S.toClosedSubmodule.projectionSubModulus := by
  rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange,
    S.toClosedSubmodule.projectionSubModulus_nonneg.isSelfAdjoint.adjoint_eq]
  exact S.injective_projectionSubModulus

end StandardSubspace
