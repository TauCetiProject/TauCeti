/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic

/-!
# The differentiated representation and the adjoint action

Let `ρ : G → GL(M)` be a representation of an affine group `G = Spec H` over a commutative ring `R`,
given by a comodule `M`, with differentiated representation `dρ`. For a base-valued point `g` and a
tangent vector `d` at the identity,

`ρ(g) dρ(d) ρ(g)⁻¹ = dρ(Ad(g) d)`.

Both sides are read in the convolution algebra of linear maps `H → R`, which acts on `M`: the point
`g` and the tangent vector `d` act by their underlying linear maps, and `Ad(g) d` is the convolution
conjugate `g ⋆ d ⋆ g⁻¹`. No finiteness of `M` or of the Lie algebra is needed.

## Main results

* `TauCeti.Comodule.basePointsRepresentation_mul_differential_mul`: the displayed identity.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open WithConv

namespace TauCeti.Comodule

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]

/-- A base-valued point acts through the convolution action of its underlying linear map. -/
theorem basePointsRepresentation_eq_convolutionAction (g : WithConv (H →ₐ[R] R)) :
    basePointsRepresentation (H := H) M g =
      convolutionAction (R := R) (C := H) (M := M) (toConv g.ofConv.toLinearMap) := by
  ext m
  rw [basePointsRepresentation_apply_eq_tensorComponent, convolutionAction_apply, ofConv_toConv]

/-- **Conjugation by a point is the adjoint action**: `ρ(g) dρ(d) ρ(g)⁻¹ = dρ(Ad(g) d)`. -/
theorem basePointsRepresentation_mul_differential_mul (g : WithConv (H →ₐ[R] R))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    basePointsRepresentation (H := H) M g * differential (R := R) (H := H) (M := M) d *
        basePointsRepresentation (H := H) M g⁻¹ =
      differential (R := R) (H := H) (M := M)
        (Derivation.adDerivation R ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R).symm g) d) := by
  have h (e : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
      differential (R := R) (H := H) (M := M) e = convolutionAction (R := R) (C := H) (M := M)
        (toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ e.toLinearMap)) :=
    LinearMap.ext fun m ↦ by rw [differential_apply, convolutionAction_apply, ofConv_toConv]
  rw [h, h, Derivation.toConv_algEquivSelf_comp_adDerivation, map_mul, map_mul,
    basePointsRepresentation_eq_convolutionAction, basePointsRepresentation_eq_convolutionAction]

end TauCeti.Comodule
