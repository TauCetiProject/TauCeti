/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# The fibres of a pulled-back local system over the preimages of a point

Let `f : X → Y` be a continuous map and `L` a local system on `Y`. At a point `x` with `f x = y`,
the fibre of the pullback `f^* L` is the fibre of `L` at `y`. This file records the identification
`L(y) ≃ (f^* L)(x)` (`TauCeti.LocalCoefficientSystem.pullbackFiberEquiv`), the transport along the
constant path `f x = y`. It is natural in `L`, and it turns the transport of `f^* L` along a path
class `p` between two preimages of `y` into the transport of `L` along the loop `f ∘ p` at `y`
(`TauCeti.LocalCoefficientSystem.pullbackFiberEquiv_transport_cast`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open CategoryTheory

namespace TauCeti.LocalCoefficientSystem

universe u v₁ v₂ w

variable {R : Type u} [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y)) {x x' : X} {y : Y}

/-- **The fibre of a pulled-back local system**: at a point `x` with `f x = y`, the fibre of `f^* L`
is identified with the fibre of `L` at `y`, by the transport along the constant path. -/
noncomputable def pullbackFiberEquiv (hx : f x = y) (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    L.obj (FundamentalGroupoid.mk y) ≃ₗ[R]
      ((pullback f).obj L).obj (FundamentalGroupoid.mk x) :=
  transport L ((Path.Homotopic.Quotient.refl y).cast rfl hx)

/-- The identification of the fibres is the transport of `L` along the constant path `f x = y`. -/
theorem pullbackFiberEquiv_apply (hx : f x = y) (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    (a : L.obj (FundamentalGroupoid.mk y)) :
    pullbackFiberEquiv f hx L a =
      transport L ((Path.Homotopic.Quotient.refl y).cast rfl hx) a :=
  (rfl)

/-- The inverse identification of the fibres is the inverse transport of `L` along the constant
path `f x = y`. -/
theorem pullbackFiberEquiv_symm_apply (hx : f x = y) (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    (b : ((pullback f).obj L).obj (FundamentalGroupoid.mk x)) :
    (pullbackFiberEquiv f hx L).symm b =
      (transport L ((Path.Homotopic.Quotient.refl y).cast rfl hx)).symm b :=
  (rfl)

/-- When `f x = y` holds by definition, the identification of the fibres is the identity. -/
theorem pullbackFiberEquiv_rfl (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    (a : L.obj (FundamentalGroupoid.mk (f x))) : pullbackFiberEquiv f rfl L a = a :=
  -- `pullbackFiberEquiv f rfl L` unfolds to the transport along `(refl (f x)).cast rfl rfl`, which
  -- reduces to `refl (f x)` through the quotient map (`Path.Homotopic.Quotient.cast_rfl_rfl`); the
  -- fibre of `f^* L` at `x` is by definition that of `L` at `f x`, so `transport_refl` applies.
  congrArg (fun e : _ ≃ₗ[R] _ ↦ e a) (transport_refl L (f x))

/-- When `f x = y` holds by definition, the inverse identification of the fibres is the
identity. -/
theorem pullbackFiberEquiv_symm_rfl (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    (b : ((pullback f).obj L).obj (FundamentalGroupoid.mk x)) :
    (pullbackFiberEquiv f rfl L).symm b = b :=
  (LinearEquiv.symm_apply_eq _).2 (pullbackFiberEquiv_rfl f L b).symm

/-- The identification of the fibres is natural in the local system. -/
theorem pullbackFiberEquiv_naturality (hx : f x = y) {L K : LocalCoefficientSystem.{u, v₂, w} R Y}
    (η : L ⟶ K) (a : L.obj (FundamentalGroupoid.mk y)) :
    ((pullback f).map η).app (FundamentalGroupoid.mk x) (pullbackFiberEquiv f hx L a) =
      pullbackFiberEquiv f hx K (η.app (FundamentalGroupoid.mk y) a) := by
  subst hx
  rw [pullbackFiberEquiv_rfl, pullbackFiberEquiv_rfl, pullback_map_app]
  -- The two components of `η` are at the same point of the fundamental groupoid of `Y`.
  rfl

/-- **Transport in a pulled-back system between preimages of a point.** For a path class `p` from
`x` to `x'`, both mapped to `y`, the transport of `L` along the loop `f ∘ p` at `y` is the transport
of `f^* L` along `p`, read through the identifications of the fibres. -/
theorem pullbackFiberEquiv_transport_cast (hx : f x = y) (hx' : f x' = y)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (p : Path.Homotopic.Quotient x x')
    (a : L.obj (FundamentalGroupoid.mk y)) :
    pullbackFiberEquiv f hx' L (transport L ((p.map f).cast hx.symm hx'.symm) a) =
      transport ((pullback f).obj L) p (pullbackFiberEquiv f hx L a) := by
  rw [pullback_transport, transport_cast, pullbackFiberEquiv_apply, pullbackFiberEquiv_apply]
  -- The transport of `f^* L` along `p` is, by definition of the pullback, the transport of `L`
  -- along `f ∘ p`, whose fibres at `x` and `x'` are those of `L` at `f x` and `f x'`.
  exact LinearEquiv.apply_symm_apply _ _

end TauCeti.LocalCoefficientSystem
