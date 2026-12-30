/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Restrict

/-!
# Extension of scalars for representations of `SLₙ`

Let `A` be an algebra over a commutative ring `R`. A representation `V` of `SLₙ` over `R` gives the
representation `A ⊗ V` of `SLₙ` over `A`. This file defines the resulting monoidal functor and shows
that it commutes with the restriction of representations from `GLₙ` to `SLₙ`. No flatness of `A` is
needed.

## Main definitions

* `TauCeti.SpecialLinear.extendScalars`: extension of scalars for finitely generated
  representations of `SLₙ`.
* `TauCeti.GeneralLinear.extendScalarsRestrictSpecialLinearIso`: extension of scalars commutes with
  restriction from `GLₙ` to `SLₙ`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.7 and §10.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- Extension of scalars from `R` to `A` for finitely generated representations of `SLₙ`: the
comodule `A ⊗ V` over `A ⊗ O`, for the coordinate ring `O` of `SLₙ` over `R`, regarded as a comodule
over the coordinate ring of `SLₙ` over `A` by
`TauCeti.SpecialLinear.coordinateHopfAlgebraBaseChangeIso`. -/
-- `abbrev`: instance search finds the monoidal structure of the composite.
noncomputable abbrev SpecialLinear.extendScalars :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) ⥤
      FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n) :=
  FGComoduleCat.baseChange R (coordinateHopfAlgebra R n) A ⋙
    FGComoduleCat.corestrict (D := coordinateHopfAlgebra A n)
      (coordinateHopfAlgebraBaseChangeIso.{u, u} R A n).hom.hom.toCoalgHom

namespace GeneralLinear

/-- Restriction of functions from `GLₙ` to `SLₙ` commutes with extension of scalars, as an identity
of coalgebra maps out of `A ⊗ O` for the coordinate ring `O` of `GLₙ` over `R`. -/
private theorem coordinateMap_comp_baseChange :
    (SpecialLinear.coordinateMap A n).hom.toCoalgHom.comp
        (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom =
      (SpecialLinear.coordinateHopfAlgebraBaseChangeIso.{u, u} R A n).hom.hom.toCoalgHom.comp
        (Coalgebra.TensorProduct.map (CoalgHom.id A A)
          (SpecialLinear.coordinateMap R n).hom.toCoalgHom) := by
  refine CoalgHom.ext fun (z : A ⊗[R] coordinateHopfAlgebra R n) ↦ ?_
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    exact ((SpecialLinear.coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap.{u, u}
      R A n a x).trans <| congrArg (SpecialLinear.coordinateMap A n).hom
        (coordinateHopfAlgebraBaseChangeIso_hom_eq_bialgEquiv.{u, u} R A n (a ⊗ₜ x))).symm

/-- Extension of scalars commutes with the restriction of representations from `GLₙ` to `SLₙ`. The
components are the identity maps of `A ⊗ M`. -/
noncomputable def extendScalarsRestrictSpecialLinearIso :
    extendScalars R A n ⋙ restrictSpecialLinear A n ≅
      restrictSpecialLinear R n ⋙ SpecialLinear.extendScalars R A n :=
  FGComoduleCat.baseChangeCompCorestrictIso A _ _ _ _ (coordinateMap_comp_baseChange R A n)

/-- The components of `extendScalarsRestrictSpecialLinearIso` are the identity on the underlying
modules. -/
@[simp]
theorem extendScalarsRestrictSpecialLinearIso_hom_app_toLinearMap
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    ((extendScalarsRestrictSpecialLinearIso R A n).hom.app M).hom.toLinearMap = LinearMap.id :=
  FGComoduleCat.baseChangeCompCorestrictIso_hom_app_toLinearMap A _ _ _ _ _ M

/-- The components of the inverse of `extendScalarsRestrictSpecialLinearIso` are the identity on the
underlying modules. -/
@[simp]
theorem extendScalarsRestrictSpecialLinearIso_inv_app_toLinearMap
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    ((extendScalarsRestrictSpecialLinearIso R A n).inv.app M).hom.toLinearMap = LinearMap.id :=
  FGComoduleCat.baseChangeCompCorestrictIso_inv_app_toLinearMap A _ _ _ _ _ M

end GeneralLinear

end TauCeti
