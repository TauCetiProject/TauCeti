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
of linear maps out of `A ⊗ O` for the coordinate ring `O` of `GLₙ` over `R`. -/
private theorem coordinateMap_comp_baseChange :
    (SpecialLinear.coordinateHopfAlgebraBaseChangeIso.{u, u} R A n).hom.hom.toCoalgHom.toLinearMap
        ∘ₗ (Coalgebra.TensorProduct.map (CoalgHom.id A A)
          (SpecialLinear.coordinateMap R n).hom.toCoalgHom).toLinearMap =
      (SpecialLinear.coordinateMap A n).hom.toCoalgHom.toLinearMap ∘ₗ
        (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom.toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    exact (SpecialLinear.coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap.{u, u}
      R A n a x).trans <| congrArg (SpecialLinear.coordinateMap A n).hom
        (coordinateHopfAlgebraBaseChangeIso_hom_eq_bialgEquiv.{u, u} R A n (a ⊗ₜ x))

/-- The two representations of `SLₙ` over `A` on `A ⊗ M` agree, for a representation `M` of `GLₙ`
over `R`. -/
private theorem coact_extendScalars_restrictSpecialLinear
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    Comodule.coact (R := A) (C := SpecialLinear.coordinateHopfAlgebra A n)
        (M := (extendScalars R A n ⋙ restrictSpecialLinear A n).obj M) =
      Comodule.coact (R := A) (C := SpecialLinear.coordinateHopfAlgebra A n)
        (M := (restrictSpecialLinear R n ⋙ SpecialLinear.extendScalars R A n).obj M) := by
  let f := (SpecialLinear.coordinateMap R n).hom.toCoalgHom
  let ρ := (Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := M) A).coact
  have key (z : (A ⊗[R] M) ⊗[A] (A ⊗[R] coordinateHopfAlgebra R n)) :
      TensorProduct.map LinearMap.id (SpecialLinear.coordinateMap A n).hom.toCoalgHom.toLinearMap
          (TensorProduct.map LinearMap.id
            (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom.toLinearMap z) =
        TensorProduct.map LinearMap.id (SpecialLinear.coordinateHopfAlgebraBaseChangeIso.{u, u}
          R A n).hom.hom.toCoalgHom.toLinearMap (TensorProduct.map LinearMap.id
            (Coalgebra.TensorProduct.map (.id A A) f).toLinearMap z) := by
    refine (TensorProduct.map_map _ _ _ _ z).trans
      (.trans ?_ (TensorProduct.map_map _ _ _ _ z).symm)
    rw [coordinateMap_comp_baseChange]
  -- Both functors keep the module `A ⊗ M`. By `FGComoduleCat.corestrict_obj_coact_apply`, the two
  -- coactions are `ρ` followed by the left side of `key`, and the coaction of the scalar extension
  -- of the restriction of `M` followed by the comparison of coordinate rings.
  exact LinearMap.ext fun x ↦ (key (ρ x)).trans <| congrArg
    (fun c : Comodule A (A ⊗[R] SpecialLinear.coordinateHopfAlgebra R n) (A ⊗[R] M) ↦
      TensorProduct.map LinearMap.id (SpecialLinear.coordinateHopfAlgebraBaseChangeIso.{u, u}
        R A n).hom.hom.toCoalgHom.toLinearMap (c.coact x))
    (Comodule.baseChange_corestrict (M := M) A f).symm

/-- Extension of scalars commutes with the restriction of representations from `GLₙ` to `SLₙ`. The
components are the identity maps of `A ⊗ M`. -/
noncomputable def extendScalarsRestrictSpecialLinearIso :
    extendScalars R A n ⋙ restrictSpecialLinear A n ≅
      restrictSpecialLinear R n ⋙ SpecialLinear.extendScalars R A n :=
  NatIso.ofComponents (fun M ↦ FGComoduleCat.isoOfLinearEquiv (LinearEquiv.refl A (A ⊗[R] M))
    (TensorProduct.map_refl_id_comp_of_eq (R₀ := A) (M := A ⊗[R] M)
      (coact_extendScalars_restrictSpecialLinear R A n M))) fun g ↦
    FGComoduleCat.hom_ext_toLinearMap <| by
      refine (FGComoduleCat.toLinearMap_comp _ _).trans
        (.trans ?_ (FGComoduleCat.toLinearMap_comp _ _).symm)
      -- By definition, the linear maps of the components are the identity, and `corestrict` keeps
      -- the linear maps of morphisms. So both composites are the scalar extension of `g`.
      exact (FGComoduleCat.baseChange_map_toLinearMap R _ A g).trans
        (FGComoduleCat.baseChange_map_toLinearMap R _ A
          ((restrictSpecialLinear R n).map g)).symm

/-- The components of `extendScalarsRestrictSpecialLinearIso` are the identity on the underlying
modules. -/
@[simp]
theorem extendScalarsRestrictSpecialLinearIso_hom_app_toLinearMap
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    ((extendScalarsRestrictSpecialLinearIso R A n).hom.app M).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The components of the inverse of `extendScalarsRestrictSpecialLinearIso` are the identity on the
underlying modules. -/
@[simp]
theorem extendScalarsRestrictSpecialLinearIso_inv_app_toLinearMap
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    ((extendScalarsRestrictSpecialLinearIso R A n).inv.app M).hom.toLinearMap = LinearMap.id :=
  (rfl)

end GeneralLinear

end TauCeti
