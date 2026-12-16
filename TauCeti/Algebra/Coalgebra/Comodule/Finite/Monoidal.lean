/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal

/-!
# Corestriction along a bialgebra map is monoidal

Corestriction along a bialgebra map over a commutative semiring keeps the underlying
finitely generated module and applies the map to the coefficients of its coaction.
The identity maps on the underlying modules give the tensor and unit comparisons for
restriction of representations along a closed inclusion of affine group schemes.

## Main results

* `TauCeti.FGComoduleCat.corestrictUnitIso`: the unit comparison.
* `TauCeti.FGComoduleCat.corestrictTensorIso`: the tensor comparison.
* `TauCeti.FGComoduleCat.instMonoidalCorestrict`: the monoidal structure on corestriction.
* `TauCeti.FGComoduleCat.corestrict_μ`, `corestrict_δ`, `corestrict_ε`, and `corestrict_η`:
  the components of the monoidal structure.

## References

* `BialgHom.trivialCoact_corestrict` and `BialgHom.tensorCoact_corestrict` give the
  coaction identities for the two comparisons.
* The component equations follow the explicit rewriting convention in
  `TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace FGComoduleCat

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- The unit comparison of corestriction acts as the identity on `R`. -/
noncomputable def corestrictUnitIso :
    𝟙_ (FGComoduleCat.{u, w, u} R D) ≅
      (corestrict f.toCoalgHom).obj (𝟙_ (FGComoduleCat.{u, v, u} R C)) :=
  isoOfLinearEquiv (LinearEquiv.refl R R) (by
    letI : Comodule R C R := Comodule.trivial
    let ρ := by
      letI : Comodule R D R := Comodule.Corestrict f.toCoalgHom
      exact Comodule.coact (R := R) (C := D) (M := R)
    letI : Comodule R D R := Comodule.trivial
    -- The lemma compares coactions on `R`. Restate the goal on `R` to expose
    -- its two comodule instances without unfolding the formulas for their coactions.
    change TensorProduct.map (LinearMap.id : R →ₗ[R] R) LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := D) (M := R) =
      ρ ∘ₗ LinearMap.id
    simpa only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id] using
      (f.trivialCoact_corestrict (M := R)).symm)

/-- The tensor comparison of corestriction acts as the identity on the underlying tensor. -/
noncomputable def corestrictTensorIso (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrict f.toCoalgHom).obj M ⊗ (corestrict f.toCoalgHom).obj N ≅
      (corestrict f.toCoalgHom).obj (M ⊗ N) :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) (by
    let : Comodule R D M := Comodule.Corestrict f.toCoalgHom
    let : Comodule R D N := Comodule.Corestrict f.toCoalgHom
    -- The coaction identity is stated on the tensor of the underlying modules.
    change TensorProduct.map (LinearMap.id : M ⊗[R] N →ₗ[R] M ⊗[R] N) LinearMap.id ∘ₗ
        Comodule.tensorCoact (C := D) (M := M) (N := N) =
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap ∘ₗ
        Comodule.tensorCoact (C := C) (M := M) (N := N)) ∘ₗ LinearMap.id
    simpa only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id] using
      (f.tensorCoact_corestrict (V := M) (W := N)))

/-- The forward unit comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictUnitIso_hom_toLinearMap :
    (corestrictUnitIso f).hom.hom.toLinearMap = LinearMap.id := by
  unfold corestrictUnitIso
  rw [isoOfLinearEquiv_hom_toLinearMap, LinearEquiv.refl_toLinearMap]

/-- The inverse unit comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictUnitIso_inv_toLinearMap :
    (corestrictUnitIso f).inv.hom.toLinearMap = LinearMap.id := by
  unfold corestrictUnitIso
  rw [isoOfLinearEquiv_inv_toLinearMap, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap]

/-- The forward tensor comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictTensorIso_hom_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).hom.hom.toLinearMap = LinearMap.id := by
  unfold corestrictTensorIso
  rw [isoOfLinearEquiv_hom_toLinearMap, LinearEquiv.refl_toLinearMap]

/-- The inverse tensor comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictTensorIso_inv_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).inv.hom.toLinearMap = LinearMap.id := by
  unfold corestrictTensorIso
  rw [isoOfLinearEquiv_inv_toLinearMap, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap]

/-- Corestriction along a bialgebra map is monoidal with identity comparisons on carriers. -/
noncomputable instance instMonoidalCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictUnitIso f
      μIso := corestrictTensorIso f
      μIso_hom_natural_left _ _ := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        -- Evaluate the composites so each identity simplifies on its own module.
        simp only [toLinearMap_comp, whiskerRight_toLinearMap, corestrict_map_toLinearMap,
          corestrictTensorIso_hom_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply]
      μIso_hom_natural_right _ _ := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, whiskerLeft_toLinearMap, corestrict_map_toLinearMap,
          corestrictTensorIso_hom_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply]
      associativity X Y Z := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerRight_toLinearMap,
          whiskerLeft_toLinearMap, corestrictTensorIso_hom_toLinearMap, TensorProduct.map_id,
          associator_hom_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply]
      left_unitality X := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerRight_toLinearMap,
          corestrictUnitIso_hom_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          TensorProduct.map_id, leftUnitor_hom_toLinearMap, LinearMap.comp_apply,
          LinearMap.id_apply]
      right_unitality X := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerLeft_toLinearMap,
          corestrictUnitIso_hom_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          TensorProduct.map_id, rightUnitor_hom_toLinearMap, LinearMap.comp_apply,
          LinearMap.id_apply] }

-- Use these equations for explicit rewriting. Keeping the structure maps in simp's
-- normal form lets the monoidal cancellation lemmas match them.

/-- The lax tensor comparison is the forward tensor isomorphism. -/
theorem corestrict_μ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.LaxMonoidal.μ (corestrict f.toCoalgHom) M N = (corestrictTensorIso f M N).hom :=
  (rfl)

/-- The oplax tensor comparison is the inverse tensor isomorphism. -/
theorem corestrict_δ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.OplaxMonoidal.δ (corestrict f.toCoalgHom) M N = (corestrictTensorIso f M N).inv :=
  (rfl)

/-- The lax unit comparison is the forward unit isomorphism. -/
theorem corestrict_ε :
    Functor.LaxMonoidal.ε (corestrict.{u, v, w, u} f.toCoalgHom) = (corestrictUnitIso f).hom :=
  (rfl)

/-- The oplax unit comparison is the inverse unit isomorphism. -/
theorem corestrict_η :
    Functor.OplaxMonoidal.η (corestrict.{u, v, w, u} f.toCoalgHom) = (corestrictUnitIso f).inv :=
  (rfl)

end FGComoduleCat

end TauCeti
