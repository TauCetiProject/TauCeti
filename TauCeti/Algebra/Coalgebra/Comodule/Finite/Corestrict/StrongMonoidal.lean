/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal

/-!
# Corestriction along a bialgebra map is monoidal

For finitely generated right comodules over bialgebras over a commutative base semiring,
corestriction applies the bialgebra map to the coefficients of the coaction. The unit
and tensor comparisons act as identities on the underlying modules. These comparisons
supply the monoidal structure for the restriction functors used in categorical Hecke data.

## Main results

* `TauCeti.FGComoduleCat.corestrictUnitIso`: the unit comparison.
* `TauCeti.FGComoduleCat.corestrictTensorIso`: the tensor comparison.
* `TauCeti.FGComoduleCat.instMonoidalCorestrict`: the monoidal structure on corestriction.

## References

* `TauCeti.FGComoduleCat.isoOfLinearEquiv` supplies both directions of each comparison.
* `CategoryTheory.Functor.CoreMonoidal.toMonoidal` supplies the monoidal structure.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- On a common carrier, equality of coactions makes the identity equivalence colinear. -/
private theorem refl_intertwines {A : Type u} [AddCommMonoid A] [Module R A]
    {B : Type w} [AddCommMonoid B] [Module R B] {ρ σ : A →ₗ[R] A ⊗[R] B} (h : ρ = σ) :
    TensorProduct.map (LinearEquiv.refl R A).toLinearMap LinearMap.id ∘ₗ ρ =
      σ ∘ₗ (LinearEquiv.refl R A).toLinearMap := by
  rw [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_comp,
    LinearMap.comp_id, h]

/-- The unit comparison of corestriction acts as the identity on `R`. -/
noncomputable def corestrictUnitIso :
    𝟙_ (FGComoduleCat.{u, w, u} R D) ≅
      (corestrict f.toCoalgHom).obj (𝟙_ (FGComoduleCat.{u, v, u} R C)) :=
  isoOfLinearEquiv (LinearEquiv.refl R R) <| by
    -- Both bundled units have carrier R. The named coaction equations expose their maps.
    have h : Comodule.coact (R := R) (C := D) (M := tensorUnit R D) =
        Comodule.coact (R := R) (C := D)
          (M := (corestrict f.toCoalgHom).obj (tensorUnit R C)) := by
      rw [corestrict_obj_coact]
      simpa only [tensorUnit, of_coact] using
        (Comodule.trivialCoact_corestrict (R := R) (M := R) f).symm
    exact refl_intertwines (R := R) (A := R) (B := D) h

/-- The tensor comparison of corestriction acts as the identity on the underlying tensor. -/
noncomputable def corestrictTensorIso (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrict f.toCoalgHom).obj M ⊗ (corestrict f.toCoalgHom).obj N ≅
      (corestrict f.toCoalgHom).obj (M ⊗ N) :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
    -- The tensor notation hides the named objects required by tensor_coact.
    have h : Comodule.coact (R := R) (C := D)
          (M := tensor R D ((corestrict f.toCoalgHom).obj M) ((corestrict f.toCoalgHom).obj N)) =
        Comodule.coact (R := R) (C := D)
          (M := (corestrict f.toCoalgHom).obj (tensor R C M N)) := by
      rw [tensor_coact, corestrict_obj_coact, Comodule.corestrictCoact_eq_lTensor, tensor_coact]
      -- Bundling a corestriction preserves its module and chosen coaction.
      exact Comodule.tensorCoact_corestrict (R := R) (M := M) (N := N) f
    exact refl_intertwines (R := R) (A := M ⊗[R] N) (B := D) h

/-- The forward unit comparison has the identity underlying linear map. -/
theorem corestrictUnitIso_hom_toLinearMap :
    (corestrictUnitIso f).hom.hom.toLinearMap = LinearMap.id := by
  simp only [corestrictUnitIso, isoOfLinearEquiv_hom_toLinearMap, LinearEquiv.refl_toLinearMap]

/-- The inverse unit comparison has the identity underlying linear map. -/
theorem corestrictUnitIso_inv_toLinearMap :
    (corestrictUnitIso f).inv.hom.toLinearMap = LinearMap.id := by
  simp only [corestrictUnitIso, isoOfLinearEquiv_inv_toLinearMap, LinearEquiv.refl_symm,
    LinearEquiv.refl_toLinearMap]

/-- The forward tensor comparison has the identity underlying linear map. -/
theorem corestrictTensorIso_hom_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).hom.hom.toLinearMap = LinearMap.id := by
  simp only [corestrictTensorIso, isoOfLinearEquiv_hom_toLinearMap, LinearEquiv.refl_toLinearMap]

/-- The inverse tensor comparison has the identity underlying linear map. -/
theorem corestrictTensorIso_inv_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).inv.hom.toLinearMap = LinearMap.id := by
  simp only [corestrictTensorIso, isoOfLinearEquiv_inv_toLinearMap, LinearEquiv.refl_symm,
    LinearEquiv.refl_toLinearMap]

/-- Corestriction along a bialgebra map is monoidal with identity comparisons on carriers. -/
noncomputable instance instMonoidalCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictUnitIso f
      μIso := corestrictTensorIso f
      μIso_hom_natural_left _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerRight_toLinearMap,
          corestrictTensorIso_hom_toLinearMap]
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      μIso_hom_natural_right _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerLeft_toLinearMap,
          corestrictTensorIso_hom_toLinearMap]
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      associativity _ _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerRight_toLinearMap,
          whiskerLeft_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          associator_hom_toLinearMap]
        apply TensorProduct.ext_threefold
        intro x y z
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul]
      left_unitality _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerRight_toLinearMap,
          corestrictUnitIso_hom_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          leftUnitor_hom_toLinearMap]
        apply TensorProduct.ext'
        intro r x
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      right_unitality _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, whiskerLeft_toLinearMap,
          corestrictUnitIso_hom_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          rightUnitor_hom_toLinearMap]
        apply TensorProduct.ext'
        intro x r
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] }

-- Use explicit rewrites so that simplification preserves monoidal cancellation patterns.
/-- The monoidal unit map is the forward unit comparison. -/
theorem corestrict_ε :
    Functor.LaxMonoidal.ε (corestrict.{u, v, w, u} f.toCoalgHom) =
      (corestrictUnitIso f).hom :=
  (rfl)

/-- The inverse monoidal unit map is the inverse unit comparison. -/
theorem corestrict_η :
    Functor.OplaxMonoidal.η (corestrict.{u, v, w, u} f.toCoalgHom) =
      (corestrictUnitIso f).inv :=
  (rfl)

/-- The monoidal tensor map is the forward tensor comparison. -/
theorem corestrict_μ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.LaxMonoidal.μ (corestrict f.toCoalgHom) M N = (corestrictTensorIso f M N).hom :=
  (rfl)

/-- The inverse monoidal tensor map is the inverse tensor comparison. -/
theorem corestrict_δ (M N : FGComoduleCat.{u, v, u} R C) :
    Functor.OplaxMonoidal.δ (corestrict f.toCoalgHom) M N = (corestrictTensorIso f M N).inv :=
  (rfl)

end TauCeti.FGComoduleCat
