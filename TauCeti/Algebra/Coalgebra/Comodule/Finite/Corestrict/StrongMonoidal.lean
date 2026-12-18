/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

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

-- The bundled tensor product `tensor` unfolds to `M ⊗[R] N` with this coaction.
attribute [local instance] Comodule.tensor

/-- The unit comparison of corestriction acts as the identity on `R`. -/
noncomputable def corestrictUnitIso :
    𝟙_ (FGComoduleCat.{u, w, u} R D) ≅
      (corestrict f.toCoalgHom).obj (𝟙_ (FGComoduleCat.{u, v, u} R C)) :=
  isoOfLinearEquiv (LinearEquiv.refl R R) <| by
    -- Unbundled restatement, as in `tensorLeftUnitor`: both units are `R` with the trivial
    -- coaction.
    let : Comodule R C R := Comodule.trivial (R := R) (C := C) (M := R)
    let : Comodule R D R := Comodule.trivial (R := R) (C := D) (M := R)
    have h : Comodule.coact (R := R) (C := D) (M := R) =
        Comodule.corestrictCoact (R := R) (C := C) (D := D) (M := R) f.toCoalgHom :=
      Eq.symm (Comodule.corestrictCoact_trivial (R := R) (M := R) f)
    -- The goal is this statement for the two coactions on the common carrier `R`.
    exact (fun _ _ hρσ ↦ by subst hρσ; simp : ∀ ρ σ : R →ₗ[R] R ⊗[R] D, ρ = σ →
      TensorProduct.map (LinearEquiv.refl R R).toLinearMap LinearMap.id ∘ₗ ρ =
        σ ∘ₗ (LinearEquiv.refl R R).toLinearMap) _ _ h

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
    -- The goal is this statement for the two coactions on the common carrier `M ⊗[R] N`.
    exact (fun _ _ hρσ ↦ by subst hρσ; simp :
      ∀ ρ σ : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] D, ρ = σ →
        TensorProduct.map (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap LinearMap.id ∘ₗ ρ =
          σ ∘ₗ (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap) _ _ h

/-- The forward unit comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictUnitIso_hom_toLinearMap :
    (corestrictUnitIso f).hom.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse unit comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictUnitIso_inv_toLinearMap :
    (corestrictUnitIso f).inv.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The forward tensor comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictTensorIso_hom_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).hom.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse tensor comparison has the identity underlying linear map. -/
@[simp]
theorem corestrictTensorIso_inv_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).inv.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- Corestriction along a bialgebra map is monoidal with identity comparisons on carriers. -/
noncomputable instance instMonoidalCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictUnitIso f
      μIso := corestrictTensorIso f
      -- The `toLinearMap` lemmas replace both comparisons by identity maps, so naturality holds
      -- by definition. For associativity and unitality, they also replace the associator and
      -- the unitors by `TensorProduct.assoc`, `TensorProduct.lid` and `TensorProduct.rid`. The
      -- equations then hold by definition on pure tensors.
      μIso_hom_natural_left _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrictTensorIso_hom_toLinearMap]
        rfl
      μIso_hom_natural_right _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrictTensorIso_hom_toLinearMap]
        rfl
      associativity _ _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, associator_hom_toLinearMap]
        exact TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      left_unitality _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, leftUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, rightUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl }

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
