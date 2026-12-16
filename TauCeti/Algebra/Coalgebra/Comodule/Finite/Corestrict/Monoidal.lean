/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Corestriction along a bialgebra map is monoidal

Corestriction along a bialgebra map `f : C →ₐc[R] D` keeps the underlying module
and applies `f` to the coefficients of its coaction. The identity maps on the
underlying modules give the tensor and unit comparisons for restriction of
representations along a closed inclusion of affine group schemes.

## Main results

* `TauCeti.FGComoduleCat.corestrictUnitIso`: the unit comparison.
* `TauCeti.FGComoduleCat.corestrictTensorIso`: the tensor comparison.
* `TauCeti.FGComoduleCat.instMonoidalCorestrict`: the monoidal structure on corestriction.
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
    -- Expose the unit carrier so `map_id` can rewrite the tensor of identity maps.
    change TensorProduct.map (LinearMap.id (R := R) (M := R)) LinearMap.id ∘ₗ _ = _
    rw [TensorProduct.map_id]
    refine LinearMap.ext fun a ↦ ?_
    -- Expose the trivial coactions to use preservation of the coefficient `1`.
    change a ⊗ₜ[R] (1 : D) = TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
      (a ⊗ₜ[R] (1 : C))
    simp [BialgHom.toCoalgHom_apply])

/-- The tensor comparison of corestriction acts as the identity on the underlying tensor. -/
noncomputable def corestrictTensorIso (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrict f.toCoalgHom).obj M ⊗ (corestrict f.toCoalgHom).obj N ≅
      (corestrict f.toCoalgHom).obj (M ⊗ N) :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) (by
    -- Expose the tensor carrier so `map_id` can rewrite the tensor of identity maps.
    change TensorProduct.map (LinearMap.id (R := R) (M := M ⊗[R] N)) LinearMap.id ∘ₗ _ = _
    rw [TensorProduct.map_id]
    let : Comodule R D M := Comodule.Corestrict f.toCoalgHom
    let : Comodule R D N := Comodule.Corestrict f.toCoalgHom
    have hf : f.toCoalgHom.toLinearMap = f.toAlgHom.toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    have h : Comodule.tensorCoact (R := R) (C := D) (M := M) (N := N) =
        TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap ∘ₗ
          Comodule.tensorCoact (R := R) (C := C) (M := M) (N := N) := by
      apply TensorProduct.ext'
      intro m n
      simp only [Comodule.tensorCoact_tmul, LinearMap.comp_apply,
        Comodule.corestrict_coact_apply (M := M) f.toCoalgHom m,
        Comodule.corestrict_coact_apply (M := N) f.toCoalgHom n, hf]
      have hmn := LinearMap.congr_fun
        (Comodule.lTensor_comp_tensorCombine (M := M) (N := N) f.toAlgHom).symm
        (Comodule.coact (C := C) m ⊗ₜ[R] Comodule.coact (C := C) n)
      simpa only [LinearMap.lTensor_def, LinearMap.comp_apply, TensorProduct.map_tmul] using hmn
    rw [LinearEquiv.refl_toLinearMap]
    exact h)

/-- The forward unit comparison has the identity underlying linear map. -/
private theorem corestrictUnitIso_hom_toLinearMap :
    (corestrictUnitIso f).hom.hom.toLinearMap = LinearMap.id := by
  unfold corestrictUnitIso
  refine Eq.trans ?_ (LinearEquiv.refl_toLinearMap (R := R) (M := R))
  apply isoOfLinearEquiv_hom_toLinearMap
    (M := 𝟙_ (FGComoduleCat.{u, w, u} R D))
    (N := (corestrict f.toCoalgHom).obj (𝟙_ (FGComoduleCat.{u, v, u} R C)))

/-- The forward tensor comparison has the identity underlying linear map. -/
private theorem corestrictTensorIso_hom_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrictTensorIso f M N).hom.hom.toLinearMap = LinearMap.id := by
  unfold corestrictTensorIso
  refine Eq.trans ?_ (LinearEquiv.refl_toLinearMap (R := R) (M := M ⊗[R] N))
  apply isoOfLinearEquiv_hom_toLinearMap
    (M := (corestrict f.toCoalgHom).obj M ⊗ (corestrict f.toCoalgHom).obj N)
    (N := (corestrict f.toCoalgHom).obj (M ⊗ N))

/-- Corestriction along a bialgebra map is monoidal with identity comparisons on carriers. -/
noncomputable instance instMonoidalCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictUnitIso f
      μIso := corestrictTensorIso f
      μIso_hom_natural_left _ _ := hom_ext_toLinearMap <| by
        simp only [← tensorHom_id, toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
          corestrict_map_toLinearMap, corestrictTensorIso_hom_toLinearMap]
        erw [LinearMap.id_comp]
      μIso_hom_natural_right _ _ := hom_ext_toLinearMap <| by
        simp only [← id_tensorHom, toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
          corestrict_map_toLinearMap, corestrictTensorIso_hom_toLinearMap]
        erw [LinearMap.id_comp]
      associativity X Y Z := hom_ext_toLinearMap <| by
        simp only [← tensorHom_id, ← id_tensorHom, toLinearMap_comp, tensorHom_toLinearMap,
          toLinearMap_id, corestrict_map_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          associator_hom_toLinearMap]
        -- Identify the bundled carriers so `map_id` matches the types on both sides.
        change (TensorProduct.assoc R X Y Z).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id LinearMap.id =
          TensorProduct.map LinearMap.id LinearMap.id ∘ₗ
            (TensorProduct.assoc R X Y Z).toLinearMap
        simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
      left_unitality X := hom_ext_toLinearMap <| by
        simp only [← tensorHom_id, toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
          corestrict_map_toLinearMap, corestrictUnitIso_hom_toLinearMap,
          corestrictTensorIso_hom_toLinearMap, leftUnitor_hom_toLinearMap]
        -- Identify the corestricted carrier with `X` so `map_id` can rewrite.
        change (TensorProduct.lid R X).toLinearMap =
          (TensorProduct.lid R X).toLinearMap ∘ₗ TensorProduct.map LinearMap.id LinearMap.id
        rw [TensorProduct.map_id, LinearMap.comp_id]
      right_unitality X := hom_ext_toLinearMap <| by
        simp only [← id_tensorHom, toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
          corestrict_map_toLinearMap, corestrictUnitIso_hom_toLinearMap,
          corestrictTensorIso_hom_toLinearMap, rightUnitor_hom_toLinearMap]
        -- Identify the corestricted carrier with `X` so `map_id` can rewrite.
        change (TensorProduct.rid R X).toLinearMap =
          (TensorProduct.rid R X).toLinearMap ∘ₗ TensorProduct.map LinearMap.id LinearMap.id
        rw [TensorProduct.map_id, LinearMap.comp_id] }

end FGComoduleCat

end TauCeti
