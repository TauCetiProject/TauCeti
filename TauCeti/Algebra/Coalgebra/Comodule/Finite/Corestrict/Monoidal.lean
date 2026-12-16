/-
Copyright (c) 2026 The TauCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal

/-!
# Corestriction along a bialgebra map is monoidal

Corestriction along a bialgebra map `f : C →ₐc[R] D` over a commutative semiring
keeps the underlying finitely generated module and applies `f` to the coefficients
of its coaction. The identity maps on the underlying modules give the tensor and
unit comparisons for restriction of representations along a closed inclusion of
affine group schemes.

## Main results

* `TauCeti.FGComoduleCat.corestrictUnitIso`: the unit comparison.
* `TauCeti.FGComoduleCat.corestrictTensorIso`: the tensor comparison.
* `TauCeti.FGComoduleCat.instMonoidalCorestrict`: the monoidal structure on corestriction.
* `TauCeti.FGComoduleCat.corestrict_μ`, `corestrict_δ`, `corestrict_ε`, and `corestrict_η`:
  the components of the monoidal structure.

## References

* `BialgHom.tensorCoact_corestrict` gives the coaction identity for the tensor comparison.
* The component equations follow `TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal`,
  including its use of explicit rewriting to preserve monoidal cancellation rules.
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
    -- The comparison uses `R`, while the compatibility goal uses bundled unit objects.
    change TensorProduct.map (LinearMap.id (R := R) (M := R)) LinearMap.id ∘ₗ _ = _
    rw [TensorProduct.map_id]
    refine LinearMap.ext fun a ↦ ?_
    -- Expose the trivial coactions to use preservation of the coefficient `1`.
    change a ⊗ₜ[R] (1 : D) = TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
      (a ⊗ₜ[R] (1 : C))
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, BialgHom.toCoalgHom_apply, map_one])

/-- The tensor comparison of corestriction acts as the identity on the underlying tensor. -/
noncomputable def corestrictTensorIso (M N : FGComoduleCat.{u, v, u} R C) :
    (corestrict f.toCoalgHom).obj M ⊗ (corestrict f.toCoalgHom).obj N ≅
      (corestrict f.toCoalgHom).obj (M ⊗ N) :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) (by
    let : Comodule R D M := Comodule.Corestrict f.toCoalgHom
    let : Comodule R D N := Comodule.Corestrict f.toCoalgHom
    -- Use the unbundled carriers to match the diagonal coaction identity.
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

/-- Tensoring the forward tensor comparison with an identity on the right acts as identity. -/
@[local simp]
private theorem corestrictTensorIso_whiskerRight_toLinearMap
    (M N : FGComoduleCat.{u, v, u} R C) (P : FGComoduleCat.{u, w, u} R D) :
    ((corestrictTensorIso f M N).hom ▷ P).hom.toLinearMap = LinearMap.id := by
  simp only [← tensorHom_id, tensorHom_toLinearMap, corestrictTensorIso_hom_toLinearMap,
    toLinearMap_id]
  exact TensorProduct.map_id (R := R) (M := M ⊗[R] N) (N := P)

/-- Tensoring an identity on the left with the forward tensor comparison acts as identity. -/
@[local simp]
private theorem corestrictTensorIso_whiskerLeft_toLinearMap
    (P : FGComoduleCat.{u, w, u} R D) (M N : FGComoduleCat.{u, v, u} R C) :
    (P ◁ (corestrictTensorIso f M N).hom).hom.toLinearMap = LinearMap.id := by
  simp only [← id_tensorHom, tensorHom_toLinearMap, corestrictTensorIso_hom_toLinearMap,
    toLinearMap_id]
  exact TensorProduct.map_id (R := R) (M := P) (N := M ⊗[R] N)

/-- Tensoring the forward unit comparison with an identity on the right acts as identity. -/
@[local simp]
private theorem corestrictUnitIso_whiskerRight_toLinearMap (P : FGComoduleCat.{u, w, u} R D) :
    ((corestrictUnitIso f).hom ▷ P).hom.toLinearMap = LinearMap.id := by
  simp only [← tensorHom_id, tensorHom_toLinearMap, corestrictUnitIso_hom_toLinearMap,
    toLinearMap_id]
  exact TensorProduct.map_id (R := R) (M := R) (N := P)

/-- Tensoring an identity on the left with the forward unit comparison acts as identity. -/
@[local simp]
private theorem corestrictUnitIso_whiskerLeft_toLinearMap (P : FGComoduleCat.{u, w, u} R D) :
    (P ◁ (corestrictUnitIso f).hom).hom.toLinearMap = LinearMap.id := by
  simp only [← id_tensorHom, tensorHom_toLinearMap, corestrictUnitIso_hom_toLinearMap,
    toLinearMap_id]
  exact TensorProduct.map_id (R := R) (M := P) (N := R)

/-- Corestriction along a bialgebra map is monoidal with identity comparisons on carriers. -/
noncomputable instance instMonoidalCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictUnitIso f
      μIso := corestrictTensorIso f
      μIso_hom_natural_left _ _ := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        -- Evaluate the composites so each identity simplifies at its own carrier.
        simp only [← tensorHom_id, toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
          corestrict_map_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          LinearMap.comp_apply, LinearMap.id_apply]
      μIso_hom_natural_right _ _ := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [← id_tensorHom, toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
          corestrict_map_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          LinearMap.comp_apply, LinearMap.id_apply]
      associativity X Y Z := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap,
          corestrictTensorIso_whiskerRight_toLinearMap,
          corestrictTensorIso_whiskerLeft_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          associator_hom_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply]
      left_unitality X := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap,
          corestrictUnitIso_whiskerRight_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          leftUnitor_hom_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply]
      right_unitality X := hom_ext_toLinearMap <| LinearMap.ext fun x ↦ by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap,
          corestrictUnitIso_whiskerLeft_toLinearMap, corestrictTensorIso_hom_toLinearMap,
          rightUnitor_hom_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply] }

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
