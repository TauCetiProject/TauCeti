/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Linearization
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence
import TauCeti.CategoryTheory.Equivalence.Trans

/-!
# Finite Galois descent of isocrystals

Let `L/K` be a finite Galois extension, and let `σ'` be an automorphism of `L` that extends the
automorphism `σ` of `K`. Finite isocrystals over `(K, σ)` are equivalent to finite-dimensional
`L`-vector spaces with a bijective `σ'`-semilinear operator `Φ'` and a semilinear action `ρ` of
`Gal(L/K)` with `Φ' ∘ ρ g = ρ (σ' g σ'⁻¹) ∘ Φ'`. The descended isocrystal is the space of
invariant vectors with the restriction of `Φ'`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Definition 8.2.5.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), 4.5.7–4.5.8.
-/

public noncomputable section

open CategoryTheory TauCeti.FrobeniusModuleCat

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {K L : Type u} [CommRing E] [Field K] [Field L] [Algebra E K]
  [Algebra K L] (σ : K ≃ₐ[E] K) (σ' : L ≃+* L)
  (h : ∀ c, σ' (algebraMap K L c) = algebraMap K L (σ.toRingEquiv c))
  [FiniteDimensional K L] [IsGalois K L]

/-- **Finite Galois descent of isocrystals.** Scalar extension from `(K, σ)` to `(L, σ')` is an
equivalence of finite isocrystals with finite isocrystals with descent data. -/
-- The functor is exposed: the type of the lemma on morphisms depends on its object map.
@[expose] def galoisDescentEquivalence :
    FiniteIsocrystal.{u} σ ≌ FiniteGalDescentCat σ.toRingEquiv σ' h :=
  (linearizationEquivalence σ).trans (finiteGalDescentEquivalence σ.toRingEquiv σ' h)

/-- The object with descent data of an isocrystal is the scalar extension of its linearization, with
the action on the scalars. -/
@[simp] theorem galoisDescentEquivalence_functor_obj_obj (D : FiniteIsocrystal.{u} σ) :
    ((galoisDescentEquivalence σ σ' h).functor.obj D).obj =
      (GaloisDescentCat.extendScalarsFunctor
        (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h)
        (RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)).obj
          D.toFrobeniusModuleCat := (rfl)

/-- On morphisms, the equivalence is the scalar extension of the linearization. -/
@[simp] theorem galoisDescentEquivalence_functor_map_hom {D D' : FiniteIsocrystal.{u} σ}
    (f : D ⟶ D') :
    ((galoisDescentEquivalence σ σ' h).functor.map f).hom =
      (GaloisDescentCat.extendScalarsFunctor
        (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h)
        (RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)).map
          ((linearizationFunctor σ).map f) := (rfl)

/-- The linearization of the descended isocrystal is the invariant submodule with the restricted
operator. -/
def linearizationGaloisDescentInverseIso (M : FiniteGalDescentCat σ.toRingEquiv σ' h) :
    ((galoisDescentEquivalence σ σ' h).inverse.obj M).toFrobeniusModuleCat ≅
      M.obj.data.descend (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h) :=
  (ObjectProperty.ι _).mapIso ((linearizationEquivalence σ).counitIso.app
    ((finiteGalDescentEquivalence σ.toRingEquiv σ' h).inverse.obj M))

/-- The forward map is the counit of `linearizationEquivalence` at the descended module. -/
private theorem linearizationGaloisDescentInverseIso_hom
    (M : FiniteGalDescentCat σ.toRingEquiv σ' h) :
    (linearizationGaloisDescentInverseIso σ σ' h M).hom =
      ((linearizationEquivalence σ).counitIso.hom.app
        ((finiteGalDescentEquivalence σ.toRingEquiv σ' h).inverse.obj M)).hom := rfl

/-- The inverse map is the inverse counit of `linearizationEquivalence` at the descended module. -/
private theorem linearizationGaloisDescentInverseIso_inv
    (M : FiniteGalDescentCat σ.toRingEquiv σ' h) :
    (linearizationGaloisDescentInverseIso σ σ' h M).inv =
      ((linearizationEquivalence σ).counitIso.inv.app
        ((finiteGalDescentEquivalence σ.toRingEquiv σ' h).inverse.obj M)).hom := rfl

/-- The identification of the descended isocrystal with the invariant submodule is natural: the
inverse equivalence restricts an equivariant map to the invariant vectors. -/
@[reassoc]
theorem linearizationGaloisDescentInverseIso_hom_naturality
    {M N : FiniteGalDescentCat σ.toRingEquiv σ' h} (f : M ⟶ N) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).inverse.map f) ≫
        (linearizationGaloisDescentInverseIso σ σ' h N).hom =
      (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        M.obj.data.descendMap (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h) N.obj.data
          f.hom.hom f.hom.isEquivariant := by
  rw [linearizationGaloisDescentInverseIso_hom, linearizationGaloisDescentInverseIso_hom,
    ← linearizationEquivalence_functor_map_hom,
    ← finiteGaloisDescentEquivalence_inverse_map_hom
      (hτ := RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)]
  -- By the definition of `Equivalence.trans`, the inverse of `galoisDescentEquivalence` is the
  -- composite of the two inverse functors. The composites in the goal are the underlying maps of
  -- composites in the full subcategory (`ObjectProperty.FullSubcategory.comp_hom`).
  exact congrArg (·.hom) ((linearizationEquivalence σ).counitIso.hom.naturality
    ((finiteGalDescentEquivalence σ.toRingEquiv σ' h).inverse.map f))

/-- The linearization of a descended morphism is the restriction to the invariant vectors, read
through `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem linearizationFunctor_map_galoisDescentEquivalence_inverse_map
    {M N : FiniteGalDescentCat σ.toRingEquiv σ' h} (f : M ⟶ N) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).inverse.map f) =
      (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        M.obj.data.descendMap (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h) N.obj.data
            f.hom.hom f.hom.isEquivariant ≫
          (linearizationGaloisDescentInverseIso σ σ' h N).inv :=
  ((Iso.eq_comp_inv _).mpr (linearizationGaloisDescentInverseIso_hom_naturality σ σ' h f)).trans
    (Category.assoc _ _ _)

/-- The unit of finite Galois descent of isocrystals is the comparison `V ≅ (L ⊗ V)ᴳ`, read
through `linearizationGaloisDescentInverseIso`. -/
@[reassoc]
theorem linearizationFunctor_map_galoisDescentEquivalence_unitIso_hom_app
    (D : FiniteIsocrystal.{u} σ) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).unitIso.hom.app D) ≫
        (linearizationGaloisDescentInverseIso σ σ' h
          ((galoisDescentEquivalence σ σ' h).functor.obj D)).hom =
      (descendOfExtendScalarsIso (L ≃ₐ[K] L) (σ.toRingEquiv.algAutCongr σ' h)
        (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h) D.toFrobeniusModuleCat
          (RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)).hom := by
  rw [linearizationGaloisDescentInverseIso_hom, ← linearizationEquivalence_functor_map_hom]
  -- The left side is the underlying map of a composite in the full subcategory
  -- (`ObjectProperty.FullSubcategory.comp_hom`), for the composite equivalence.
  exact (congrArg (·.hom) (Equivalence.functor_map_trans_unit_app_comp_counit_app
    (linearizationEquivalence σ) (finiteGalDescentEquivalence σ.toRingEquiv σ' h) D)).trans
      (finiteGaloisDescentEquivalence_unitIso_hom_app_hom _ _ _)

/-- The inverse of the unit of finite Galois descent of isocrystals is the inverse of the
comparison `V ≅ (L ⊗ V)ᴳ`, read through `linearizationGaloisDescentInverseIso`. -/
@[reassoc]
theorem linearizationFunctor_map_galoisDescentEquivalence_unitIso_inv_app
    (D : FiniteIsocrystal.{u} σ) :
    (linearizationGaloisDescentInverseIso σ σ' h
          ((galoisDescentEquivalence σ σ' h).functor.obj D)).inv ≫
        (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).unitIso.inv.app D) =
      (descendOfExtendScalarsIso (L ≃ₐ[K] L) (σ.toRingEquiv.algAutCongr σ' h)
        (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h) D.toFrobeniusModuleCat
          (RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)).inv := by
  rw [linearizationGaloisDescentInverseIso_inv, ← linearizationEquivalence_functor_map_hom]
  -- As for the unit: the left side is the underlying map of a composite in the full subcategory.
  exact (congrArg (·.hom) (Equivalence.counitInv_app_comp_functor_map_trans_unitInv_app
    (linearizationEquivalence σ) (finiteGalDescentEquivalence σ.toRingEquiv σ' h) D)).trans
      (finiteGaloisDescentEquivalence_unitIso_inv_app_hom _ _ _)

/-- The counit of finite Galois descent of isocrystals is the comparison `L ⊗ Mᴳ ≅ M`, after the
scalar extension of `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem galoisDescentEquivalence_counitIso_hom_app_hom_hom
    (M : FiniteGalDescentCat σ.toRingEquiv σ' h) :
    ((galoisDescentEquivalence σ σ' h).counitIso.hom.app M).hom.hom =
      (extendScalars (algebraMap K L)
          (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h)).map
            (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        (M.obj.data.descendIso (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h)).hom := by
  rw [linearizationGaloisDescentInverseIso_hom,
    ← finiteGaloisDescentEquivalence_counitIso_hom_app_hom_hom
      (hτ := RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)]
  -- The right side is the underlying map of a composite of equivariant maps, where the functor
  -- acts on morphisms by `finiteGaloisDescentEquivalence_functor_map_hom`.
  exact congrArg (·.hom.hom) (Equivalence.trans_counit_app (linearizationEquivalence σ)
    (finiteGalDescentEquivalence σ.toRingEquiv σ' h) M)

/-- The inverse of the counit of finite Galois descent of isocrystals is the inverse of the
comparison `L ⊗ Mᴳ ≅ M`, before the scalar extension of `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem galoisDescentEquivalence_counitIso_inv_app_hom_hom
    (M : FiniteGalDescentCat σ.toRingEquiv σ' h) :
    ((galoisDescentEquivalence σ σ' h).counitIso.inv.app M).hom.hom =
      (M.obj.data.descendIso (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h)).inv ≫
        (extendScalars (algebraMap K L)
          (RingEquiv.algebraMap_comp_of_compat σ.toRingEquiv σ' h)).map
            (linearizationGaloisDescentInverseIso σ σ' h M).inv := by
  rw [linearizationGaloisDescentInverseIso_inv,
    ← finiteGaloisDescentEquivalence_counitIso_inv_app_hom_hom
      (hτ := RingEquiv.algAutCongr_smul_apply σ.toRingEquiv σ' h)]
  -- As for the counit: the right side is the underlying map of a composite of equivariant maps.
  exact congrArg (·.hom.hom) (Equivalence.trans_counitInv_app (linearizationEquivalence σ)
    (finiteGalDescentEquivalence σ.toRingEquiv σ' h) M)

end TauCeti.FiniteIsocrystal
