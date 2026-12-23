/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Category.FiniteIsocrystal.Linearization
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence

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

open CategoryTheory

universe u

namespace TauCeti.FiniteIsocrystal

section Trans

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (e : A ≌ B) (f : B ≌ C)

/-- The unit of a composite equivalence, read through the counit of the first one. -/
private theorem functor_map_trans_unitIso_hom_app_comp (X : A) :
    e.functor.map ((e.trans f).unitIso.hom.app X) ≫
        e.counitIso.hom.app (f.inverse.obj (f.functor.obj (e.functor.obj X))) =
      f.unitIso.hom.app (e.functor.obj X) := by
  simp

/-- The inverse unit of a composite equivalence, read through the counit of the first one. -/
private theorem counitIso_inv_app_comp_functor_map_trans (X : A) :
    e.counitIso.inv.app (f.inverse.obj (f.functor.obj (e.functor.obj X))) ≫
        e.functor.map ((e.trans f).unitIso.inv.app X) =
      f.unitIso.inv.app (e.functor.obj X) := by
  simp

/-- The counit of a composite equivalence in terms of the two counits. -/
private theorem trans_counitIso_hom_app (Z : C) :
    (e.trans f).counitIso.hom.app Z =
      f.functor.map (e.counitIso.hom.app (f.inverse.obj Z)) ≫ f.counitIso.hom.app Z := by
  simp

/-- The inverse counit of a composite equivalence in terms of the two inverse counits. -/
private theorem trans_counitIso_inv_app (Z : C) :
    (e.trans f).counitIso.inv.app Z =
      f.counitIso.inv.app Z ≫ f.functor.map (e.counitIso.inv.app (f.inverse.obj Z)) := by
  simp

end Trans

variable {E : Type*} {K L : Type u} [CommRing E] [Field K] [Field L] [Algebra E K]
  [Algebra K L] (σ : K ≃ₐ[E] K) (σ' : L ≃+* L)
  (h : ∀ c, σ' (algebraMap K L c) = algebraMap K L (σ.toRingEquiv c))

include h in
/-- The inclusion `K → L` intertwines `σ` and `σ'`, as an equality of ring homomorphisms. -/
theorem algebraMap_comp_toRingEquiv :
    (algebraMap K L).comp (σ.toRingEquiv : K →+* K) = (σ' : L →+* L).comp (algebraMap K L) :=
  RingHom.ext fun c ↦ (h c).symm

/-- The conjugate `σ' g σ'⁻¹` acts on `σ' a` as `σ'` after `g`. -/
theorem algAutCongr_smul_apply (g : L ≃ₐ[K] L) (a : L) :
    σ.toRingEquiv.algAutCongr σ' h g • σ' a = σ' (g • a) :=
  (RingEquiv.semiconj_algAutCongr _ _ h g a).symm

/-- Finite isocrystals over `(L, σ')` with descent data relative to `K`: finite difference modules
over `(L, σ')` with a semilinear action `ρ` of `Gal(L/K)` such that
`ρ (σ' g σ'⁻¹) ∘ Φ' = Φ' ∘ ρ g`. -/
abbrev GaloisDescentCat :=
  ((FrobeniusModuleCat.isFG (σ' : L →+* L)).inverseImage
    (FrobeniusModuleCat.GaloisDescentCat.forget (L ≃ₐ[K] L) K
      (σ.toRingEquiv.algAutCongr σ' h) σ')).FullSubcategory

variable [FiniteDimensional K L] [IsGalois K L]

/-- Galois descent of finite difference modules for the group `Gal(L/K)`, which acts on itself
through conjugation by `σ'`. -/
-- An abbreviation, so that the lemmas on `finiteGaloisDescentEquivalence` apply to it.
abbrev differenceModuleGaloisDescentEquivalence :
    (FrobeniusModuleCat.isFG (σ.toRingEquiv : K →+* K)).FullSubcategory ≌
      GaloisDescentCat σ σ' h :=
  FrobeniusModuleCat.finiteGaloisDescentEquivalence (algebraMap_comp_toRingEquiv σ σ' h)
    (algAutCongr_smul_apply σ σ' h)

/-- **Finite Galois descent of isocrystals.** Scalar extension from `(K, σ)` to `(L, σ')` is an
equivalence of finite isocrystals with finite isocrystals with descent data. -/
-- The functor is exposed: the type of the lemma on morphisms depends on its object map.
@[expose] def galoisDescentEquivalence : FiniteIsocrystal.{u} σ ≌ GaloisDescentCat σ σ' h :=
  (linearizationEquivalence σ).trans (differenceModuleGaloisDescentEquivalence σ σ' h)

/-- The object with descent data of an isocrystal is the scalar extension of its linearization, with
the action on the scalars. -/
@[simp] theorem galoisDescentEquivalence_functor_obj_obj (D : FiniteIsocrystal.{u} σ) :
    ((galoisDescentEquivalence σ σ' h).functor.obj D).obj =
      (FrobeniusModuleCat.GaloisDescentCat.extendScalarsFunctor
        (algebraMap_comp_toRingEquiv σ σ' h) (algAutCongr_smul_apply σ σ' h)).obj
          D.toFrobeniusModuleCat := (rfl)

/-- On morphisms, the equivalence is the scalar extension of the linearization. -/
@[simp] theorem galoisDescentEquivalence_functor_map_hom {D D' : FiniteIsocrystal.{u} σ}
    (f : D ⟶ D') :
    ((galoisDescentEquivalence σ σ' h).functor.map f).hom =
      (FrobeniusModuleCat.GaloisDescentCat.extendScalarsFunctor
        (algebraMap_comp_toRingEquiv σ σ' h) (algAutCongr_smul_apply σ σ' h)).map
          ((linearizationFunctor σ).map f) := (rfl)

/-- The linearization of the descended isocrystal is the invariant submodule with the restricted
operator. -/
def linearizationGaloisDescentInverseIso (M : GaloisDescentCat σ σ' h) :
    ((galoisDescentEquivalence σ σ' h).inverse.obj M).toFrobeniusModuleCat ≅
      M.obj.data.descend (σ := σ.toRingEquiv) (algebraMap_comp_toRingEquiv σ σ' h) :=
  (ObjectProperty.ι _).mapIso ((linearizationEquivalence σ).counitIso.app
    ((differenceModuleGaloisDescentEquivalence σ σ' h).inverse.obj M))

/-- The forward map is the counit of `linearizationEquivalence` at the descended module. -/
private theorem linearizationGaloisDescentInverseIso_hom (M : GaloisDescentCat σ σ' h) :
    (linearizationGaloisDescentInverseIso σ σ' h M).hom =
      ((linearizationEquivalence σ).counitIso.hom.app
        ((differenceModuleGaloisDescentEquivalence σ σ' h).inverse.obj M)).hom := rfl

/-- The inverse map is the inverse counit of `linearizationEquivalence` at the descended module. -/
private theorem linearizationGaloisDescentInverseIso_inv (M : GaloisDescentCat σ σ' h) :
    (linearizationGaloisDescentInverseIso σ σ' h M).inv =
      ((linearizationEquivalence σ).counitIso.inv.app
        ((differenceModuleGaloisDescentEquivalence σ σ' h).inverse.obj M)).hom := rfl

/-- The identification of the descended isocrystal with the invariant submodule is natural: the
inverse equivalence restricts an equivariant map to the invariant vectors. -/
@[reassoc]
theorem linearizationGaloisDescentInverseIso_hom_naturality {M N : GaloisDescentCat σ σ' h}
    (f : M ⟶ N) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).inverse.map f) ≫
        (linearizationGaloisDescentInverseIso σ σ' h N).hom =
      (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        M.obj.data.descendMap (σ := σ.toRingEquiv) (algebraMap_comp_toRingEquiv σ σ' h) N.obj.data
          f.hom.hom f.hom.isEquivariant := by
  rw [linearizationGaloisDescentInverseIso_hom, linearizationGaloisDescentInverseIso_hom,
    ← linearizationEquivalence_functor_map_hom,
    ← FrobeniusModuleCat.finiteGaloisDescentEquivalence_inverse_map_hom
      (hτ := algAutCongr_smul_apply σ σ' h)]
  -- By the definition of `Equivalence.trans`, the inverse of `galoisDescentEquivalence` is the
  -- composite of the two inverse functors. The composites in the goal are the underlying maps of
  -- composites in the full subcategory (`ObjectProperty.FullSubcategory.comp_hom`).
  exact congrArg (·.hom) ((linearizationEquivalence σ).counitIso.hom.naturality
    ((differenceModuleGaloisDescentEquivalence σ σ' h).inverse.map f))

/-- The linearization of a descended morphism is the restriction to the invariant vectors, read
through `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem linearizationFunctor_map_galoisDescentEquivalence_inverse_map
    {M N : GaloisDescentCat σ σ' h} (f : M ⟶ N) :
    (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).inverse.map f) =
      (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        M.obj.data.descendMap (σ := σ.toRingEquiv) (algebraMap_comp_toRingEquiv σ σ' h) N.obj.data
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
      (FrobeniusModuleCat.descendOfExtendScalarsIso (L ≃ₐ[K] L) (σ.toRingEquiv.algAutCongr σ' h)
        (algebraMap_comp_toRingEquiv σ σ' h) D.toFrobeniusModuleCat
          (algAutCongr_smul_apply σ σ' h)).hom := by
  rw [linearizationGaloisDescentInverseIso_hom, ← linearizationEquivalence_functor_map_hom]
  -- The left side is the underlying map of a composite in the full subcategory
  -- (`ObjectProperty.FullSubcategory.comp_hom`), for the composite equivalence.
  exact (congrArg (·.hom) (functor_map_trans_unitIso_hom_app_comp (linearizationEquivalence σ)
    (differenceModuleGaloisDescentEquivalence σ σ' h) D)).trans
      (FrobeniusModuleCat.finiteGaloisDescentEquivalence_unitIso_hom_app_hom _ _ _)

/-- The inverse of the unit of finite Galois descent of isocrystals is the inverse of the
comparison `V ≅ (L ⊗ V)ᴳ`, read through `linearizationGaloisDescentInverseIso`. -/
@[reassoc]
theorem linearizationFunctor_map_galoisDescentEquivalence_unitIso_inv_app
    (D : FiniteIsocrystal.{u} σ) :
    (linearizationGaloisDescentInverseIso σ σ' h
          ((galoisDescentEquivalence σ σ' h).functor.obj D)).inv ≫
        (linearizationFunctor σ).map ((galoisDescentEquivalence σ σ' h).unitIso.inv.app D) =
      (FrobeniusModuleCat.descendOfExtendScalarsIso (L ≃ₐ[K] L) (σ.toRingEquiv.algAutCongr σ' h)
        (algebraMap_comp_toRingEquiv σ σ' h) D.toFrobeniusModuleCat
          (algAutCongr_smul_apply σ σ' h)).inv := by
  rw [linearizationGaloisDescentInverseIso_inv, ← linearizationEquivalence_functor_map_hom]
  -- As for the unit: the left side is the underlying map of a composite in the full subcategory.
  exact (congrArg (·.hom) (counitIso_inv_app_comp_functor_map_trans (linearizationEquivalence σ)
    (differenceModuleGaloisDescentEquivalence σ σ' h) D)).trans
      (FrobeniusModuleCat.finiteGaloisDescentEquivalence_unitIso_inv_app_hom _ _ _)

/-- The counit of finite Galois descent of isocrystals is the comparison `L ⊗ Mᴳ ≅ M`, after the
scalar extension of `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem galoisDescentEquivalence_counitIso_hom_app_hom_hom (M : GaloisDescentCat σ σ' h) :
    ((galoisDescentEquivalence σ σ' h).counitIso.hom.app M).hom.hom =
      (FrobeniusModuleCat.extendScalars (algebraMap K L)
          (algebraMap_comp_toRingEquiv σ σ' h)).map
            (linearizationGaloisDescentInverseIso σ σ' h M).hom ≫
        (M.obj.data.descendIso (algebraMap_comp_toRingEquiv σ σ' h)).hom := by
  rw [linearizationGaloisDescentInverseIso_hom,
    ← FrobeniusModuleCat.finiteGaloisDescentEquivalence_counitIso_hom_app_hom_hom
      (hτ := algAutCongr_smul_apply σ σ' h)]
  -- The right side is the underlying map of a composite of equivariant maps, where the functor
  -- acts on morphisms by `finiteGaloisDescentEquivalence_functor_map_hom`.
  exact congrArg (·.hom.hom) (trans_counitIso_hom_app (linearizationEquivalence σ)
    (differenceModuleGaloisDescentEquivalence σ σ' h) M)

/-- The inverse of the counit of finite Galois descent of isocrystals is the inverse of the
comparison `L ⊗ Mᴳ ≅ M`, before the scalar extension of `linearizationGaloisDescentInverseIso`. -/
@[simp] theorem galoisDescentEquivalence_counitIso_inv_app_hom_hom (M : GaloisDescentCat σ σ' h) :
    ((galoisDescentEquivalence σ σ' h).counitIso.inv.app M).hom.hom =
      (M.obj.data.descendIso (algebraMap_comp_toRingEquiv σ σ' h)).inv ≫
        (FrobeniusModuleCat.extendScalars (algebraMap K L)
          (algebraMap_comp_toRingEquiv σ σ' h)).map
            (linearizationGaloisDescentInverseIso σ σ' h M).inv := by
  rw [linearizationGaloisDescentInverseIso_inv,
    ← FrobeniusModuleCat.finiteGaloisDescentEquivalence_counitIso_inv_app_hom_hom
      (hτ := algAutCongr_smul_apply σ σ' h)]
  -- As for the counit: the right side is the underlying map of a composite of equivariant maps.
  exact congrArg (·.hom.hom) (trans_counitIso_inv_app (linearizationEquivalence σ)
    (differenceModuleGaloisDescentEquivalence σ σ' h) M)

end TauCeti.FiniteIsocrystal
