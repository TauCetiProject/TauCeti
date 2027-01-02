/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive

import Mathlib.CategoryTheory.EqToHom
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Scalar extension of comodules

Let `C` be a coalgebra over a commutative semiring `R`, and let `A` be an
`R`-algebra. This file constructs scalar extension of the underlying-module functor on all
comodules:

```text
ComoduleCat R C ⥤ SemimoduleCat A,      M ↦ A ⊗[R] M.
```

When `A` is commutative, scalar extension also extends the coefficient coalgebra and retains
the coaction, giving a functor to `ComoduleCat A (A ⊗[R] C)`. It uses the unbundled
construction from `TauCeti.Algebra.Coalgebra.Comodule.BaseChange`.

No finiteness or bialgebra structure is needed for either construction.

## Main declarations

* `TauCeti.ComoduleCat.scalarExtensionFunctor`: scalar extension of underlying semimodules.
* `TauCeti.ComoduleCat.baseChange`: scalar extension of comodules and their coefficient coalgebra.
* `TauCeti.ComoduleCat.baseChangeCompCorestrictIso`: scalar extension commutes with corestriction,
  also after identifying the scalar extensions of the coalgebras with given coalgebras over `A`.
* `TauCeti.ComoduleCat.baseChangeSelfIso`: scalar extension from `R` to `R` is corestriction along
  `C ≃ R ⊗[R] C`.
* `TauCeti.ComoduleCat.baseChangeTowerIso`: scalar extension composes in stages.
* `TauCeti.ComoduleCat.faithful_baseChange`: scalar extension along a faithfully flat algebra is a
  faithful functor.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w x y v' y'

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

namespace ComoduleCat

section Semiring

variable (A : Type x) [Semiring A] [Algebra R A]

/-- Scalar extension of the underlying-module functor on comodules. -/
noncomputable def scalarExtensionFunctor :
    ComoduleCat.{u, v, w} R C ⥤ SemimoduleCat.{max x w} A where
  obj M := SemimoduleCat.of A (A ⊗[R] M)
  map f := SemimoduleCat.ofHom (f.toLinearMap.baseChange A)
  map_id M := by
    apply SemimoduleCat.hom_ext
    -- `SemimoduleCat.hom_ext` leaves the bundled map of an identity comodule morphism;
    -- reducing that wrapper exposes precisely the linear-map base-change identity.
    change (LinearMap.id : M →ₗ[R] M).baseChange A = LinearMap.id
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply SemimoduleCat.hom_ext
    -- As above, reduction turns composition of bundled comodule morphisms into composition
    -- of their underlying linear maps, where the base-change API applies.
    change (g.toLinearMap ∘ₗ f.toLinearMap).baseChange A =
      g.toLinearMap.baseChange A ∘ₗ f.toLinearMap.baseChange A
    exact LinearMap.baseChange_comp f.toLinearMap g.toLinearMap

/-- Scalar extension sends `M` to the semimodule `A ⊗[R] M`. -/
@[simp]
theorem scalarExtensionFunctor_obj (M : ComoduleCat.{u, v, w} R C) :
    (scalarExtensionFunctor R C A).obj M = SemimoduleCat.of A (A ⊗[R] M) :=
  (rfl)

/-- Scalar extension maps a comodule morphism to base change of its underlying linear map. -/
@[simp]
theorem scalarExtensionFunctor_map {M N : ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    (scalarExtensionFunctor R C A).map f =
      eqToHom (scalarExtensionFunctor_obj R C A M) ≫
        SemimoduleCat.ofHom (f.toLinearMap.baseChange A) ≫
          eqToHom (scalarExtensionFunctor_obj R C A N).symm :=
  (rfl)

end Semiring

section CommSemiring

variable (A : Type x) [CommSemiring A] [Algebra R A]

/-- Extend both the underlying module and the coefficient coalgebra of a bundled comodule. -/
-- Let typeclass synthesis compute the object carrier and its tensor-product module structure.
@[expose, implicit_reducible]
noncomputable def baseChange :
    ComoduleCat.{u, v, w} R C ⥤ ComoduleCat.{x, max x v, max x w} A (A ⊗[R] C) where
  obj M :=
    letI := Comodule.baseChange (R := R) (H := C) (M := M) A
    of A (A ⊗[R] C) (A ⊗[R] M)
  map f := Comodule.Hom.baseChange A f
  map_id M := Comodule.Hom.baseChange_id (R := R) (H := C) (M := M) A
  map_comp f g := Comodule.Hom.baseChange_comp A g f

/-- Base change equips the scalar-extended module with the base-changed coaction. -/
@[simp]
theorem baseChange_obj (M : ComoduleCat.{u, v, w} R C) :
    (baseChange R C A).obj M =
      (letI := Comodule.baseChange (R := R) (H := C) (M := M) A
       of A (A ⊗[R] C) (A ⊗[R] M)) :=
  (rfl)

/-- The coaction on a base-changed object is the base change of the original coaction. -/
@[simp]
theorem baseChange_obj_coact (M : ComoduleCat.{u, v, w} R C) :
    Comodule.coact (R := A) (C := A ⊗[R] C) (M := (baseChange R C A).obj M) =
      Comodule.baseChangeCoact (R := R) (H := C) (M := M) A :=
  Comodule.baseChange_coact (R := R) (H := C) (M := M) A

/-- The underlying linear map of a base-changed morphism is scalar extension of its
underlying linear map. -/
@[simp]
theorem baseChange_map_toLinearMap {M N : ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((baseChange R C A).map f).toLinearMap = f.toLinearMap.baseChange A :=
  Comodule.Hom.baseChange_toLinearMap A f

/-- On pure tensors, base change applies the original morphism to the module factor. -/
@[simp]
theorem baseChange_map_tmul {M N : ComoduleCat.{u, v, w} R C} (f : M ⟶ N) (a : A) (m : M) :
    hom A (A ⊗[R] C) ((baseChange R C A).map f) (a ⊗ₜ[R] m) =
      a ⊗ₜ[R] hom R C f m :=
  Comodule.Hom.baseChange_tmul A f a m

/-- Forgetting the base-changed coaction recovers scalar extension of underlying semimodules. -/
@[simp]
theorem baseChange_comp_forget₂ :
    baseChange R C A ⋙
        forget₂ (ComoduleCat.{x, max x v, max x w} A (A ⊗[R] C))
          (SemimoduleCat.{max x w} A) = scalarExtensionFunctor R C A := by
  apply CategoryTheory.Functor.hext
  case h_obj =>
    intro M
    rfl
  case h_map =>
    intro M N f
    apply heq_of_eq
    apply SemimoduleCat.hom_ext
    exact baseChange_map_toLinearMap R C A f

end CommSemiring

section Corestrict

variable {R C} {D : Type y} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  (A : Type x) [CommSemiring A] [Algebra R A]
  {C' : Type v'} [AddCommMonoid C'] [Module A C'] [Coalgebra A C']
  {D' : Type y'} [AddCommMonoid D'] [Module A D'] [Coalgebra A D']

/-- In the situation of `baseChangeCompCorestrictIso`, the two coactions on `A ⊗ M` agree. -/
private theorem coact_baseChange_corestrict (f : C →ₗc[R] D) (eC : A ⊗[R] C →ₗc[A] C')
    (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f))
    (M : ComoduleCat.{u, v, w} R C) :
    Comodule.coact (R := A) (C := D')
        (M := ((baseChange R C A ⋙ corestrict eC) ⋙ corestrict g).obj M) =
      Comodule.coact (R := A) (C := D')
        (M := (corestrict f ⋙ baseChange R D A ⋙ corestrict eD).obj M) := by
  let := Comodule.baseChange (R := R) (H := C) (M := M) A
  -- By `corestrict_obj` and `baseChange_obj`, which hold by definition, the coactions are iterated
  -- corestrictions on the module `A ⊗[R] M`.
  exact (Comodule.corestrictCoact_comp (M := A ⊗[R] M) eC g).symm.trans <|
    (congrArg (Comodule.corestrictCoact (M := A ⊗[R] M)) h).trans <|
      (Comodule.corestrictCoact_comp (M := A ⊗[R] M) _ eD).trans <|
        congrArg (fun ρ : Comodule A (A ⊗[R] D) (A ⊗[R] M) ↦
          letI := ρ
          Comodule.corestrictCoact (M := A ⊗[R] M) eD) (Comodule.baseChange_corestrict A f).symm

/-- Let `eC : A ⊗ C → C'` and `eD : A ⊗ D → D'` be coalgebra maps, for example identifications of
the scalar extensions of `C` and `D`, and let `g : C' → D'` be compatible with the scalar extension
of `f : C → D`. Then scalar extension, as a functor to comodules over `C'` and `D'`, carries
corestriction along `f` to corestriction along `g`. The components are identity maps. -/
noncomputable def baseChangeCompCorestrictIso (f : C →ₗc[R] D) (eC : A ⊗[R] C →ₗc[A] C')
    (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f)) :
    (baseChange.{u, v, w, x} R C A ⋙ corestrict eC) ⋙ corestrict g ≅
      corestrict f ⋙ baseChange R D A ⋙ corestrict eD :=
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv _ _ (LinearEquiv.refl A (A ⊗[R] M))
    (TensorProduct.map_refl_id_comp_of_eq (R₀ := A) (M := A ⊗[R] M)
      (coact_baseChange_corestrict A f eC eD g h M)))
    fun i ↦ Comodule.Hom.toLinearMap_injective <| by
    refine (toLinearMap_comp _ _ _ _).trans (.trans ?_ (toLinearMap_comp _ _ _ _).symm)
    -- By definition, the linear maps of the components are the identity, and `corestrict` keeps the
    -- linear maps of morphisms. So both composites are the scalar extension of `i`.
    exact (baseChange_map_toLinearMap R C A i).trans
      (baseChange_map_toLinearMap R D A ((corestrict f).map i)).symm

/-- The components of `baseChangeCompCorestrictIso` are the identity on the underlying modules. -/
@[simp]
theorem baseChangeCompCorestrictIso_hom_app_toLinearMap (f : C →ₗc[R] D)
    (eC : A ⊗[R] C →ₗc[A] C') (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f))
    (M : ComoduleCat.{u, v, w} R C) :
    ((baseChangeCompCorestrictIso A f eC eD g h).hom.app M).toLinearMap = LinearMap.id :=
  (rfl)

/-- The components of the inverse of `baseChangeCompCorestrictIso` are the identity on the
underlying modules. -/
@[simp]
theorem baseChangeCompCorestrictIso_inv_app_toLinearMap (f : C →ₗc[R] D)
    (eC : A ⊗[R] C →ₗc[A] C') (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f))
    (M : ComoduleCat.{u, v, w} R C) :
    ((baseChangeCompCorestrictIso A f eC eD g h).inv.app M).toLinearMap = LinearMap.id :=
  (rfl)

end Corestrict

section Tower

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The identification `R ⊗[R] M ≃ M` is compatible with the coactions over `R ⊗[R] C`. -/
private theorem map_lid_comp_coact_baseChange (M : Type*) [AddCommMonoid M] [Module R M]
    [Comodule R C M] :
    letI := Comodule.baseChange (R := R) (H := C) (M := M) R
    letI := Comodule.Corestrict (M := M) (Coalgebra.TensorProduct.lid R C).symm.toCoalgHom
    TensorProduct.map (TensorProduct.lid R M).toLinearMap .id ∘ₗ
        Comodule.coact (R := R) (C := R ⊗[R] C) (M := R ⊗[R] M) =
      Comodule.coact (R := R) (C := R ⊗[R] C) (M := M) ∘ₗ (TensorProduct.lid R M).toLinearMap := by
  refine TensorProduct.ext' fun r m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
    Comodule.baseChange_coact, Comodule.baseChangeCoact_tmul, Comodule.corestrict_coact_apply]
  induction Comodule.coact (R := R) (C := C) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
  | tmul n c => simp [TensorProduct.smul_tmul']

/-- Scalar extension from `R` to `R` is corestriction along the isomorphism `C ≃ R ⊗[R] C`. The
components are the identifications `R ⊗[R] M ≃ M`. -/
noncomputable def baseChangeSelfIso : baseChange.{u, v, max u w, u} R C R ≅
    corestrict (Coalgebra.TensorProduct.lid R C).symm.toCoalgHom :=
  -- By definition, the values of the two functors at `M` are the comodules `R ⊗[R] M` and `M`.
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv _ _ (TensorProduct.lid R M)
    (map_lid_comp_coact_baseChange R C M)) fun {M N} g ↦ Comodule.Hom.toLinearMap_injective <| by
      refine (toLinearMap_comp _ _ _ _).trans (.trans ?_ (toLinearMap_comp _ _ _ _).symm)
      have h : (TensorProduct.lid R N).toLinearMap ∘ₗ g.toLinearMap.baseChange R =
          g.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap :=
        TensorProduct.ext' fun r m ↦ by simp
      exact (congrArg _ (baseChange_map_toLinearMap R C R g)).trans h

variable {R C} in
/-- The components of `baseChangeSelfIso` are the identifications `R ⊗[R] M ≃ M`. -/
@[simp]
theorem baseChangeSelfIso_hom_app_toLinearMap (M : ComoduleCat.{u, v, max u w} R C) :
    ((baseChangeSelfIso.{u, v, w} R C).hom.app M).toLinearMap =
      (TensorProduct.lid R M).toLinearMap :=
  (rfl)

variable {R C} in
/-- The components of the inverse of `baseChangeSelfIso` are the identifications
`M ≃ R ⊗[R] M`. -/
@[simp]
theorem baseChangeSelfIso_inv_app_toLinearMap (M : ComoduleCat.{u, v, max u w} R C) :
    ((baseChangeSelfIso.{u, v, w} R C).inv.app M).toLinearMap =
      (TensorProduct.lid R M).symm.toLinearMap :=
  (rfl)

variable (A : Type x) [CommSemiring A] [Algebra R A] (B : Type y) [CommSemiring B] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

open TensorProduct.AlgebraTensorModule (cancelBaseChange)

/-- The identification `B ⊗[R] M ≃ B ⊗[A] (A ⊗[R] M)` is compatible with the coactions over
`B ⊗[R] C`. -/
private theorem map_cancelBaseChange_symm_comp_coact_baseChange (M : Type*) [AddCommMonoid M]
    [Module R M] [Comodule R C M] :
    letI := Comodule.baseChange (R := R) (H := C) (M := M) A
    letI := Comodule.baseChange (R := R) (H := C) (M := M) B
    letI := Comodule.baseChange (R := A) (H := A ⊗[R] C) (M := A ⊗[R] M) B
    letI := Comodule.Corestrict (M := B ⊗[A] (A ⊗[R] M))
      (Coalgebra.TensorProduct.cancelBaseChange R A B B C).toCoalgHom
    TensorProduct.map (cancelBaseChange R A B B M).symm.toLinearMap .id ∘ₗ
        Comodule.coact (R := B) (C := B ⊗[R] C) (M := B ⊗[R] M) =
      Comodule.coact (R := B) (C := B ⊗[R] C) (M := B ⊗[A] (A ⊗[R] M)) ∘ₗ
        (cancelBaseChange R A B B M).symm.toLinearMap := by
  let := Comodule.baseChange (R := R) (H := C) (M := M) A
  let := Comodule.baseChange (R := R) (H := C) (M := M) B
  let := Comodule.baseChange (R := A) (H := A ⊗[R] C) (M := A ⊗[R] M) B
  refine TensorProduct.AlgebraTensorModule.ext fun b m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, Comodule.baseChangeCoact_tmul,
    Comodule.baseChange_coact, Comodule.corestrict_coact_apply]
  induction Comodule.coact (R := R) (C := C) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul n c => simp

/-- **Scalar extension composes in stages.** For a tower `R → A → B` and a coalgebra `C`, scalar
extension from `R` to `B` is scalar extension from `R` to `A` and then to `B`, after the
identification of `B ⊗[A] (A ⊗[R] C)` with `B ⊗[R] C`. The components are the identifications
`B ⊗[R] M ≃ B ⊗[A] (A ⊗[R] M)`. -/
noncomputable def baseChangeTowerIso : baseChange.{u, v, max x w, y} R C B ≅
    (baseChange.{u, v, max x w, x} R C A ⋙ baseChange A (A ⊗[R] C) B) ⋙ corestrict
      (Coalgebra.TensorProduct.cancelBaseChange R A B B C).toCoalgHom :=
  -- By definition, the values of the two functors at `M` are the comodules `B ⊗[R] M` and
  -- `B ⊗[A] (A ⊗[R] M)`.
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv _ _ (cancelBaseChange R A B B M).symm
    (map_cancelBaseChange_symm_comp_coact_baseChange R C A B M)) fun {M N} g ↦
      Comodule.Hom.toLinearMap_injective <| by
        refine (toLinearMap_comp _ _ _ _).trans (.trans ?_ (toLinearMap_comp _ _ _ _).symm)
        have h : (cancelBaseChange R A B B N).symm.toLinearMap ∘ₗ g.toLinearMap.baseChange B =
            (g.toLinearMap.baseChange A).baseChange B ∘ₗ
              (cancelBaseChange R A B B M).symm.toLinearMap :=
          TensorProduct.AlgebraTensorModule.ext fun b m ↦ by simp
        refine (congrArg _ (baseChange_map_toLinearMap R C B g)).trans (h.trans ?_)
        exact congrArg (· ∘ₗ _) ((congrArg (LinearMap.baseChange B)
          (baseChange_map_toLinearMap R C A g).symm).trans
            (baseChange_map_toLinearMap A (A ⊗[R] C) B _).symm)

variable {R C}

/-- The components of `baseChangeTowerIso` are the identifications
`B ⊗[R] M ≃ B ⊗[A] (A ⊗[R] M)`. -/
@[simp]
theorem baseChangeTowerIso_hom_app_toLinearMap (M : ComoduleCat.{u, v, max x w} R C) :
    ((baseChangeTowerIso.{u, v, w} R C A B).hom.app M).toLinearMap =
      (cancelBaseChange R A B B M).symm.toLinearMap :=
  (rfl)

/-- The components of the inverse of `baseChangeTowerIso` are the identifications
`B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
@[simp]
theorem baseChangeTowerIso_inv_app_toLinearMap (M : ComoduleCat.{u, v, max x w} R C) :
    ((baseChangeTowerIso.{u, v, w} R C A B).inv.app M).toLinearMap =
      (cancelBaseChange R A B B M).toLinearMap :=
  (rfl)

end Tower

section CommRing

/-- Scalar extension of comodules is an additive functor. -/
instance additive_baseChange (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (A : Type x) [CommRing A] [Algebra R A] :
    (baseChange.{u, v, w, x} R C A).Additive where
  map_add {_ _ f g} := Comodule.Hom.toLinearMap_injective <| by
    simp only [baseChange_map_toLinearMap, toLinearMap_add, LinearMap.baseChange_add]

/-- Scalar extension of comodules along a faithfully flat algebra is a faithful functor. -/
instance faithful_baseChange (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (A : Type x) [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A] :
    (baseChange.{u, v, w, x} R C A).Faithful where
  map_injective {M N} f g h := by
    exact Comodule.Hom.baseChange_injective (R := R) (H := C) (M := M) (N := N) A h

end CommRing

end ComoduleCat

end TauCeti
