/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of finite comodules

Let `C` be a coalgebra over a commutative semiring `R`, and let `A` be a commutative `R`-algebra.
Scalar extension sends a finite `C`-comodule `M` to the finite comodule `A ⊗[R] M` over the
coalgebra `A ⊗[R] C`, and a morphism `f` to `id ⊗ f`. This is the restriction of
`TauCeti.ComoduleCat.baseChange` to finite comodules. For rings `R` and `A`, with `A` faithfully
flat over `R`, the functor is faithful. This applies to every nonzero algebra over a field. If `C`
is a bialgebra, the functor is monoidal: the comparisons are the canonical equivalences
`A ⊗[R] R ≃ A` and `A ⊗[R] (M ⊗[R] N) ≃ (A ⊗[R] M) ⊗[A] (A ⊗[R] N)`.

## Main definitions

* `TauCeti.FGComoduleCat.baseChange`: the scalar extension of finite comodules as a functor.
* `TauCeti.FGComoduleCat.baseChangeCompForget₂Iso`: scalar extension followed by the functor that
  forgets the coaction is `TauCeti.FGComoduleCat.scalarExtensionFunctor`.
* `TauCeti.FGComoduleCat.corestrictCompBaseChangeIso`: scalar extension commutes with corestriction.
* `TauCeti.FGComoduleCat.baseChangeCompCorestrictIso`: scalar extension commutes with corestriction,
  also after identifying the scalar extensions of the coalgebras with given coalgebras over `A`.
* `TauCeti.FGComoduleCat.baseChangeSelfIso`: scalar extension from `R` to `R` is corestriction along
  `C ≃ R ⊗[R] C`.
* `TauCeti.FGComoduleCat.baseChangeTowerIso`: for a bialgebra, scalar extension composes in stages.
* `TauCeti.FGComoduleCat.instMonoidalBaseChange`: its monoidal structure for a bialgebra.

## Main results

* `TauCeti.FGComoduleCat.baseChange_comp_incl`: compatibility with the inclusion into all comodules.
* `TauCeti.FGComoduleCat.baseChange_map_hom` and
  `TauCeti.FGComoduleCat.baseChange_map_toLinearMap`: the value on morphisms.
* `TauCeti.FGComoduleCat.additive_baseChange`: additivity for rings.
* `TauCeti.FGComoduleCat.faithful_baseChange`: faithfulness for a faithfully flat algebra.
* `TauCeti.FGComoduleCat.baseChange_ε_toLinearMap`, `baseChange_η_toLinearMap`,
  `baseChange_μ_toLinearMap` and `baseChange_δ_toLinearMap`: the unit and tensor comparisons.

## References

* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*
  (Cambridge University Press, 2017), Chapter 4 §i, Corollary 4.34 and Exercise 4-4.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u v w x y v' y'

namespace FGComoduleCat

section CommSemiring

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (A : Type x) [CommSemiring A] [Algebra R A]

/-- Scalar extension of finite comodules. It sends `M` to `A ⊗[R] M`, a finite comodule over
the coalgebra `A ⊗[R] C`, and a morphism `f` to `id ⊗ f`. -/
-- The body is exposed for the same reason as that of `ComoduleCat.baseChange`: the statements about
-- pure tensors use that the carrier of the extended comodule is `A ⊗[R] M`.
@[expose, implicit_reducible]
noncomputable def baseChange :
    FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] C) :=
  (ComoduleCat.isFG (R := A) (C := A ⊗[R] C)).lift
    (incl (R := R) (C := C) ⋙ ComoduleCat.baseChange R C A) fun M ↦ by
      have : Module.Finite R M.obj := M.property
      -- The carrier of the base-changed comodule is `A ⊗[R] M` by definition.
      change Module.Finite A (A ⊗[R] M.obj)
      infer_instance

/-- Scalar extension of finite comodules is the restriction of scalar extension of comodules. -/
theorem baseChange_comp_incl :
    baseChange.{u, v, w, x} R C A ⋙ incl = incl ⋙ ComoduleCat.baseChange R C A :=
  (rfl)

/-- The comodule underlying the scalar extension of a finite comodule. -/
@[simp]
theorem baseChange_obj_obj (M : FGComoduleCat.{u, v, w} R C) :
    ((baseChange R C A).obj M).obj = (ComoduleCat.baseChange R C A).obj M.obj :=
  (rfl)

/-- The comodule morphism underlying the scalar extension of a morphism of finite comodules. -/
@[simp]
theorem baseChange_map_hom {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((baseChange R C A).map f).hom = (ComoduleCat.baseChange R C A).map f.hom :=
  (rfl)

/-- The linear map underlying the scalar extension of `f` is the scalar extension of the linear map
underlying `f`. -/
theorem baseChange_map_toLinearMap {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((baseChange R C A).map f).hom.toLinearMap = f.hom.toLinearMap.baseChange A :=
  ComoduleCat.baseChange_map_toLinearMap R C A f.hom

/-- Forgetting the coaction of the scalar extension of a finite comodule gives the scalar extension
of the underlying semimodule. The components are the identifications of both sides with
`A ⊗[R] M`. -/
noncomputable def baseChangeCompForget₂Iso :
    baseChange.{u, v, w, x} R C A ⋙
        forget₂ (FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] C)) (SemimoduleCat.{max x w} A) ≅
      scalarExtensionFunctor R C A :=
  NatIso.ofComponents (fun M ↦ (eqToIso (scalarExtensionFunctor_obj R C A M)).symm)
    fun {M N} f ↦ by
      rw [scalarExtensionFunctor_map]
      simp

/-- The components of `baseChangeCompForget₂Iso` are the identifications with `A ⊗[R] M`. -/
@[simp]
theorem baseChangeCompForget₂Iso_hom_app (M : FGComoduleCat.{u, v, w} R C) :
    (baseChangeCompForget₂Iso R C A).hom.app M =
      eqToHom (scalarExtensionFunctor_obj R C A M).symm :=
  (rfl)

/-- The inverse components of `baseChangeCompForget₂Iso` are the identifications with
`A ⊗[R] M`. -/
@[simp]
theorem baseChangeCompForget₂Iso_inv_app (M : FGComoduleCat.{u, v, w} R C) :
    (baseChangeCompForget₂Iso R C A).inv.app M = eqToHom (scalarExtensionFunctor_obj R C A M) :=
  (rfl)

end CommSemiring

section Corestrict

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type y} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  (A : Type x) [CommSemiring A] [Algebra R A]

/-- Corestriction along `f` followed by scalar extension is scalar extension followed by
corestriction along the scalar extension of `f`. The components are identity maps. -/
noncomputable def corestrictCompBaseChangeIso (f : C →ₗc[R] D) :
    corestrict.{u, v, y, w} f ⋙ baseChange R D A ≅
      baseChange R C A ⋙ corestrict (Coalgebra.TensorProduct.map (.id A A) f) :=
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv (LinearEquiv.refl A (A ⊗[R] M)) <| by
    -- Both comodules have carrier `A ⊗[R] M` by definition, and their comodule structures are the
    -- two sides of `Comodule.baseChange_corestrict`.
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := A) (C₀ := A ⊗[R] D) (M := A ⊗[R] M)
      (congrArg (fun ρ : Comodule A (A ⊗[R] D) (A ⊗[R] M) ↦ ρ.coact)
        (Comodule.baseChange_corestrict (M := M) A f))) fun g ↦ hom_ext_toLinearMap <| by
    refine (toLinearMap_comp _ _).trans (.trans ?_ (toLinearMap_comp _ _).symm)
    -- Both composites are the scalar extension of `g` composed with an identity. The lemma
    -- `isoOfLinearEquiv_hom_toLinearMap` does not rewrite here, because the carriers of the four
    -- objects are `A ⊗[R] M` only by definition. So the `exact` uses that by definition the linear
    -- map of `isoOfLinearEquiv (LinearEquiv.refl _ _)` is the identity and that corestriction
    -- preserves linear maps.
    exact (congrArg (LinearMap.id ∘ₗ ·)
      (baseChange_map_toLinearMap R D A ((corestrict f).map g))).trans
        (congrArg (· ∘ₗ LinearMap.id) (baseChange_map_toLinearMap R C A g)).symm

/-- The components of `corestrictCompBaseChangeIso` are the identity on the underlying modules. -/
@[simp]
theorem corestrictCompBaseChangeIso_hom_app_toLinearMap (f : C →ₗc[R] D)
    (M : FGComoduleCat.{u, v, w} R C) :
    ((corestrictCompBaseChangeIso A f).hom.app M).hom.toLinearMap = LinearMap.id :=
  isoOfLinearEquiv_hom_toLinearMap _ _

/-- The components of the inverse of `corestrictCompBaseChangeIso` are the identity on the
underlying modules. -/
@[simp]
theorem corestrictCompBaseChangeIso_inv_app_toLinearMap (f : C →ₗc[R] D)
    (M : FGComoduleCat.{u, v, w} R C) :
    ((corestrictCompBaseChangeIso A f).inv.app M).hom.toLinearMap = LinearMap.id :=
  isoOfLinearEquiv_inv_toLinearMap _ _

variable {C' : Type v'} [AddCommMonoid C'] [Module A C'] [Coalgebra A C']
  {D' : Type y'} [AddCommMonoid D'] [Module A D'] [Coalgebra A D']

/-- Let `eC : A ⊗ C → C'` and `eD : A ⊗ D → D'` be coalgebra maps, for example identifications of
the scalar extensions of `C` and `D`, and let `g : C' → D'` be compatible with the scalar extension
of `f : C → D`. Then scalar extension, as a functor to comodules over `C'` and `D'`, carries
corestriction along `f` to corestriction along `g`. The components are identity maps. This is the
restriction of `TauCeti.ComoduleCat.baseChangeCompCorestrictIso` to finite comodules. -/
noncomputable def baseChangeCompCorestrictIso (f : C →ₗc[R] D) (eC : A ⊗[R] C →ₗc[A] C')
    (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f)) :
    (baseChange.{u, v, w, x} R C A ⋙ corestrict eC) ⋙ corestrict g ≅
      corestrict f ⋙ baseChange R D A ⋙ corestrict eD :=
  -- Both functors are the restrictions of the functors on all comodules, by `baseChange_obj_obj`,
  -- `baseChange_map_hom`, `corestrict_obj_obj` and `corestrict_map_hom`, which hold by definition.
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _
      ((ComoduleCat.baseChangeCompCorestrictIso A f eC eD g h).app M.obj))
    fun i ↦ ObjectProperty.hom_ext _
      ((ComoduleCat.baseChangeCompCorestrictIso A f eC eD g h).hom.naturality i.hom)

/-- The components of `baseChangeCompCorestrictIso` are the identity on the underlying modules. -/
@[simp]
theorem baseChangeCompCorestrictIso_hom_app_toLinearMap (f : C →ₗc[R] D)
    (eC : A ⊗[R] C →ₗc[A] C') (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f))
    (M : FGComoduleCat.{u, v, w} R C) :
    ((baseChangeCompCorestrictIso A f eC eD g h).hom.app M).hom.toLinearMap = LinearMap.id :=
  ComoduleCat.baseChangeCompCorestrictIso_hom_app_toLinearMap A f eC eD g h M.obj

/-- The components of the inverse of `baseChangeCompCorestrictIso` are the identity on the
underlying modules. -/
@[simp]
theorem baseChangeCompCorestrictIso_inv_app_toLinearMap (f : C →ₗc[R] D)
    (eC : A ⊗[R] C →ₗc[A] C') (eD : A ⊗[R] D →ₗc[A] D') (g : C' →ₗc[A] D')
    (h : g.comp eC = eD.comp (Coalgebra.TensorProduct.map (.id A A) f))
    (M : FGComoduleCat.{u, v, w} R C) :
    ((baseChangeCompCorestrictIso A f eC eD g h).inv.app M).hom.toLinearMap = LinearMap.id :=
  ComoduleCat.baseChangeCompCorestrictIso_inv_app_toLinearMap A f eC eD g h M.obj

end Corestrict

section Tower

variable (R : Type u) [CommSemiring R]

section Coalgebra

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
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv (TensorProduct.lid R M)
    (map_lid_comp_coact_baseChange R C M)) fun {M N} g ↦ hom_ext_toLinearMap <| by
      refine (toLinearMap_comp _ _).trans (.trans ?_ (toLinearMap_comp _ _).symm)
      have h : (TensorProduct.lid R N).toLinearMap ∘ₗ g.hom.toLinearMap.baseChange R =
          g.hom.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap :=
        TensorProduct.ext' fun r m ↦ by simp
      exact (congrArg _ (baseChange_map_toLinearMap R C R g)).trans h

variable {R C}

/-- The components of `baseChangeSelfIso` are the identifications `R ⊗[R] M ≃ M`. -/
@[simp]
theorem baseChangeSelfIso_hom_app_toLinearMap (M : FGComoduleCat.{u, v, max u w} R C) :
    ((baseChangeSelfIso.{u, v, w} R C).hom.app M).hom.toLinearMap =
      (TensorProduct.lid R M).toLinearMap :=
  isoOfLinearEquiv_hom_toLinearMap _ _

/-- The components of the inverse of `baseChangeSelfIso` are the identifications
`M ≃ R ⊗[R] M`. -/
@[simp]
theorem baseChangeSelfIso_inv_app_toLinearMap (M : FGComoduleCat.{u, v, max u w} R C) :
    ((baseChangeSelfIso.{u, v, w} R C).inv.app M).hom.toLinearMap =
      (TensorProduct.lid R M).symm.toLinearMap :=
  isoOfLinearEquiv_inv_toLinearMap _ _

end Coalgebra

variable (C : Type v) [Semiring C] [Bialgebra R C]
  (A : Type x) [CommSemiring A] [Algebra R A] (B : Type y) [CommSemiring B] [Algebra R B]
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
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R A C B).toBialgHom.toCoalgHom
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

/-- **Scalar extension composes in stages.** For a tower `R → A → B` and a bialgebra `C`, scalar
extension from `R` to `B` is scalar extension from `R` to `A` and then to `B`, after the
identification of `B ⊗[A] (A ⊗[R] C)` with `B ⊗[R] C`. The components are the identifications
`B ⊗[R] M ≃ B ⊗[A] (A ⊗[R] M)`. -/
noncomputable def baseChangeTowerIso : baseChange.{u, v, max x w, y} R C B ≅
    (baseChange.{u, v, max x w, x} R C A ⋙ baseChange A (A ⊗[R] C) B) ⋙ corestrict
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R A C B).toBialgHom.toCoalgHom :=
  -- By definition, the values of the two functors at `M` are the comodules `B ⊗[R] M` and
  -- `B ⊗[A] (A ⊗[R] M)`.
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv (cancelBaseChange R A B B M).symm
    (map_cancelBaseChange_symm_comp_coact_baseChange R C A B M)) fun {M N} g ↦
      hom_ext_toLinearMap <| by
        refine (toLinearMap_comp _ _).trans (.trans ?_ (toLinearMap_comp _ _).symm)
        have h : (cancelBaseChange R A B B N).symm.toLinearMap ∘ₗ g.hom.toLinearMap.baseChange B =
            (g.hom.toLinearMap.baseChange A).baseChange B ∘ₗ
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
theorem baseChangeTowerIso_hom_app_toLinearMap (M : FGComoduleCat.{u, v, max x w} R C) :
    ((baseChangeTowerIso.{u, v, w} R C A B).hom.app M).hom.toLinearMap =
      (cancelBaseChange R A B B M).symm.toLinearMap :=
  isoOfLinearEquiv_hom_toLinearMap _ _

/-- The components of the inverse of `baseChangeTowerIso` are the identifications
`B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
@[simp]
theorem baseChangeTowerIso_inv_app_toLinearMap (M : FGComoduleCat.{u, v, max x w} R C) :
    ((baseChangeTowerIso.{u, v, w} R C A B).inv.app M).hom.toLinearMap =
      (cancelBaseChange R A B B M).toLinearMap :=
  isoOfLinearEquiv_inv_toLinearMap _ _

end Tower

/-- Scalar extension of finite comodules is an additive functor. -/
instance additive_baseChange (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (A : Type x) [CommRing A] [Algebra R A] :
    (baseChange.{u, v, w, x} R C A).Additive :=
  inferInstanceAs ((ComoduleCat.isFG (R := A) (C := A ⊗[R] C)).lift _ _).Additive

/-- Scalar extension of finite comodules along a faithfully flat algebra is a faithful functor. -/
instance faithful_baseChange (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (A : Type x) [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A] :
    (baseChange.{u, v, w, x} R C A).Faithful :=
  inferInstanceAs ((ComoduleCat.isFG (R := A) (C := A ⊗[R] C)).lift _ _).Faithful

section Monoidal

open TensorProduct.AlgebraTensorModule

variable (R : Type u) [CommSemiring R] (H : Type v) [Semiring H] [Bialgebra R H]
variable (A : Type u) [CommSemiring A] [Algebra R A]

/-- **Scalar extension of finite comodules over a bialgebra is monoidal.** -/
noncomputable instance instMonoidalBaseChange : (baseChange.{u, v, u, u} R H A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (isoOfLinearEquiv (M := (baseChange R H A).obj (𝟙_ _)) (N := 𝟙_ _)
        (TensorProduct.AlgebraTensorModule.rid R A A)
        (Comodule.map_coact_rid_baseChange (R := R) (H := H) A)).symm
      μIso M N := (isoOfLinearEquiv (M := (baseChange R H A).obj (M ⊗ N))
        (N := (baseChange R H A).obj M ⊗ (baseChange R H A).obj N) (distribBaseChange R A M N)
        (Comodule.map_coact_distribBaseChange (R := R) (H := H) (M := M) (N := N) A)).symm
      -- After `toLinearMap_comp` and the `toLinearMap` lemmas, the comparisons are the inverse
      -- linear equivalences by definition, and each law is a lemma on `distribBaseChange`.
      μIso_hom_natural_left f N := hom_ext_toLinearMap <| by
        have h := distribBaseChange_symm_comp_map_baseChange (A := A) f.hom.toLinearMap
          (LinearMap.id : N →ₗ[R] N)
        rw [LinearMap.baseChange_id] at h
        simp only [toLinearMap_comp, whiskerRight_toLinearMap, baseChange_map_toLinearMap]
        exact h
      μIso_hom_natural_right M f := hom_ext_toLinearMap <| by
        have h := distribBaseChange_symm_comp_map_baseChange (A := A) (LinearMap.id : M →ₗ[R] M)
          f.hom.toLinearMap
        rw [LinearMap.baseChange_id] at h
        simp only [toLinearMap_comp, whiskerLeft_toLinearMap, baseChange_map_toLinearMap]
        exact h
      associativity M N P := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, associator_hom_toLinearMap, baseChange_map_toLinearMap]
        exact TensorProduct.ext_threefold fun x y z ↦
          baseChange_assoc_distribBaseChange_symm_tmul x y z
      left_unitality M := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, leftUnitor_hom_toLinearMap, baseChange_map_toLinearMap]
        refine TensorProduct.ext' fun a x ↦ ?_
        have h := congrArg (a • ·) (baseChange_lid_distribBaseChange_symm_one_tmul (R := R) x)
        simp only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
        exact h.symm
      right_unitality M := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, rightUnitor_hom_toLinearMap, baseChange_map_toLinearMap]
        refine TensorProduct.ext' fun x a ↦ ?_
        have h := congrArg (a • ·) (baseChange_rid_distribBaseChange_symm_tmul_one (R := R) x)
        simp only [← map_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one] at h
        exact h.symm }

/-- The unit comparison of scalar extension is `a ↦ a ⊗ 1`. -/
@[simp]
theorem baseChange_ε_toLinearMap :
    (Functor.LaxMonoidal.ε (baseChange.{u, v, u, u} R H A)).hom.toLinearMap =
      (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap :=
  (rfl)

/-- The inverse unit comparison of scalar extension is `a ⊗ r ↦ r • a`. -/
@[simp]
theorem baseChange_η_toLinearMap :
    (Functor.OplaxMonoidal.η (baseChange.{u, v, u, u} R H A)).hom.toLinearMap =
      (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap :=
  (rfl)

/-- The tensor comparison of scalar extension is the inverse of `distribBaseChange`. -/
@[simp]
theorem baseChange_μ_toLinearMap (M N : FGComoduleCat.{u, v, u} R H) :
    (Functor.LaxMonoidal.μ (baseChange R H A) M N).hom.toLinearMap =
      (distribBaseChange R A M N).symm.toLinearMap :=
  (rfl)

/-- The inverse tensor comparison of scalar extension is `distribBaseChange`. -/
@[simp]
theorem baseChange_δ_toLinearMap (M N : FGComoduleCat.{u, v, u} R H) :
    (Functor.OplaxMonoidal.δ (baseChange R H A) M N).hom.toLinearMap =
      (distribBaseChange R A M N).toLinearMap :=
  (rfl)

end Monoidal

end FGComoduleCat

end TauCeti
