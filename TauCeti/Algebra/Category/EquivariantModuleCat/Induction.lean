/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
import TauCeti.Algebra.Algebra.SMulDistribClass
public import Mathlib.GroupTheory.Index

/-!
# Induction and restriction of equivariant modules

Let `φ : G →* H` be a homomorphism of monoids, and let `G` and `H` act on a ring `A` such that `g`
acts as `φ g`. An `H`-equivariant `A`-module is a `G`-equivariant one by restriction along `φ`. This
file constructs the left adjoint of restriction, the induction `X ↦ A{H} ⊗_{A{G}} X` along the map
of the skew monoid algebras. If `A` is a field and `φ` is a homomorphism of finite groups, this is
Frobenius reciprocity for semilinear representations.

The right adjoint of restriction to a submonoid is the coinduction `TauCeti.SemilinearCoind`, with
`TauCeti.SemilinearCoind.liftEquiv` as its reciprocity.

## Main definitions

* `TauCeti.EquivariantModuleCat.restrict`: restriction along `φ`, with the identity map
  `TauCeti.EquivariantModuleCat.restrictAddEquiv`.
* `TauCeti.EquivariantModuleCat.restrictCompIso`: restriction along `φ` is the restriction of
  scalars along `A{G} → A{H}`.
* `TauCeti.EquivariantModuleCat.induce` and `TauCeti.EquivariantModuleCat.induceAdjunction`:
  induction along `φ` is left adjoint to restriction.
* `TauCeti.EquivariantModuleCat.induceAddEquiv` and `TauCeti.EquivariantModuleCat.induceCompIso`:
  the identification of the induction with `A{H} ⊗_{A{G}} X`.

## Main results

* `TauCeti.EquivariantModuleCat.restrictAddEquiv_induceAdjunction_unit` and
  `TauCeti.EquivariantModuleCat.induceAdjunction_counit_app_induceMk`: the unit of the adjunction is
  `x ↦ 1 ⊗ x`, and the counit sends `1 ⊗ y` to `y`.
* `TauCeti.EquivariantModuleCat.induce_hom_ext`: maps from an induction agree if they agree on the
  elements `1 ⊗ x`.
* `TauCeti.EquivariantModuleCat.module_finite_induce`: if finitely many left translates of the image
  of `φ` cover `H`, the induction of a finitely generated `A`-module is finitely generated.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.7.
-/

public section

namespace TauCeti.EquivariantModuleCat

open CategoryTheory

universe v u w₁ w₂

variable {A : Type u} {G : Type w₁} {H : Type w₂} [Ring A] [Monoid G] [Monoid H]
  [MulSemiringAction G A] [MulSemiringAction H A] {φ : G →* H}
  (hφ : ∀ (g : G) (a : A), g • a = φ g • a)

/-- **Restriction of equivariant modules** along a homomorphism `φ : G →* H` that is compatible with
the actions on `A`. The element `g` acts as `φ g`. -/
@[expose] def restrict : EquivariantModuleCat.{v} A H ⥤ EquivariantModuleCat.{v} A G where
  obj X :=
    letI : DistribMulAction G X := .compHom X φ
    haveI : SMulDistribClass G A X := ⟨fun g a x ↦
      (smul_distrib_smul (φ g) a x).trans (congrArg (· • φ g • x) (hφ g a).symm)⟩
    of A G X
  map f := homMk f.hom fun g x ↦ f.comm (φ g) x

/-- The identity map from the restriction of `X` to `X`, as an additive equivalence. -/
def restrictAddEquiv (X : EquivariantModuleCat.{v} A H) : (restrict hφ).obj X ≃+ X :=
  AddEquiv.refl X

/-- Restriction does not change the action of `A`. -/
@[simp]
theorem restrictAddEquiv_smul (X : EquivariantModuleCat.{v} A H) (a : A)
    (x : (restrict hφ).obj X) : restrictAddEquiv hφ X (a • x) = a • restrictAddEquiv hφ X x :=
  (rfl)

/-- In the restriction along `φ`, the element `g` acts as `φ g`. -/
@[simp]
theorem restrictAddEquiv_monoid_smul (X : EquivariantModuleCat.{v} A H) (g : G)
    (x : (restrict hφ).obj X) : restrictAddEquiv hφ X (g • x) = φ g • restrictAddEquiv hφ X x :=
  (rfl)

/-- Restriction does not change the underlying maps. -/
@[simp]
theorem restrictAddEquiv_map_hom {X Y : EquivariantModuleCat.{v} A H} (f : X ⟶ Y)
    (x : (restrict hφ).obj X) :
    restrictAddEquiv hφ Y (((restrict hφ).map f).hom x) = f.hom (restrictAddEquiv hφ X x) :=
  (rfl)

/-- An element `f` of `A{G}` acts on the restriction along `φ` as its image in `A{H}`. -/
@[simp]
theorem restrictAddEquiv_skewMonoidAlgebra_smul (X : EquivariantModuleCat.{v} A H)
    (f : SkewMonoidAlgebra A G) (x : (restrict hφ).obj X) :
    restrictAddEquiv hφ X (f • x) =
      SkewMonoidAlgebra.mapDomain φ f • restrictAddEquiv hφ X x := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a => simp [SkewMonoidAlgebra.mapDomain_single]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]

/-- The component of `restrictCompIso` at `X`. -/
private noncomputable def restrictObjIso (X : EquivariantModuleCat.{v} A H) :
    ModuleCat.of (SkewMonoidAlgebra A G) ((restrict hφ).obj X) ≅
      (ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ)).obj (.of _ X) :=
  (RingHom.restrictScalarsIsoOfAddEquiv (Z := .of _ X) (W := .of _ ((restrict hφ).obj X)) _
    (restrictAddEquiv hφ X).symm fun f x ↦ (restrictAddEquiv hφ X).injective <| by
      rw [restrictAddEquiv_skewMonoidAlgebra_smul, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, SkewMonoidAlgebra.mapDomainRingHom_apply]).symm

private theorem restrictObjIso_hom_apply (X : EquivariantModuleCat.{v} A H)
    (x : (restrict hφ).obj X) : (restrictObjIso hφ X).hom.hom x = restrictAddEquiv hφ X x :=
  RingHom.restrictScalarsIsoOfAddEquiv_inv_apply (Z := .of _ X)
    (W := .of _ ((restrict hφ).obj X)) _ (restrictAddEquiv hφ X).symm _ x

private theorem restrictObjIso_inv_apply (X : EquivariantModuleCat.{v} A H) (x : X) :
    (restrictObjIso hφ X).inv.hom x = (restrictAddEquiv hφ X).symm x :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply (Z := .of _ X)
    (W := .of _ ((restrict hφ).obj X)) _ (restrictAddEquiv hφ X).symm _ x

/-- Restriction along `φ` is the restriction of scalars along the map `A{G} → A{H}` of the skew
monoid algebras. -/
noncomputable def restrictCompIso :
    restrict.{v} hφ ⋙ toModuleSkewMonoidAlgebra A G ≅
      toModuleSkewMonoidAlgebra A H ⋙
        ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ) :=
  NatIso.ofComponents (restrictObjIso hφ) fun {X Y} f ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      -- both composites send `x` to `f x`, by the lemmas on the maps of the three functors
      (congrArg (restrictObjIso hφ Y).hom.hom
        (toModuleSkewMonoidAlgebra_map_hom_apply ((restrict hφ).map f) x)).trans <|
      (restrictObjIso_hom_apply hφ Y _).trans <| (restrictAddEquiv_map_hom hφ f x).trans <|
      (congrArg f.hom (restrictObjIso_hom_apply hφ X x)).symm.trans <|
      (toModuleSkewMonoidAlgebra_map_hom_apply f _).symm.trans
        (ModuleCat.restrictScalars.map_apply _ ((toModuleSkewMonoidAlgebra A H).map f) _).symm

/-- The isomorphism `restrictCompIso` is the identity on elements. Not `@[simp]`: its left-hand side
mentions composite functors, which `simp` unfolds. -/
theorem restrictCompIso_hom_app_apply (X : EquivariantModuleCat.{v} A H)
    (x : (restrict hφ).obj X) :
    ((restrictCompIso hφ).hom.app X).hom x = restrictAddEquiv hφ X x :=
  restrictObjIso_hom_apply hφ X x

/-- The inverse of `restrictCompIso` is the identity on elements. -/
theorem restrictCompIso_inv_app_apply (X : EquivariantModuleCat.{v} A H) (x : X) :
    restrictAddEquiv hφ X (((restrictCompIso hφ).inv.app X).hom x) = x :=
  (congrArg _ (restrictObjIso_inv_apply hφ X x)).trans ((restrictAddEquiv hφ X).apply_symm_apply x)

/-- Restriction along `φ` in terms of modules over the skew monoid algebras. -/
private noncomputable def restrictIso :
    toModuleSkewMonoidAlgebra A H ⋙
        ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ) ⋙
          ofModuleSkewMonoidAlgebra A G ≅ restrict.{v} hφ :=
  (Functor.associator _ _ _).symm ≪≫
    Iso.compInverseIso (H := (adjunctionOfModuleSkewMonoidAlgebra A G).toEquivalence.symm)
      (restrictCompIso hφ).symm

/-- The isomorphism `restrictIso` is the identity on elements. -/
private theorem restrictAddEquiv_restrictIso (Y : EquivariantModuleCat.{v} A H)
    (m : (ofModuleSkewMonoidAlgebra A G).obj
      ((ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ)).obj (.of _ Y))) :
    restrictAddEquiv hφ Y (((restrictIso hφ).hom.app Y).hom m) = ofModuleAddEquiv m := by
  -- The component of `restrictIso` at `Y` is the image of the inverse of `restrictCompIso`
  -- followed by the inverse of the round-trip comparison.
  have h : ((restrictIso hφ).hom.app Y).hom m =
      ((restrictCompIso hφ).inv.app Y).hom (ofModuleAddEquiv (M := (ModuleCat.restrictScalars
        (SkewMonoidAlgebra.mapDomainRingHom hφ)).obj (.of _ Y)) m) := by
    have happ := (Iso.compInverseIso_hom_app
        (H := (adjunctionOfModuleSkewMonoidAlgebra A G).toEquivalence.symm)
        (restrictCompIso hφ).symm Y)
    dsimp only [restrictIso, Iso.trans_hom, NatTrans.comp_app]
    have hc : (adjunctionOfModuleSkewMonoidAlgebra A G).toEquivalence.symm.unitIso.inv.app
        ((restrict hφ).obj Y) = (unitIso ((restrict hφ).obj Y)).inv := by
      rw [Equivalence.symm_unitIso, Iso.symm_inv, Adjunction.toEquivalence_counitIso_hom_app,
        adjunctionOfModuleSkewMonoidAlgebra_counit_app]
    -- `rw` finds no component of `compInverseIso` here: the goal has the component of the
    -- associator followed by `compInverseIso`, which is that of `compInverseIso` only by
    -- definition, the associator being the identity. So we use `erw`.
    erw [happ, hc]
    -- What is left is a composite of morphisms applied to `m`, which is by definition the two
    -- maps applied one after the other.
    exact ((unitIso_inv_hom_apply _ _).trans
        (ofModuleSkewMonoidAlgebra_map_hom_apply ((restrictCompIso hφ).inv.app Y) m))
  exact (congrArg _ h).trans (restrictCompIso_inv_app_apply hφ Y _)

/-- **Induction of equivariant modules** along `φ : G →* H`: the extension of scalars along the map
`A{G} → A{H}` of the skew monoid algebras. -/
noncomputable def induce :
    EquivariantModuleCat.{v} A G ⥤ EquivariantModuleCat.{max v u w₂} A H :=
  toModuleSkewMonoidAlgebra A G ⋙
    BalancedExtension.functor (SkewMonoidAlgebra.mapDomainRingHom hφ) ⋙
      ofModuleSkewMonoidAlgebra A H

/-- The induction of `X` is the tensor product `A{H} ⊗_{A{G}} X`. -/
noncomputable def induceAddEquiv (X : EquivariantModuleCat.{v} A G) :
    (induce hφ).obj X ≃+ BalancedExtension (SkewMonoidAlgebra.mapDomainRingHom hφ) X :=
  ofModuleAddEquiv

/-- The identification of the induction with a tensor product is linear over `A{H}`. -/
@[simp]
theorem induceAddEquiv_smul (X : EquivariantModuleCat.{v} A G) (f : SkewMonoidAlgebra A H)
    (x : (induce hφ).obj X) : induceAddEquiv hφ X (f • x) = f • induceAddEquiv hφ X x := by
  have h := counitIso_hom_hom_apply (A := A) (Γ := H)
    (.of _ (BalancedExtension (SkewMonoidAlgebra.mapDomainRingHom hφ) X))
  exact (h _).symm.trans ((map_smul _ f x).trans (congrArg (f • ·) (h x)))

/-- On the induction, `a : A` acts as `single 1 a` on the tensor product. -/
@[simp]
theorem induceAddEquiv_base_smul (X : EquivariantModuleCat.{v} A G) (a : A)
    (x : (induce hφ).obj X) :
    induceAddEquiv hφ X (a • x) = SkewMonoidAlgebra.single (1 : H) a • induceAddEquiv hφ X x := by
  rw [← induceAddEquiv_smul, single_smul, one_smul]

/-- On the induction, `h : H` acts as `single h 1` on the tensor product. -/
@[simp]
theorem induceAddEquiv_monoid_smul (X : EquivariantModuleCat.{v} A G) (h : H)
    (x : (induce hφ).obj X) :
    induceAddEquiv hφ X (h • x) = SkewMonoidAlgebra.single h (1 : A) • induceAddEquiv hφ X x := by
  rw [← induceAddEquiv_smul, single_smul, one_smul]

private theorem induceAddEquiv_symm_one_tmul_smul (X : EquivariantModuleCat.{v} A G)
    (f : SkewMonoidAlgebra A G) (x : X) :
    (induceAddEquiv hφ X).symm (BalancedExtension.tmul _ 1 (f • x)) =
      SkewMonoidAlgebra.mapDomain φ f •
        (induceAddEquiv hφ X).symm (BalancedExtension.tmul _ 1 x) :=
  (induceAddEquiv hφ X).injective <| by
    simp [BalancedExtension.one_tmul_smul]

/-- The map `x ↦ 1 ⊗ x` from `X` to its induction. -/
noncomputable def induceMk (X : EquivariantModuleCat.{v} A G) : X →ₗ[A] (induce hφ).obj X where
  toFun x := (induceAddEquiv hφ X).symm (BalancedExtension.tmul _ 1 x)
  map_add' x y := by simp [BalancedExtension.tmul_add]
  map_smul' a x := by
    simpa [SkewMonoidAlgebra.mapDomain_single] using
      induceAddEquiv_symm_one_tmul_smul hφ X (.single 1 a) x

@[simp]
theorem induceAddEquiv_induceMk (X : EquivariantModuleCat.{v} A G) (x : X) :
    induceAddEquiv hφ X (induceMk hφ X x) = BalancedExtension.tmul _ 1 x :=
  (induceAddEquiv hφ X).apply_symm_apply _

/-- The pure tensor `f ⊗ x` is `f` times `1 ⊗ x`. -/
@[simp]
theorem induceAddEquiv_symm_tmul (X : EquivariantModuleCat.{v} A G) (f : SkewMonoidAlgebra A H)
    (x : X) :
    (induceAddEquiv hφ X).symm (BalancedExtension.tmul _ f x) = f • induceMk hφ X x :=
  (induceAddEquiv hφ X).injective (by simp)

/-- The map `x ↦ 1 ⊗ x` is semilinear over `A{G} → A{H}`. -/
@[simp]
theorem induceMk_skewMonoidAlgebra_smul (X : EquivariantModuleCat.{v} A G)
    (f : SkewMonoidAlgebra A G) (x : X) :
    induceMk hφ X (f • x) = SkewMonoidAlgebra.mapDomain φ f • induceMk hφ X x :=
  induceAddEquiv_symm_one_tmul_smul hφ X f x

/-- The map `x ↦ 1 ⊗ x` turns the action of `g` into the action of `φ g`. -/
@[simp]
theorem induceMk_monoid_smul (X : EquivariantModuleCat.{v} A G) (g : G) (x : X) :
    induceMk hφ X (g • x) = φ g • induceMk hφ X x := by
  have h := induceMk_skewMonoidAlgebra_smul hφ X (.single g 1) x
  rwa [single_smul, one_smul, SkewMonoidAlgebra.mapDomain_single, single_smul, one_smul] at h

/-- The induction of `f` is `s ⊗ x ↦ s ⊗ f x`. -/
@[simp]
theorem induceAddEquiv_map_hom {X Y : EquivariantModuleCat.{v} A G} (f : X ⟶ Y)
    (x : (induce hφ).obj X) :
    induceAddEquiv hφ Y (((induce hφ).map f).hom x) =
      BalancedExtension.map (SkewMonoidAlgebra.mapDomainRingHom hφ)
        ((toModuleSkewMonoidAlgebra A G).map f).hom (induceAddEquiv hφ X x) :=
  (ofModuleSkewMonoidAlgebra_map_hom_apply _ x).trans
    (LinearMap.congr_fun (BalancedExtension.functor_map_hom _ _) _)

/-- The induction of `f` sends `1 ⊗ x` to `1 ⊗ f x`. -/
@[simp]
theorem induce_map_hom_induceMk {X Y : EquivariantModuleCat.{v} A G} (f : X ⟶ Y) (x : X) :
    ((induce hφ).map f).hom (induceMk hφ X x) = induceMk hφ Y (f.hom x) := by
  refine (induceAddEquiv hφ Y).injective ?_
  rw [induceAddEquiv_map_hom, induceAddEquiv_induceMk, induceAddEquiv_induceMk]
  exact (BalancedExtension.map_tmul _ _ _).trans
    (congrArg _ (toModuleSkewMonoidAlgebra_map_hom_apply f x))

/-- Induction along `φ` is the extension of scalars along the map `A{G} → A{H}` of the skew monoid
algebras. -/
noncomputable def induceCompIso :
    induce.{v} hφ ⋙ toModuleSkewMonoidAlgebra A H ≅
      toModuleSkewMonoidAlgebra A G ⋙
        BalancedExtension.functor (SkewMonoidAlgebra.mapDomainRingHom hφ) :=
  Functor.isoWhiskerLeft (toModuleSkewMonoidAlgebra A G ⋙
    BalancedExtension.functor (SkewMonoidAlgebra.mapDomainRingHom hφ))
      (counitNatIso A H)

/-- The isomorphism `induceCompIso` is `induceAddEquiv` on elements. Not `@[simp]`: its left-hand
side mentions composite functors, which `simp` unfolds. -/
theorem induceCompIso_hom_app_apply (X : EquivariantModuleCat.{v} A G) (x : (induce hφ).obj X) :
    ((induceCompIso hφ).hom.app X).hom x = induceAddEquiv hφ X x := by
  simp only [induceCompIso, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    ModuleCat.counitNatIso_hom_app]
  exact counitIso_hom_hom_apply _ x

/-- The inverse of `induceCompIso` is the inverse of `induceAddEquiv` on elements. -/
theorem induceCompIso_inv_app_apply (X : EquivariantModuleCat.{v} A G)
    (m : BalancedExtension (SkewMonoidAlgebra.mapDomainRingHom hφ) X) :
    induceAddEquiv hφ X (((induceCompIso hφ).inv.app X).hom m) = m := by
  simp only [induceCompIso, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    ModuleCat.counitNatIso_inv_app]
  exact counitIso_inv_hom_apply
    (.of _ (BalancedExtension (SkewMonoidAlgebra.mapDomainRingHom hφ) X)) m

/-- **Frobenius reciprocity**: induction along `φ` is left adjoint to restriction. -/
noncomputable def induceAdjunction : induce.{max v u w₂} hφ ⊣ restrict.{max v u w₂} hφ :=
  ((adjunctionModuleSkewMonoidAlgebra A G).comp
    ((BalancedExtension.adjunction.{_, _, max v u w₂} (SkewMonoidAlgebra.mapDomainRingHom hφ)).comp
      (adjunctionOfModuleSkewMonoidAlgebra A H))).ofNatIsoRight (restrictIso hφ)

/-- The unit of `induceAdjunction` in terms of the units of the three adjunctions. -/
private theorem induceAdjunction_unit_app (X : EquivariantModuleCat.{max v u w₂} A G) :
    (induceAdjunction.{v} hφ).unit.app X =
      ((adjunctionModuleSkewMonoidAlgebra A G).unit.app X ≫
        (ofModuleSkewMonoidAlgebra A G).map ((BalancedExtension.adjunction.{_, _, max v u w₂}
          (SkewMonoidAlgebra.mapDomainRingHom hφ)).unit.app (.of _ X)) ≫
        (ofModuleSkewMonoidAlgebra A G).map
          ((ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ)).map
            ((adjunctionOfModuleSkewMonoidAlgebra A H).unit.app
              (.of _ (BalancedExtension (SkewMonoidAlgebra.mapDomainRingHom hφ) X))))) ≫
        (restrictIso hφ).hom.app ((induce hφ).obj X) := by
  simp only [induceAdjunction, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Adjunction.comp_unit_app, Functor.map_comp]
  -- The two sides differ only in that `induce hφ` is the composite of the three functors.
  rfl

/-- The unit of Frobenius reciprocity is `x ↦ 1 ⊗ x`. -/
@[simp]
theorem restrictAddEquiv_induceAdjunction_unit (X : EquivariantModuleCat.{max v u w₂} A G) (x : X) :
    dsimp% restrictAddEquiv hφ _ (((induceAdjunction.{v} hφ).unit.app X).hom x) =
      induceMk hφ X x := by
  refine (induceAddEquiv hφ X).injective (Eq.trans ?_ (induceAddEquiv_induceMk hφ X x).symm)
  let φ' := SkewMonoidAlgebra.mapDomainRingHom hφ
  let M : ModuleCat (SkewMonoidAlgebra A H) := .of _ (BalancedExtension φ' X)
  let u := (BalancedExtension.adjunction.{_, _, max v u w₂} φ').unit.app (.of _ X)
  let w := (adjunctionOfModuleSkewMonoidAlgebra A H).unit.app M
  let v := (adjunctionModuleSkewMonoidAlgebra A G).unit.app X
  have hv : ofModuleAddEquiv (v.hom x) = x :=
    (congrArg (fun k ↦ ofModuleAddEquiv (Hom.hom k x))
      (adjunctionModuleSkewMonoidAlgebra_unit_app X)).trans (unitIso_hom_hom_apply X x)
  -- By `induceAdjunction_unit_app` the unit is a composite. All its factors except `u` are the
  -- identity on elements, by the lemma which each step names. The modules in these lemmas agree
  -- with the ones here only by unfolding `ofModule`, so the steps are terms and not rewrites.
  refine (congrArg (fun k ↦ induceAddEquiv hφ X (restrictAddEquiv hφ _ (Hom.hom k x)))
    (induceAdjunction_unit_app.{v} hφ X)).trans ?_
  refine (congrArg (induceAddEquiv hφ X) ((restrictAddEquiv_restrictIso hφ _ _).trans
    ((ofModuleSkewMonoidAlgebra_map_hom_apply ((ModuleCat.restrictScalars φ').map w)
      (((ofModuleSkewMonoidAlgebra A G).map u).hom (v.hom x))).trans <|
        (ModuleCat.restrictScalars.map_apply φ' w _).trans (congrArg (fun z ↦ w.hom z)
          (ofModuleSkewMonoidAlgebra_map_hom_apply u (v.hom x)))))).trans ?_
  refine (congrArg (fun z : X ↦ induceAddEquiv hφ X (w.hom (u.hom z))) hv).trans ?_
  refine (congrArg (fun k : M ⟶ .of _ (ofModule A H M) ↦ induceAddEquiv hφ X (k.hom (u.hom x)))
    (ModuleCat.adjunctionOfModuleSkewMonoidAlgebra_unit_app M)).trans ?_
  exact (counitIso_inv_hom_apply M (u.hom x)).trans
    (BalancedExtension.adjunction_unit_app_apply φ' (.of _ X) x)

/-- The map to the restriction of `Y` that corresponds to `f` is `x ↦ f (1 ⊗ x)`. -/
@[simp]
theorem restrictAddEquiv_induceAdjunction_homEquiv (X : EquivariantModuleCat.{max v u w₂} A G)
    (Y : EquivariantModuleCat.{max v u w₂} A H) (f : (induce hφ).obj X ⟶ Y) (x : X) :
    restrictAddEquiv hφ Y (((induceAdjunction.{v} hφ).homEquiv X Y f).hom x) =
      f.hom (induceMk hφ X x) := by
  rw [← restrictAddEquiv_induceAdjunction_unit.{v}, ← restrictAddEquiv_map_hom]
  exact congrArg (fun k ↦ restrictAddEquiv hφ Y (Hom.hom k x))
    ((induceAdjunction.{v} hφ).homEquiv_unit X Y f)

/-- The map from the induction of `X` that corresponds to `f` extends `f`. -/
@[simp]
theorem induceAdjunction_homEquiv_symm_induceMk (X : EquivariantModuleCat.{max v u w₂} A G)
    (Y : EquivariantModuleCat.{max v u w₂} A H) (f : X ⟶ (restrict hφ).obj Y) (x : X) :
    (((induceAdjunction.{v} hφ).homEquiv X Y).symm f).hom (induceMk hφ X x) =
      restrictAddEquiv hφ Y (f.hom x) := by
  rw [← restrictAddEquiv_induceAdjunction_homEquiv.{v}, Equiv.apply_symm_apply]

/-- The counit of Frobenius reciprocity sends `1 ⊗ y` to `y`. -/
@[simp]
theorem induceAdjunction_counit_app_induceMk (Y : EquivariantModuleCat.{max v u w₂} A H)
    (y : (restrict hφ).obj Y) :
    dsimp% ((induceAdjunction.{v} hφ).counit.app Y).hom (induceMk hφ _ y) =
      restrictAddEquiv hφ Y y := by
  rw [← Adjunction.homEquiv_symm_id, induceAdjunction_homEquiv_symm_induceMk]
  -- What is left is the identity morphism of the restriction of `Y`, applied to `y`.
  rw [id_hom, LinearMap.id_apply]

/-- The induction of `X` is generated over `A` by the products `t • (1 ⊗ x)`, where `x` runs through
generators of `X` and `t` through elements whose translates of the image of `φ` cover `H`. -/
theorem span_image2_smul_induceMk_eq_top (X : EquivariantModuleCat.{v} A G) {s : Set H}
    (hs : ∀ h : H, ∃ t ∈ s, ∃ g : G, h = t * φ g) {S : Set X} (hS : Submodule.span A S = ⊤) :
    Submodule.span A (Set.image2 (fun (t : H) x ↦ t • induceMk hφ X x) s S) = ⊤ := by
  set T := Set.image2 (fun (t : H) x ↦ t • induceMk hφ X x) s S
  have hT (t : H) (ht : t ∈ s) (x : X) : t • induceMk hφ X x ∈ Submodule.span A T := by
    have h : Set.MapsTo ((TauCeti.DistribMulAction.toSemilinearMap A _ t).comp (induceMk hφ X))
        S T := fun x hx ↦ by simpa [T] using Set.mem_image2_of_mem ht hx
    simpa using Submodule.mapsTo_span h (hS ▸ Submodule.mem_top : x ∈ Submodule.span A S)
  refine (Submodule.eq_top_iff').2 fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (induceAddEquiv hφ X).symm.surjective z
  induction z using BalancedExtension.induction_on with
  | add x y hx hy => simpa using add_mem hx hy
  | tmul f x =>
    rw [induceAddEquiv_symm_tmul]
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simpa [add_smul] using add_mem h₁ h₂
    | single h a =>
      obtain ⟨t, ht, g, rfl⟩ := hs h
      rw [single_smul, mul_smul, ← induceMk_monoid_smul]
      exact Submodule.smul_mem _ a (hT t ht _)

/-- Two maps from an induction agree if they agree on the elements `1 ⊗ x`. -/
@[ext]
theorem induce_hom_ext {X : EquivariantModuleCat.{v} A G}
    {Y : EquivariantModuleCat.{max v u w₂} A H} {f g : (induce.{v} hφ).obj X ⟶ Y}
    (h : ∀ x : X, f.hom (induceMk hφ X x) = g.hom (induceMk hφ X x)) : f = g := by
  have hs := span_image2_smul_induceMk_eq_top hφ X (s := Set.univ)
    (fun h ↦ ⟨h, trivial, 1, by simp⟩) Submodule.span_univ
  refine hom_ext (LinearMap.ext_on hs ?_)
  rintro _ ⟨t, -, x, -, rfl⟩
  rw [f.comm, g.comm, h]

/-- If finitely many left translates of the image of `φ` cover `H`, the induction of a module that
is finitely generated over `A` is finitely generated over `A`. -/
theorem module_finite_induce {s : Set H} (hfin : s.Finite)
    (hs : ∀ h : H, ∃ t ∈ s, ∃ g : G, h = t * φ g) (X : EquivariantModuleCat.{v} A G)
    [Module.Finite A X] : Module.Finite A ((induce hφ).obj X) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := X)
  exact ⟨Submodule.fg_def.2 ⟨_, hfin.image2 _ S.finite_toSet,
    span_image2_smul_induceMk_eq_top hφ X hs hS⟩⟩

/-- For a finite monoid `H`, induction keeps finitely generated `A`-modules. -/
theorem module_finite_induce_of_finite [Finite H] (X : EquivariantModuleCat.{v} A G)
    [Module.Finite A X] : Module.Finite A ((induce hφ).obj X) :=
  module_finite_induce hφ Set.finite_univ (fun h ↦ ⟨h, trivial, 1, by simp⟩) X

/-- Induction along a homomorphism of groups whose image has finite index keeps finitely generated
`A`-modules. -/
theorem module_finite_induce_of_finiteIndex {G : Type w₁} {H : Type w₂} [Group G] [Group H]
    [MulSemiringAction G A] [MulSemiringAction H A] {φ : G →* H}
    (hφ : ∀ (g : G) (a : A), g • a = φ g • a) [φ.range.FiniteIndex]
    (X : EquivariantModuleCat.{v} A G) [Module.Finite A X] :
    Module.Finite A ((induce hφ).obj X) :=
  module_finite_induce hφ (Set.finite_range fun q : H ⧸ φ.range ↦ q.out) (fun h ↦ by
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := QuotientGroup.mk_out_eq_mul φ.range h
    exact ⟨_, ⟨h, rfl⟩, g⁻¹, by simp [hg]⟩) X

end TauCeti.EquivariantModuleCat
