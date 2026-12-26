/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension

/-!
# Induction and restriction of equivariant modules

Let `φ : G →* H` be a homomorphism of monoids, and let `G` and `H` act on a ring `A` such that `g`
acts as `φ g`. An `H`-equivariant `A`-module is a `G`-equivariant one by restriction along `φ`. This
file constructs the left adjoint of restriction, the induction `X ↦ A{H} ⊗_{A{G}} X` along the map
of the skew monoid algebras, and its right adjoint, the coinduction. If `A` is a field and `φ` is a
homomorphism of finite groups, this is Frobenius reciprocity for semilinear representations.

## Main definitions

* `TauCeti.EquivariantModuleCat.restrict`: restriction along `φ`, with the identity map
  `TauCeti.EquivariantModuleCat.restrictAddEquiv`.
* `TauCeti.EquivariantModuleCat.restrictCompIso`: restriction along `φ` is the restriction of
  scalars along `A{G} → A{H}`.
* `TauCeti.EquivariantModuleCat.induce` and `TauCeti.EquivariantModuleCat.induceAdjunction`:
  induction along `φ` is left adjoint to restriction.
* `TauCeti.EquivariantModuleCat.coinduce` and `TauCeti.EquivariantModuleCat.coinduceAdjunction`:
  coinduction along `φ` is right adjoint to restriction.

## Main results

* `TauCeti.EquivariantModuleCat.module_finite_induce`: for a finite monoid `H`, the induction of a
  finitely generated `A`-module is finitely generated.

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
def restrict : EquivariantModuleCat.{v} A H ⥤ EquivariantModuleCat.{v} A G where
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
theorem restrictAddEquiv_skewMonoidAlgebra_smul (X : EquivariantModuleCat.{v} A H)
    (f : SkewMonoidAlgebra A G) (x : (restrict hφ).obj X) :
    restrictAddEquiv hφ X (f • x) =
      SkewMonoidAlgebra.mapDomainRingHom hφ f • restrictAddEquiv hφ X x := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a =>
    have h : SkewMonoidAlgebra.mapDomainRingHom hφ (.single g a) = .single (φ g) a :=
      SkewMonoidAlgebra.mapDomain_single
    simp [h]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]

/-- Restriction along `φ` is the restriction of scalars along the map `A{G} → A{H}` of the skew
monoid algebras. -/
noncomputable def restrictCompIso :
    restrict.{v} hφ ⋙ toModuleSkewMonoidAlgebra A G ≅
      toModuleSkewMonoidAlgebra A H ⋙
        ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ) :=
  NatIso.ofComponents (fun X ↦
    let f := ModuleCat.semilinearMapAddEquiv (SkewMonoidAlgebra.mapDomainRingHom hφ)
      (.of _ ((restrict hφ).obj X)) (.of _ X)
      { restrictAddEquiv hφ X with map_smul' := restrictAddEquiv_skewMonoidAlgebra_smul hφ X }
    @asIso _ _ _ _ f ((ConcreteCategory.isIso_iff_bijective f).2 (restrictAddEquiv hφ X).bijective))
    fun _ ↦ rfl

/-- The isomorphism `restrictCompIso` is the identity on elements. Not `@[simp]`: its left-hand side
mentions composite functors, which `simp` unfolds. -/
theorem restrictCompIso_hom_app_apply (X : EquivariantModuleCat.{v} A H)
    (x : (restrict hφ).obj X) :
    ((restrictCompIso hφ).hom.app X).hom x = restrictAddEquiv hφ X x :=
  (rfl)

/-- Restriction along `φ` in terms of modules over the skew monoid algebras. -/
private noncomputable def restrictIso :
    toModuleSkewMonoidAlgebra A H ⋙
        ModuleCat.restrictScalars (SkewMonoidAlgebra.mapDomainRingHom hφ) ⋙
          ofModuleSkewMonoidAlgebra A G ≅ restrict.{v} hφ :=
  Functor.isoWhiskerRight (restrictCompIso hφ).symm (ofModuleSkewMonoidAlgebra A G) ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (restrict hφ)
        (asIso (adjunctionModuleSkewMonoidAlgebra A G).unit).symm ≪≫
        (restrict hφ).rightUnitor

/-- **Induction of equivariant modules** along `φ : G →* H`: the extension of scalars along the map
`A{G} → A{H}` of the skew monoid algebras. -/
noncomputable def induce :
    EquivariantModuleCat.{max v u w₂} A G ⥤ EquivariantModuleCat.{max v u w₂} A H :=
  toModuleSkewMonoidAlgebra A G ⋙
    BalancedExtension.functor (SkewMonoidAlgebra.mapDomainRingHom hφ) ⋙
      ofModuleSkewMonoidAlgebra A H

/-- **Frobenius reciprocity**: induction along `φ` is left adjoint to restriction. -/
noncomputable def induceAdjunction : induce.{v} hφ ⊣ restrict.{max v u w₂} hφ :=
  ((adjunctionModuleSkewMonoidAlgebra A G).comp
    ((BalancedExtension.adjunction.{_, _, max v u w₂} (SkewMonoidAlgebra.mapDomainRingHom hφ)).comp
      (adjunctionOfModuleSkewMonoidAlgebra A H))).ofNatIsoRight (restrictIso hφ)

/-- **Coinduction of equivariant modules** along `φ : G →* H`: the coextension of scalars along the
map `A{G} → A{H}` of the skew monoid algebras. -/
noncomputable def coinduce :
    EquivariantModuleCat.{max v u w₂} A G ⥤ EquivariantModuleCat.{max v u w₂} A H :=
  toModuleSkewMonoidAlgebra A G ⋙
    ModuleCat.coextendScalars (SkewMonoidAlgebra.mapDomainRingHom hφ) ⋙
      ofModuleSkewMonoidAlgebra A H

/-- **Frobenius reciprocity**: coinduction along `φ` is right adjoint to restriction. -/
noncomputable def coinduceAdjunction : restrict.{max v u w₂} hφ ⊣ coinduce.{v} hφ :=
  ((adjunctionModuleSkewMonoidAlgebra A H).comp
    ((ModuleCat.restrictCoextendScalarsAdj.{max v u w₂}
      (SkewMonoidAlgebra.mapDomainRingHom hφ)).comp
        (adjunctionOfModuleSkewMonoidAlgebra A G))).ofNatIsoLeft (restrictIso hφ)

/-- The unit of Frobenius reciprocity, the equivariant map from `X` to its induction. -/
noncomputable def toInduce (X : EquivariantModuleCat.{max v u w₂} A G) :
    X ⟶ (restrict.{max v u w₂} hφ).obj ((induce.{v} hφ).obj X) :=
  (induceAdjunction.{v} hφ).unit.app X

/-- An `H`-equivariant map from the induction of `X` corresponds to its composite with `X → Ind X`.
-/
theorem induceAdjunction_homEquiv_apply (X : EquivariantModuleCat.{max v u w₂} A G)
    (Y : EquivariantModuleCat.{max v u w₂} A H) (f : (induce.{v} hφ).obj X ⟶ Y) :
    (induceAdjunction.{v} hφ).homEquiv X Y f = toInduce.{v} hφ X ≫ (restrict hφ).map f :=
  Adjunction.homEquiv_unit ..

/-- The map from the induction of `X` that corresponds to `f` extends `f`. -/
@[simp]
theorem induceAdjunction_homEquiv_symm_toInduce (X : EquivariantModuleCat.{max v u w₂} A G)
    (Y : EquivariantModuleCat.{max v u w₂} A H) (f : X ⟶ (restrict hφ).obj Y) (x : X) :
    (((induceAdjunction.{v} hφ).homEquiv X Y).symm f).hom
        (restrictAddEquiv hφ _ ((toInduce.{v} hφ X).hom x)) = restrictAddEquiv hφ Y (f.hom x) := by
  rw [← restrictAddEquiv_map_hom, ← LinearMap.comp_apply, ← comp_hom,
    ← induceAdjunction_homEquiv_apply, Equiv.apply_symm_apply]

/-- Two maps from an induction agree if they agree on the image of `X`. -/
theorem induce_hom_ext {X : EquivariantModuleCat.{max v u w₂} A G}
    {Y : EquivariantModuleCat.{max v u w₂} A H} {f g : (induce.{v} hφ).obj X ⟶ Y}
    (h : ∀ x : X, f.hom (restrictAddEquiv hφ _ ((toInduce.{v} hφ X).hom x)) =
      g.hom (restrictAddEquiv hφ _ ((toInduce.{v} hφ X).hom x))) : f = g := by
  refine ((induceAdjunction.{v} hφ).homEquiv X Y).injective ?_
  ext x
  refine (restrictAddEquiv hφ Y).injective ?_
  simpa [induceAdjunction_homEquiv_apply] using h x

/-- For a finite monoid `H`, the induction of a module that is finitely generated over `A` is
finitely generated over `A`. -/
theorem module_finite_induce [Finite H] (X : EquivariantModuleCat.{max v u w₂} A G)
    [Module.Finite A X] : Module.Finite A ((induce.{v} hφ).obj X) := by
  have : Module.Finite (SkewMonoidAlgebra A G) X := .of_restrictScalars_finite A _ _
  have : Module.Finite A (SkewMonoidAlgebra A H) :=
    .equiv (SkewMonoidAlgebra.coeffLinearEquiv (S := A) (k := A) (G := H)).symm
  let e := counitIso (.of (SkewMonoidAlgebra A H)
    (BalancedExtension (SkewMonoidAlgebra.mapDomainRingHom hφ) X))
  have : Module.Finite (SkewMonoidAlgebra A H) ((induce.{v} hφ).obj X) :=
    .equiv e.toLinearEquiv.symm
  exact .trans (SkewMonoidAlgebra A H) _

end TauCeti.EquivariantModuleCat
