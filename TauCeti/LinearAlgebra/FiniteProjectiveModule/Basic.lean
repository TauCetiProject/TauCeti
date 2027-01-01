/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic

/-!
# The groupoid of finitely generated projective modules

Finitely generated projective modules over a ring `R` and their linear equivalences form a groupoid
`TauCeti.FiniteProjectiveModule R`. The direct sum makes it a symmetric monoidal category with
faithful translations. This is the input of Quillen's group completion `B(S⁻¹S)` for the algebraic
K-theory of `R`. If `R` is commutative, duality `P ↦ P^∨`, `f ↦ (f⁻¹)^∨` is a covariant braided
monoidal functor from this groupoid to itself.

## Main definitions

* `TauCeti.FiniteProjectiveModule R`: finitely generated projective modules, a groupoid under linear
  equivalences.
* `TauCeti.FiniteProjectiveModule.isoMk`: the isomorphism given by a linear equivalence.
* `TauCeti.FiniteProjectiveModule.autEquiv`: `Aut X ≃* (X ≃ₗ[R] X)`.
* `TauCeti.FiniteProjectiveModule.free`: the free module `R^l`.
* `TauCeti.FiniteProjectiveModule.instMonoidalCategory`,
  `TauCeti.FiniteProjectiveModule.instSymmetricCategory`: the symmetric monoidal structure given by
  the direct sum.
* `TauCeti.FiniteProjectiveModule.dual`: the duality functor.
* `TauCeti.FiniteProjectiveModule.equivalenceCore`: the equivalence with the core of the category of
  finitely generated projective modules and all linear maps.

## Main results

* `TauCeti.FiniteProjectiveModule.whiskerRight_injective`,
  `TauCeti.FiniteProjectiveModule.whiskerLeft_injective`: translations are faithful.
* `TauCeti.FiniteProjectiveModule.nonempty_iso_free`: over a principal ideal domain every object is
  isomorphic to some `Rⁿ`.

## Implementation notes

For commutative `R` the category `(TauCeti.finiteProjectiveModules R).FullSubcategory` carries the
monoidal structure of the tensor product over `R`, and so does its core. The groupoid here is a
separate type because its monoidal structure is the direct sum. It is set up in the same way as the
groupoid `TauCeti.SymplecticModule R` of symplectic modules.

## References

* C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter IV, §4.
-/

public section

open CategoryTheory MonoidalCategory Module

universe w v u

namespace TauCeti

/-- A finitely generated projective `R`-module, as an object of the groupoid whose morphisms are
the linear equivalences. -/
structure FiniteProjectiveModule (R : Type u) [Ring R] where
  /-- The underlying module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]

namespace FiniteProjectiveModule

attribute [instance] addCommGroup module finite projective

variable {R : Type u} [Ring R]

instance : CoeSort (FiniteProjectiveModule.{v} R) (Type v) := ⟨carrier⟩

/-- Finitely generated projective modules and their linear equivalences form a groupoid. -/
instance : Groupoid (FiniteProjectiveModule.{v} R) where
  Hom X Y := X ≃ₗ[R] Y
  id X := .refl R X
  comp f g := f.trans g
  inv f := f.symm
  inv_comp f := DFunLike.ext _ _ f.apply_symm_apply
  comp_inv f := DFunLike.ext _ _ f.symm_apply_apply

/-- Morphisms of finitely generated projective modules act as linear equivalences. -/
instance : ConcreteCategory (FiniteProjectiveModule.{v} R) fun X Y ↦ X ≃ₗ[R] Y where
  hom f := f
  ofHom f := f

/-- A linear equivalence is determined by its values. -/
@[ext]
theorem hom_ext {X Y : FiniteProjectiveModule.{v} R} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- The isomorphism of finitely generated projective modules given by a linear equivalence. -/
def isoMk {X Y : FiniteProjectiveModule.{v} R} (e : X ≃ₗ[R] Y) : X ≅ Y :=
  (Groupoid.isoEquivHom X Y).symm (ConcreteCategory.ofHom e)

@[simp]
theorem hom_isoMk_hom {X Y : FiniteProjectiveModule.{v} R} (e : X ≃ₗ[R] Y) :
    ConcreteCategory.hom (isoMk e).hom = e :=
  (rfl)

@[simp]
theorem hom_isoMk_inv {X Y : FiniteProjectiveModule.{v} R} (e : X ≃ₗ[R] Y) :
    ConcreteCategory.hom (isoMk e).inv = e.symm :=
  (rfl)

theorem isoMk_hom_apply {X Y : FiniteProjectiveModule.{v} R} (e : X ≃ₗ[R] Y) (x : X) :
    (isoMk e).hom x = e x :=
  (rfl)

theorem isoMk_inv_apply {X Y : FiniteProjectiveModule.{v} R} (e : X ≃ₗ[R] Y) (y : Y) :
    (isoMk e).inv y = e.symm y :=
  (rfl)

/-- The inverse of a linear equivalence is its inverse in the groupoid. -/
@[simp]
theorem hom_symm_apply {X Y : FiniteProjectiveModule.{v} R} (f : X ⟶ Y) (y : Y) :
    (ConcreteCategory.hom f).symm y = inv f y :=
  (ConcreteCategory.hom f).symm_apply_eq.2 <| by simp

/-- Two finitely generated projective modules are isomorphic exactly when they are linearly
equivalent. -/
theorem nonempty_iso_iff {X Y : FiniteProjectiveModule.{v} R} :
    Nonempty (X ≅ Y) ↔ Nonempty (X ≃ₗ[R] Y) :=
  (Groupoid.isoEquivHom X Y).nonempty_congr

/-- The automorphisms of a finitely generated projective module are its linear automorphisms. -/
def autEquiv (X : FiniteProjectiveModule.{v} R) : Aut X ≃* (X ≃ₗ[R] X) where
  toFun f := ConcreteCategory.hom (C := FiniteProjectiveModule.{v} R) f.asIso.hom
  invFun g := .of (isoMk g)
  left_inv f := by ext x; simp
  right_inv _ := by ext x; simp
  map_mul' f g := by ext x; simp

@[simp]
theorem autEquiv_apply (X : FiniteProjectiveModule.{v} R) (f : Aut X) (x : X) :
    X.autEquiv f x = f.asIso.hom x :=
  (rfl)

@[simp]
theorem autEquiv_symm_apply (X : FiniteProjectiveModule.{v} R) (g : X ≃ₗ[R] X) (x : X) :
    (X.autEquiv.symm g).asIso.hom x = g x :=
  (rfl)

/-! ### Free modules -/

/-- The free module `R^l` as a finitely generated projective module. -/
abbrev free (R : Type u) [Ring R] (l : Type w) [Finite l] :
    FiniteProjectiveModule.{max u w} R where
  carrier := l → R

/-- Over a principal ideal domain, a finitely generated projective module is isomorphic to `Rⁿ`,
where `n` is its rank. -/
theorem nonempty_iso_free {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (X : FiniteProjectiveModule.{u} R) : Nonempty (X ≅ free R (Fin (finrank R X))) := by
  have : Module.Free R X := Module.free_of_finite_type_torsion_free'
  exact ⟨isoMk (LinearEquiv.ofFinrankEq X (Fin (finrank R X) → R) (by simp))⟩

/-! ### The symmetric monoidal structure -/

/-- The direct sum of finitely generated projective modules and of linear equivalences. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (FiniteProjectiveModule.{v} R) where
  tensorObj X Y := { carrier := X × Y }
  tensorUnit := { carrier := PUnit }
  tensorHom f g := LinearEquiv.prodCongr f g
  whiskerLeft X _ _ f := LinearEquiv.prodCongr (.refl R X) f
  whiskerRight f Y := LinearEquiv.prodCongr f (.refl R Y)
  associator X Y Z := isoMk (.prodAssoc R X Y Z)
  leftUnitor _ := isoMk .uniqueProd
  rightUnitor _ := isoMk .prodUnique

section Apply

variable {X Y X' Y' : FiniteProjectiveModule.{v} R}

@[simp]
theorem tensorHom_apply (f : X ⟶ X') (g : Y ⟶ Y') (x : X × Y) :
    (f ⊗ₘ g) x = (f x.1, g x.2) :=
  (rfl)

@[simp]
theorem whiskerLeft_apply (X : FiniteProjectiveModule.{v} R) (f : Y ⟶ Y') (x : X × Y) :
    (X ◁ f) x = (x.1, f x.2) :=
  (rfl)

@[simp]
theorem whiskerRight_apply (f : X ⟶ X') (Y : FiniteProjectiveModule.{v} R) (x : X × Y) :
    (f ▷ Y) x = (f x.1, x.2) :=
  (rfl)

variable (X Y) (Z : FiniteProjectiveModule.{v} R)

@[simp]
theorem associator_hom_apply (x : (X × Y) × Z) : (α_ X Y Z).hom x = (x.1.1, x.1.2, x.2) :=
  (rfl)

@[simp]
theorem associator_inv_apply (x : X × Y × Z) : (α_ X Y Z).inv x = ((x.1, x.2.1), x.2.2) :=
  (rfl)

@[simp]
theorem leftUnitor_hom_apply (x : PUnit × X) : (λ_ X).hom x = x.2 :=
  (rfl)

@[simp]
theorem leftUnitor_inv_apply (x : X) : (λ_ X).inv x = (0, x) :=
  (rfl)

@[simp]
theorem rightUnitor_hom_apply (x : X × PUnit) : (ρ_ X).hom x = x.1 :=
  (rfl)

@[simp]
theorem rightUnitor_inv_apply (x : X) : (ρ_ X).inv x = (x, 0) :=
  (rfl)

end Apply

/-- **Finitely generated projective modules are a monoidal category under direct sum**, with unit
the zero module. -/
instance instMonoidalCategory : MonoidalCategory (FiniteProjectiveModule.{v} R) where
  tensorHom_def _ _ := by ext x; simp
  id_tensorHom_id _ _ := by ext x; simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext x; simp
  whiskerLeft_id _ _ := by ext x; simp
  id_whiskerRight _ _ := by ext x; simp
  associator_naturality _ _ _ := by ext x; simp
  leftUnitor_naturality _ := by ext x; simp
  rightUnitor_naturality _ := by ext x; simp
  pentagon _ _ _ _ := by ext x; simp
  triangle _ _ := by ext x; simp

-- `simp` needs this form: `LinearEquiv.prodComm_apply` is about `X × Y`, and does not match at the
-- underlying module of `X ⊗ Y`. Below, `↓` applies it before `hom_isoMk_hom` rewrites the braiding
-- to `LinearEquiv.prodComm`.
private theorem isoMk_prodComm_hom_apply (X Y : FiniteProjectiveModule.{v} R) (x : X × Y) :
    (isoMk (.prodComm R X Y) : X ⊗ Y ≅ Y ⊗ X).hom x = x.swap :=
  (isoMk_hom_apply _ _).trans <| LinearEquiv.prodComm_apply _ _ _ x

/-- The direct sum is symmetric monoidal, with braiding exchanging the two summands. -/
instance instSymmetricCategory : SymmetricCategory (FiniteProjectiveModule.{v} R) where
  braiding X Y := isoMk (.prodComm R X Y)
  braiding_naturality_right _ _ _ _ := by ext x; simp [↓isoMk_prodComm_hom_apply]
  braiding_naturality_left _ _ := by ext x; simp [↓isoMk_prodComm_hom_apply]
  hexagon_forward _ _ _ := by ext x; simp [↓isoMk_prodComm_hom_apply]
  hexagon_reverse _ _ _ := by ext x; simp [↓isoMk_prodComm_hom_apply]
  symmetry _ _ := by ext x; simp [↓isoMk_prodComm_hom_apply]

@[simp]
theorem braiding_hom_apply (X Y : FiniteProjectiveModule.{v} R) (x : X × Y) :
    (β_ X Y).hom x = x.swap :=
  (rfl)

@[simp]
theorem braiding_inv_apply (X Y : FiniteProjectiveModule.{v} R) (x : Y × X) :
    (β_ X Y).inv x = x.swap :=
  (rfl)

/-! ### Translations are faithful -/

/-- **Right translations are faithful**: a linear equivalence `f` is determined by `f ⊗ 𝟙`. -/
theorem whiskerRight_injective (X Y Z : FiniteProjectiveModule.{v} R) :
    Function.Injective fun f : X ⟶ Y ↦ f ▷ Z := fun f g h ↦ by
  ext x
  simpa using congr(($h ((x, 0) : X × Z)).1)

/-- **Left translations are faithful**: a linear equivalence `f` is determined by `𝟙 ⊗ f`. -/
theorem whiskerLeft_injective (X Y Z : FiniteProjectiveModule.{v} R) :
    Function.Injective fun f : Y ⟶ Z ↦ X ◁ f := fun f g h ↦ by
  ext x
  simpa using congr(($h ((0, x) : X × Y)).2)

instance (X : FiniteProjectiveModule.{v} R) : (tensorLeft X).Faithful where
  map_injective h := whiskerLeft_injective _ _ _ h

instance (X : FiniteProjectiveModule.{v} R) : (tensorRight X).Faithful where
  map_injective h := whiskerRight_injective _ _ _ h

/-! ### Duality -/

section Dual

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (R : Type u) [CommRing R]

/-- **The duality functor** of the groupoid of finitely generated projective modules: it sends `X`
to `Module.Dual R X` and a linear equivalence `f` to the inverse transpose `φ ↦ φ ∘ f⁻¹`. -/
-- Exposed so that functionals on `X` are elements of `(dual R).obj X`.
@[expose, implicit_reducible]
def dual : FiniteProjectiveModule.{u} R ⥤ FiniteProjectiveModule.{u} R where
  obj X := { carrier := Dual R X }
  map f := LinearEquiv.dualMap (ConcreteCategory.hom f).symm
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R}

/-- Duality sends a linear equivalence `f` to its inverse transpose `φ ↦ φ ∘ f⁻¹`. -/
@[simp]
theorem dual_map_apply {X Y : FiniteProjectiveModule.{u} R} (f : X ⟶ Y) (φ : Dual R X) :
    (dual R).map f φ = (ConcreteCategory.hom f).symm.dualMap φ :=
  (rfl)

/-- The dual of a direct sum is the direct sum of the duals, and the dual of zero is zero. -/
noncomputable instance : (dual R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (X := 𝟙_ _) (Y := (dual R).obj (𝟙_ _)) <|
        .ofSubsingleton PUnit (Dual R PUnit)
      μIso X Y := isoMk (X := (dual R).obj X ⊗ (dual R).obj Y) (Y := (dual R).obj (X ⊗ Y))
        (dualProdDualEquivDual R X Y)
      -- In each identity both sides are functionals on a direct sum, and their values are by
      -- definition the same sum of values of the given functionals, up to the law of `R` named.
      μIso_hom_natural_left _ _ := by ext; exact LinearMap.ext fun _ ↦ rfl
      μIso_hom_natural_right _ _ := by ext; exact LinearMap.ext fun _ ↦ rfl
      associativity _ _ _ := by ext; exact LinearMap.ext fun _ ↦ add_assoc _ _ _
      left_unitality _ := by ext; exact LinearMap.ext fun _ ↦ (zero_add _).symm
      right_unitality _ := by ext; exact LinearMap.ext fun _ ↦ (add_zero _).symm }

/-- The tensorator of duality sends a pair of functionals to the functional
`(x, y) ↦ φ x + ψ y` on the direct sum. -/
@[simp]
theorem dual_μ_apply (X Y : FiniteProjectiveModule.{u} R) (φ : Dual R X × Dual R Y) :
    μ (dual R) X Y φ = φ.1.coprod φ.2 :=
  (rfl)

/-- The inverse of the tensorator of duality restricts a functional to the two summands. -/
@[simp]
theorem dual_δ_apply (X Y : FiniteProjectiveModule.{u} R) (φ : Dual R (X × Y)) :
    δ (dual R) X Y φ = (φ ∘ₗ LinearMap.inl R X Y, φ ∘ₗ LinearMap.inr R X Y) :=
  (rfl)

noncomputable instance : (dual R).Braided where
  braided X Y := by
    ext φ
    -- At `(y, x)` the two sides are `φ.1 x + φ.2 y` and `φ.2 y + φ.1 x` by definition.
    exact LinearMap.ext fun _ ↦ add_comm _ _

end Dual

/-! ### Comparison with the category of finitely generated projective modules -/

variable (R) in
/-- The groupoid of finitely generated projective modules is equivalent to the core of the full
subcategory of `ModuleCat R` on these modules. The monoidal structures are different: for
commutative `R` that subcategory carries the tensor product over `R`, and this groupoid the direct
sum. -/
-- Exposed so that the underlying module of `(equivalenceCore R).inverse.obj X` is that of `X`.
@[expose]
def equivalenceCore :
    FiniteProjectiveModule.{u} R ≌ Core (finiteProjectiveModules R).FullSubcategory where
  functor :=
    { obj X := .mk ⟨ModuleCat.of R X, finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩
      map f := .mk ((finiteProjectiveModules R).isoMk
        (ConcreteCategory.hom f).toModuleIso) }
  inverse :=
    { obj X :=
        have := (finiteProjectiveModules_iff.1 X.of.property).1
        have := (finiteProjectiveModules_iff.1 X.of.property).2
        { carrier := X.of.obj }
      map f := (((finiteProjectiveModules R).ι.mapIso f.iso).toLinearEquiv) }
  unitIso := NatIso.ofComponents fun X ↦ isoMk (.refl R X)
  counitIso := NatIso.ofComponents fun X ↦ Core.isoMk (Iso.refl _)

/-- The comparison with the core keeps the underlying module. -/
@[simp]
theorem equivalenceCore_functor_obj_of_obj (X : FiniteProjectiveModule.{u} R) :
    ((equivalenceCore R).functor.obj X).of.obj = ModuleCat.of R X :=
  (rfl)

/-- The comparison with the core sends a linear equivalence to the isomorphism of `ModuleCat R`
which it defines. -/
@[simp]
theorem equivalenceCore_functor_map_iso {X Y : FiniteProjectiveModule.{u} R} (f : X ⟶ Y) :
    ((equivalenceCore R).functor.map f).iso =
      (finiteProjectiveModules R).isoMk (ConcreteCategory.hom f).toModuleIso :=
  (rfl)

/-- The inverse comparison sends an isomorphism of `ModuleCat R` to the linear equivalence with the
same values. -/
@[simp]
theorem equivalenceCore_inverse_map_apply
    {X Y : Core (finiteProjectiveModules R).FullSubcategory} (f : X ⟶ Y) (x : X.of.obj) :
    (equivalenceCore R).inverse.map f x = f.iso.hom.hom x :=
  (rfl)

end FiniteProjectiveModule

end TauCeti
