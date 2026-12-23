/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.Hom

/-!
# The category of relative Hopf modules

Let `H` be a bialgebra over a commutative semiring `R`, and let `A` be an `H`-comodule algebra. A
*relative Hopf module* is an `A`-module with a coaction of `H` that is compatible with the coaction
on `A` (`TauCeti.IsRelativeHopfModule`). This file bundles them into a category. The morphisms are
the `A`-linear maps that commute with the coactions.

If `H` and `A` are commutative, then the affine monoid scheme `G = Spec H` acts on `X = Spec A`, and
a relative Hopf module is a `G`-equivariant quasi-coherent module on `X`.

The category is `R`-linear.

## Main definitions

* `TauCeti.RelativeHopfModuleCat R H A`: the category of relative Hopf modules.
* `TauCeti.RelativeHopfModuleCat.toModuleCat`: the functor that forgets the coaction.
* `TauCeti.RelativeHopfModuleCat.Hom.toComoduleHom`: the underlying morphism of comodules.
* `TauCeti.RelativeHopfModuleCat.toComoduleHomLinearMap`: this morphism as an `R`-linear function.
* `TauCeti.RelativeHopfModuleCat.isoToLinearEquiv`: the `A`-linear equivalence that underlies an
  isomorphism.

## References

* M. Takeuchi, *Relative Hopf modules: equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.5.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe w u v t

namespace TauCeti

open Comodule (coact)

variable (R : Type u) (H : Type v) (A : Type t) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The category of relative Hopf modules over the `H`-comodule algebra `A`: the `A`-modules with a
compatible coaction of `H`. The morphisms are the `A`-linear maps that commute with the
coactions. -/
structure RelativeHopfModuleCat where
  /-- The underlying type. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [moduleBase : Module R carrier]
  [module : Module A carrier]
  [isScalarTower : IsScalarTower R A carrier]
  [comodule : Comodule R H carrier]
  [isRelativeHopfModule : IsRelativeHopfModule R H A carrier]

namespace RelativeHopfModuleCat

attribute [instance] addCommGroup moduleBase module isScalarTower comodule isRelativeHopfModule

variable {R H A}

instance : CoeSort (RelativeHopfModuleCat.{w} R H A) (Type w) :=
  ⟨carrier⟩

attribute [coe] carrier

variable (R H A) in
/-- The relative Hopf module with underlying type `N`. -/
abbrev of (N : Type w) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [Comodule R H N] [IsRelativeHopfModule R H A N] : RelativeHopfModuleCat.{w} R H A :=
  ⟨N⟩

/-- A morphism of relative Hopf modules: an `A`-linear map that commutes with the coactions. -/
structure Hom (X Y : RelativeHopfModuleCat.{w} R H A) where
  /-- The underlying `A`-linear map. -/
  hom : X →ₗ[A] Y
  /-- The underlying map commutes with the coactions. -/
  map_coact (x : X) : coact (R := R) (C := H) (hom x) =
    (hom.restrictScalars R).rTensor H (coact x)

instance : Category (RelativeHopfModuleCat.{w} R H A) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun x ↦ by simp⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x ↦ by
    rw [LinearMap.comp_apply, g.map_coact, f.map_coact, ← LinearMap.rTensor_comp_apply,
      LinearMap.restrictScalars_comp]⟩

variable {X Y Z : RelativeHopfModuleCat.{w} R H A}

/-- Two morphisms are equal if their underlying linear maps are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

theorem hom_injective : Function.Injective (Hom.hom : (X ⟶ Y) → (X →ₗ[A] Y)) :=
  fun _ _ ↦ hom_ext

@[simp]
theorem id_hom (X : RelativeHopfModuleCat.{w} R H A) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

/-- The morphism of `H`-comodules that underlies a morphism of relative Hopf modules. -/
def Hom.toComoduleHom (f : X ⟶ Y) : Comodule.Hom R H X Y where
  toLinearMap := f.hom.restrictScalars R
  map_coact := LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.rTensor_def, LinearMap.restrictScalars_apply]
      using (f.map_coact x).symm

@[simp]
theorem Hom.toComoduleHom_toLinearMap (f : X ⟶ Y) :
    (Hom.toComoduleHom f).toLinearMap = f.hom.restrictScalars R :=
  (rfl)

@[simp]
theorem Hom.toComoduleHom_apply (f : X ⟶ Y) (x : X) : Hom.toComoduleHom f x = f.hom x :=
  (rfl)

@[simp]
theorem Hom.toComoduleHom_id (X : RelativeHopfModuleCat.{w} R H A) :
    Hom.toComoduleHom (𝟙 X) = Comodule.Hom.id R H X :=
  Comodule.Hom.ext fun _ ↦ by
    simp only [Hom.toComoduleHom_apply, id_hom, LinearMap.id_apply, Comodule.Hom.id_apply]

@[simp]
theorem Hom.toComoduleHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toComoduleHom (f ≫ g) = (Hom.toComoduleHom g).comp (Hom.toComoduleHom f) :=
  Comodule.Hom.ext fun _ ↦ by
    simp only [Hom.toComoduleHom_apply, comp_hom, LinearMap.comp_apply, Comodule.Hom.coe_comp,
      Function.comp_apply]

/-- The morphism given by an `A`-linear map that commutes with the coactions. -/
abbrev homMk (f : X →ₗ[A] Y) (hf : ∀ x, coact (R := R) (C := H) (f x) =
    (f.restrictScalars R).rTensor H (coact x)) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The isomorphism given by an `A`-linear equivalence that commutes with the coactions. -/
def isoMk (e : X ≃ₗ[A] Y) (he : ∀ x, coact (R := R) (C := H) (e x) =
    (e.toLinearMap.restrictScalars R).rTensor H (coact x)) : X ≅ Y where
  -- `he` applies as it stands: `e.toLinearMap` has the same underlying function as `e`.
  hom := homMk e.toLinearMap he
  inv := homMk e.symm.toLinearMap fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [he, ← LinearMap.rTensor_comp_apply, ← LinearMap.restrictScalars_comp]
    simp
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem isoMk_hom_hom (e : X ≃ₗ[A] Y) (he) : (isoMk (R := R) (H := H) e he).hom.hom = e :=
  (rfl)

@[simp]
theorem isoMk_inv_hom (e : X ≃ₗ[A] Y) (he) :
    (isoMk (R := R) (H := H) e he).inv.hom = e.symm :=
  (rfl)

/-! ### The linear structure -/

instance : Zero (X ⟶ Y) := ⟨homMk 0 fun x ↦ by simp⟩

instance : Add (X ⟶ Y) := ⟨fun f g ↦ homMk (f.hom + g.hom) fun x ↦ by
  simp only [LinearMap.add_apply, map_add, f.map_coact, g.map_coact,
    LinearMap.restrictScalars_add, LinearMap.rTensor_add]⟩

instance : Neg (X ⟶ Y) := ⟨fun f ↦ homMk (-f.hom) fun x ↦ by
  simp only [LinearMap.neg_apply, map_neg, f.map_coact, LinearMap.restrictScalars_neg,
    LinearMap.rTensor_neg]⟩

@[simp]
theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  (rfl)

@[simp]
theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom :=
  (rfl)

instance : Sub (X ⟶ Y) := ⟨fun f g ↦ homMk (f.hom - g.hom) fun x ↦ by
  rw [sub_eq_add_neg, ← neg_hom, ← add_hom]
  exact (f + -g).map_coact x⟩

instance : SMul R (X ⟶ Y) := ⟨fun c f ↦ homMk (c • f.hom) fun x ↦ by
  rw [LinearMap.smul_apply, map_smul, f.map_coact, LinearMap.restrictScalars_smul,
    LinearMap.rTensor_smul, LinearMap.smul_apply]⟩

instance : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦ homMk (n • f.hom) fun x ↦ by
  rw [LinearMap.smul_apply, map_nsmul, f.map_coact, LinearMap.restrictScalars_smul,
    ← LinearMap.coe_rTensorHom, map_nsmul, LinearMap.smul_apply]⟩

instance : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦ homMk (n • f.hom) fun x ↦ by
  rw [LinearMap.smul_apply, map_zsmul, f.map_coact, LinearMap.restrictScalars_smul,
    ← LinearMap.coe_rTensorHom, map_zsmul, LinearMap.smul_apply]⟩

@[simp]
theorem zero_hom : (0 : X ⟶ Y).hom = 0 :=
  (rfl)

@[simp]
theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom :=
  (rfl)

@[simp]
theorem smul_hom (c : R) (f : X ⟶ Y) : (c • f).hom = c • f.hom :=
  (rfl)

@[simp]
theorem nsmul_hom (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  (rfl)

@[simp]
theorem zsmul_hom (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  (rfl)

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup (M₁ := X ⟶ Y) (fun f ↦ f.hom) hom_injective zero_hom add_hom
    neg_hom sub_hom (fun f n ↦ nsmul_hom n f) fun f n ↦ zsmul_hom n f

/-- The underlying linear map as an additive map. -/
def homAddHom : (X ⟶ Y) →+ (X →ₗ[A] Y) where
  toFun f := f.hom
  map_zero' := zero_hom
  map_add' := add_hom

@[simp]
theorem homAddHom_apply (f : X ⟶ Y) : homAddHom f = f.hom :=
  (rfl)

instance : Module R (X ⟶ Y) :=
  Function.Injective.module R (homAddHom (X := X) (Y := Y))
    (fun f g h ↦ hom_injective ((homAddHom_apply f).symm.trans (h.trans (homAddHom_apply g))))
    fun c f ↦ by simp only [homAddHom_apply, smul_hom]

instance : Preadditive (RelativeHopfModuleCat.{w} R H A) where
  add_comp _ _ _ f g h := hom_ext (by simp only [comp_hom, add_hom, LinearMap.comp_add])
  comp_add _ _ _ f g h := hom_ext (by simp only [comp_hom, add_hom, LinearMap.add_comp])

instance : Linear R (RelativeHopfModuleCat.{w} R H A) where
  smul_comp _ _ _ c f g := hom_ext <| LinearMap.ext fun x ↦ by
    simp only [comp_hom, smul_hom, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower]
  comp_smul _ _ _ f c g := hom_ext <| LinearMap.ext fun x ↦ by simp

/-- The underlying morphism of comodules as an `R`-linear function. -/
def toComoduleHomLinearMap : (X ⟶ Y) →ₗ[R] Comodule.Hom R H X Y where
  toFun := Hom.toComoduleHom
  map_add' f g := Comodule.Hom.ext fun x ↦ by
    simp only [Hom.toComoduleHom_apply, add_hom, LinearMap.add_apply, Comodule.Hom.add_apply]
  map_smul' c f := Comodule.Hom.ext fun x ↦ by
    simp only [Hom.toComoduleHom_apply, smul_hom, LinearMap.smul_apply, Comodule.Hom.smul_apply,
      RingHom.id_apply]

@[simp]
theorem toComoduleHomLinearMap_apply (f : X ⟶ Y) :
    toComoduleHomLinearMap f = Hom.toComoduleHom f :=
  (rfl)

@[simp]
theorem Hom.toComoduleHom_zero : Hom.toComoduleHom (0 : X ⟶ Y) = 0 :=
  by rw [← toComoduleHomLinearMap_apply, map_zero]

@[simp]
theorem Hom.toComoduleHom_add (f g : X ⟶ Y) :
    Hom.toComoduleHom (f + g) = Hom.toComoduleHom f + Hom.toComoduleHom g :=
  by simp only [← toComoduleHomLinearMap_apply, map_add]

@[simp]
theorem Hom.toComoduleHom_smul (c : R) (f : X ⟶ Y) :
    Hom.toComoduleHom (c • f) = c • Hom.toComoduleHom f :=
  by simp only [← toComoduleHomLinearMap_apply, map_smul]

@[simp]
theorem Hom.toComoduleHom_nsmul (n : ℕ) (f : X ⟶ Y) :
    Hom.toComoduleHom (n • f) = n • Hom.toComoduleHom f :=
  by simp only [← toComoduleHomLinearMap_apply, map_nsmul]

@[simp]
theorem Hom.toComoduleHom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    Hom.toComoduleHom (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.toComoduleHom (f i) :=
  by simp only [← toComoduleHomLinearMap_apply, map_sum]

/-! ### The forgetful functor -/

variable (R H A) in
/-- The functor to `A`-modules that forgets the coaction. -/
-- Exposed: `RelativeHopfModuleCat/Monoidal.lean` needs `(toModuleCat R H A).obj X` to unfold to
-- `X`.
@[expose, simps]
def toModuleCat : RelativeHopfModuleCat.{w} R H A ⥤ ModuleCat.{w} A where
  obj X := .of A X
  map f := ModuleCat.ofHom f.hom

instance : (toModuleCat.{w} R H A).Faithful where
  -- `(toModuleCat R H A).map f` is `ModuleCat.ofHom f.hom` by definition, so the underlying
  -- linear map of `h` is the equality of the two `hom` fields.
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

instance : (toModuleCat.{w} R H A).Additive where

open scoped ModuleCat.Algebra in
/-- The forgetful functor is `R`-linear, where `R` acts on an `A`-module through `A`. -/
instance : (toModuleCat.{w} R H A).Linear R where
  -- Both sides are evaluated pointwise: `c` acts on a morphism of `A`-modules through the values.
  map_smul f c := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (algebraMap_smul A c (f.hom x)).symm

instance : (toModuleCat.{w} R H A).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let e : X ≃ₗ[A] Y := (asIso ((toModuleCat R H A).map f)).toLinearEquiv
    -- The morphism of `asIso (map f)` is `map f`, which is `ModuleCat.ofHom f.hom` by definition.
    have he : e.toLinearMap = f.hom := by ext; rfl
    have hc (x : X) : coact (R := R) (C := H) (e x) =
        (e.toLinearMap.restrictScalars R).rTensor H (coact x) := by
      rw [← LinearEquiv.coe_toLinearMap, he, f.map_coact]
    have hf : (isoMk e hc).hom = f := hom_ext (by rw [isoMk_hom_hom, he])
    exact hf ▸ (isoMk e hc).isIso_hom

/-- The `A`-linear equivalence that underlies an isomorphism of relative Hopf modules. -/
def isoToLinearEquiv (e : X ≅ Y) : X ≃ₗ[A] Y :=
  ((toModuleCat R H A).mapIso e).toLinearEquiv

-- The lemmas on `isoToLinearEquiv` below hold by its definition: `toModuleCat` and
-- `Iso.toLinearEquiv` keep the underlying functions.
@[simp]
theorem isoToLinearEquiv_apply (e : X ≅ Y) (x : X) : isoToLinearEquiv e x = e.hom.hom x :=
  (rfl)

@[simp]
theorem isoToLinearEquiv_symm_apply (e : X ≅ Y) (y : Y) :
    (isoToLinearEquiv e).symm y = e.inv.hom y :=
  (rfl)

/-- The identity isomorphism underlies the identity linear equivalence. -/
@[simp]
theorem isoToLinearEquiv_refl (X : RelativeHopfModuleCat.{w} R H A) :
    isoToLinearEquiv (Iso.refl X) = LinearEquiv.refl A X :=
  (rfl)

/-- The inverse isomorphism underlies the inverse linear equivalence. -/
@[simp]
theorem isoToLinearEquiv_symm (e : X ≅ Y) :
    isoToLinearEquiv e.symm = (isoToLinearEquiv e).symm :=
  (rfl)

/-- A composite isomorphism underlies the composite linear equivalence. -/
@[simp]
theorem isoToLinearEquiv_trans (e : X ≅ Y) (f : Y ≅ Z) :
    isoToLinearEquiv (e ≪≫ f) = (isoToLinearEquiv e).trans (isoToLinearEquiv f) :=
  (rfl)

@[simp]
theorem isoToLinearEquiv_isoMk (e : X ≃ₗ[A] Y) (he) :
    isoToLinearEquiv (isoMk (R := R) (H := H) e he) = e :=
  LinearEquiv.ext fun x ↦ by
    rw [isoToLinearEquiv_apply, isoMk_hom_hom, LinearEquiv.coe_toLinearMap]

end RelativeHopfModuleCat

end TauCeti
