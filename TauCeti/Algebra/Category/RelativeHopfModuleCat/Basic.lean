/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.Algebra.Coalgebra.Comodule.Inverse

/-!
# The category of relative Hopf modules

Let `H` be a bialgebra over a commutative semiring `R`, and let `A` be an `H`-comodule algebra. A
*relative Hopf module* is an `A`-module with a coaction of `H` that is compatible with the coaction
on `A` (`TauCeti.IsRelativeHopfModule`). This file bundles them into a category. The morphisms are
the `A`-linear maps that commute with the coactions.

If `R` is a commutative ring, `H` is a commutative Hopf algebra and `A` is commutative, then the
affine group scheme `G = Spec H` acts on `X = Spec A`, and a relative Hopf module is a
`G`-equivariant quasi-coherent module on `X`.

The category is `R`-linear, and so is the functor that forgets the coaction. This functor is
faithful and reflects isomorphisms.

## Main definitions

* `TauCeti.RelativeHopfModuleCat R H A`: the category of relative Hopf modules.
* `TauCeti.RelativeHopfModuleCat.ofHom`, `TauCeti.RelativeHopfModuleCat.isoMk`: the morphism of an
  `A`-linear map and the isomorphism of an `A`-linear equivalence that commute with the coactions.
* `TauCeti.RelativeHopfModuleCat.isoToLinearEquiv`: the `A`-linear equivalence that underlies an
  isomorphism.
* `TauCeti.RelativeHopfModuleCat.toModuleCat`: the functor that forgets the coaction.
* `TauCeti.RelativeHopfModuleCat.Hom.toComoduleHom`: the morphism of comodules that underlies a
  morphism, with `TauCeti.RelativeHopfModuleCat.toComoduleHomLinearMap` as its `R`-linear version.

## Main results

* `TauCeti.RelativeHopfModuleCat.isIso_iff_bijective`: a morphism is an isomorphism if and only if
  it is bijective.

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

@[simp]
theorem coe_of (N : Type w) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [Comodule R H N] [IsRelativeHopfModule R H A N] : (of R H A N : Type w) = N :=
  (rfl)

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

/-- The morphism given by an `A`-linear map that commutes with the coactions. -/
abbrev ofHom (f : X →ₗ[A] Y) (hf : ∀ x, coact (R := R) (C := H) (f x) =
    (f.restrictScalars R).rTensor H (coact x)) : X ⟶ Y :=
  ⟨f, hf⟩

@[simp]
theorem hom_ofHom (f : X →ₗ[A] Y) (hf) : (ofHom (R := R) (H := H) f hf).hom = f :=
  (rfl)

@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom f.map_coact = f :=
  (rfl)

/-- Two morphisms are equal if their underlying linear maps are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

theorem hom_injective : Function.Injective (Hom.hom : (X ⟶ Y) → (X →ₗ[A] Y)) :=
  fun _ _ ↦ hom_ext

@[simp]
theorem hom_id (X : RelativeHopfModuleCat.{w} R H A) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

@[simp]
theorem inv_hom_apply (e : X ≅ Y) (x : X) : e.inv.hom (e.hom.hom x) = x := by
  rw [← LinearMap.comp_apply, ← hom_comp, e.hom_inv_id, hom_id, LinearMap.id_apply]

@[simp]
theorem hom_inv_apply (e : X ≅ Y) (y : Y) : e.hom.hom (e.inv.hom y) = y := by
  rw [← LinearMap.comp_apply, ← hom_comp, e.inv_hom_id, hom_id, LinearMap.id_apply]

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
    simp only [Hom.toComoduleHom_apply, hom_id, LinearMap.id_apply, Comodule.Hom.id_apply]

@[simp]
theorem Hom.toComoduleHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toComoduleHom (f ≫ g) = (Hom.toComoduleHom g).comp (Hom.toComoduleHom f) :=
  Comodule.Hom.ext fun _ ↦ by
    simp only [Hom.toComoduleHom_apply, hom_comp, LinearMap.comp_apply, Comodule.Hom.coe_comp,
      Function.comp_apply]

/-- The isomorphism given by an `A`-linear equivalence that commutes with the coactions. -/
def isoMk (e : X ≃ₗ[A] Y) (he : ∀ x, coact (R := R) (C := H) (e x) =
    (e.toLinearMap.restrictScalars R).rTensor H (coact x)) : X ≅ Y where
  -- `he` applies as it stands: `e.toLinearMap` has the same underlying function as `e`.
  hom := ofHom e.toLinearMap he
  inv := ofHom e.symm.toLinearMap <| Comodule.Hom.coact_apply_of_toLinearMap_eq
    ⟨e.symm.toLinearMap.restrictScalars R,
      (Hom.toComoduleHom (ofHom e.toLinearMap he)).map_coact_of_comp_eq_id
        (LinearMap.ext fun x ↦ by simp) (LinearMap.ext fun y ↦ by simp)⟩ rfl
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

instance : Zero (X ⟶ Y) := ⟨ofHom 0 fun x ↦ by simp⟩

instance : Add (X ⟶ Y) := ⟨fun f g ↦ ofHom (f.hom + g.hom) fun x ↦ by
  simp only [LinearMap.add_apply, map_add, f.map_coact, g.map_coact,
    LinearMap.restrictScalars_add, LinearMap.rTensor_add]⟩

instance : Neg (X ⟶ Y) := ⟨fun f ↦ ofHom (-f.hom) fun x ↦ by
  simp only [LinearMap.neg_apply, map_neg, f.map_coact, LinearMap.restrictScalars_neg,
    LinearMap.rTensor_neg]⟩

@[simp]
theorem hom_add (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  (rfl)

@[simp]
theorem hom_neg (f : X ⟶ Y) : (-f).hom = -f.hom :=
  (rfl)

instance : Sub (X ⟶ Y) := ⟨fun f g ↦ ofHom (f.hom - g.hom) fun x ↦ by
  rw [sub_eq_add_neg, ← hom_neg, ← hom_add]
  exact (f + -g).map_coact x⟩

instance : SMul R (X ⟶ Y) := ⟨fun c f ↦ ofHom (c • f.hom) fun x ↦ by
  rw [LinearMap.smul_apply, map_smul, f.map_coact, LinearMap.restrictScalars_smul,
    LinearMap.rTensor_smul, LinearMap.smul_apply]⟩

instance : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦ ofHom (n • f.hom) fun x ↦ by
  rw [LinearMap.smul_apply, map_nsmul, f.map_coact, LinearMap.restrictScalars_smul,
    ← LinearMap.coe_rTensorHom, map_nsmul, LinearMap.smul_apply]⟩

instance : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦ ofHom (n • f.hom) fun x ↦ by
  rw [LinearMap.smul_apply, map_zsmul, f.map_coact, LinearMap.restrictScalars_smul,
    ← LinearMap.coe_rTensorHom, map_zsmul, LinearMap.smul_apply]⟩

@[simp]
theorem hom_zero : (0 : X ⟶ Y).hom = 0 :=
  (rfl)

@[simp]
theorem hom_sub (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom :=
  (rfl)

@[simp]
theorem hom_smul (c : R) (f : X ⟶ Y) : (c • f).hom = c • f.hom :=
  (rfl)

@[simp]
theorem hom_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  (rfl)

@[simp]
theorem hom_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  (rfl)

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup (M₁ := X ⟶ Y) (fun f ↦ f.hom) hom_injective hom_zero hom_add
    hom_neg hom_sub (fun f n ↦ hom_nsmul n f) fun f n ↦ hom_zsmul n f

/-- The underlying linear map as an additive map. -/
def homAddHom : (X ⟶ Y) →+ (X →ₗ[A] Y) where
  toFun f := f.hom
  map_zero' := hom_zero
  map_add' := hom_add

@[simp]
theorem homAddHom_apply (f : X ⟶ Y) : homAddHom f = f.hom :=
  (rfl)

@[simp]
theorem hom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  simp only [← homAddHom_apply, map_sum]

instance : Module R (X ⟶ Y) :=
  Function.Injective.module R (homAddHom (X := X) (Y := Y))
    (fun f g h ↦ hom_injective ((homAddHom_apply f).symm.trans (h.trans (homAddHom_apply g))))
    fun c f ↦ by simp only [homAddHom_apply, hom_smul]

instance : Preadditive (RelativeHopfModuleCat.{w} R H A) where
  add_comp _ _ _ f g h := hom_ext (by simp only [hom_comp, hom_add, LinearMap.comp_add])
  comp_add _ _ _ f g h := hom_ext (by simp only [hom_comp, hom_add, LinearMap.add_comp])

instance : Linear R (RelativeHopfModuleCat.{w} R H A) where
  smul_comp _ _ _ c f g := hom_ext <| LinearMap.ext fun x ↦ by
    simp only [hom_comp, hom_smul, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower]
  comp_smul _ _ _ f c g := hom_ext <| LinearMap.ext fun x ↦ by simp

/-- `Hom.toComoduleHom` as an `R`-linear map. -/
def toComoduleHomLinearMap : (X ⟶ Y) →ₗ[R] Comodule.Hom R H X Y where
  toFun := Hom.toComoduleHom
  map_add' f g := Comodule.Hom.ext fun x ↦ by
    simp only [Hom.toComoduleHom_apply, hom_add, LinearMap.add_apply, Comodule.Hom.add_apply]
  map_smul' c f := Comodule.Hom.ext fun x ↦ by
    simp only [Hom.toComoduleHom_apply, hom_smul, LinearMap.smul_apply, Comodule.Hom.smul_apply,
      RingHom.id_apply]

@[simp]
theorem toComoduleHomLinearMap_apply (f : X ⟶ Y) :
    toComoduleHomLinearMap f = Hom.toComoduleHom f :=
  (rfl)

@[simp]
theorem Hom.toComoduleHom_zero : Hom.toComoduleHom (0 : X ⟶ Y) = 0 := by
  rw [← toComoduleHomLinearMap_apply, map_zero]

@[simp]
theorem Hom.toComoduleHom_add (f g : X ⟶ Y) :
    Hom.toComoduleHom (f + g) = Hom.toComoduleHom f + Hom.toComoduleHom g := by
  simp only [← toComoduleHomLinearMap_apply, map_add]

@[simp]
theorem Hom.toComoduleHom_smul (c : R) (f : X ⟶ Y) :
    Hom.toComoduleHom (c • f) = c • Hom.toComoduleHom f := by
  simp only [← toComoduleHomLinearMap_apply, map_smul]

@[simp]
theorem Hom.toComoduleHom_nsmul (n : ℕ) (f : X ⟶ Y) :
    Hom.toComoduleHom (n • f) = n • Hom.toComoduleHom f := by
  simp only [← toComoduleHomLinearMap_apply, map_nsmul]

@[simp]
theorem Hom.toComoduleHom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    Hom.toComoduleHom (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.toComoduleHom (f i) := by
  simp only [← toComoduleHomLinearMap_apply, map_sum]

/-! ### The forgetful functor -/

variable (R H A) in
-- Exposed: `RelativeHopfModuleCat/Monoidal.lean` needs `(toModuleCat R H A).obj X` to unfold to
-- `X`.
/-- The functor to `A`-modules that forgets the coaction. -/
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

/-- The `A`-linear equivalence that underlies an isomorphism of relative Hopf modules. -/
def isoToLinearEquiv (e : X ≅ Y) : X ≃ₗ[A] Y :=
  ((toModuleCat R H A).mapIso e).toLinearEquiv

-- The lemmas on `isoToLinearEquiv` below hold by its definition: `toModuleCat` and
-- `Iso.toLinearEquiv` keep the underlying functions.
@[simp]
theorem isoToLinearEquiv_toLinearMap (e : X ≅ Y) : (isoToLinearEquiv e).toLinearMap = e.hom.hom :=
  (rfl)

@[simp]
theorem isoToLinearEquiv_symm_toLinearMap (e : X ≅ Y) :
    (isoToLinearEquiv e).symm.toLinearMap = e.inv.hom :=
  (rfl)

@[simp]
theorem isoToLinearEquiv_apply (e : X ≅ Y) (x : X) : isoToLinearEquiv e x = e.hom.hom x :=
  (rfl)

@[simp]
theorem isoToLinearEquiv_symm_apply (e : X ≅ Y) (y : Y) :
    (isoToLinearEquiv e).symm y = e.inv.hom y :=
  (rfl)

/-- The linear equivalence that underlies the identity isomorphism is the identity. -/
@[simp]
theorem isoToLinearEquiv_refl (X : RelativeHopfModuleCat.{w} R H A) :
    isoToLinearEquiv (Iso.refl X) = LinearEquiv.refl A X :=
  (rfl)

/-- The linear equivalence that underlies the inverse isomorphism is the inverse. -/
@[simp]
theorem isoToLinearEquiv_symm (e : X ≅ Y) :
    isoToLinearEquiv e.symm = (isoToLinearEquiv e).symm :=
  (rfl)

/-- The linear equivalence that underlies a composite isomorphism is the composite. -/
@[simp]
theorem isoToLinearEquiv_trans (e : X ≅ Y) (f : Y ≅ Z) :
    isoToLinearEquiv (e ≪≫ f) = (isoToLinearEquiv e).trans (isoToLinearEquiv f) :=
  (rfl)

@[simp]
theorem isoToLinearEquiv_isoMk (e : X ≃ₗ[A] Y) (he) :
    isoToLinearEquiv (isoMk (R := R) (H := H) e he) = e :=
  LinearEquiv.toLinearMap_injective (by rw [isoToLinearEquiv_toLinearMap, isoMk_hom_hom])

@[simp]
theorem isoMk_isoToLinearEquiv (e : X ≅ Y) (he) : isoMk (isoToLinearEquiv e) he = e :=
  Iso.ext (hom_ext (by rw [isoMk_hom_hom, isoToLinearEquiv_toLinearMap]))

/-- A morphism of relative Hopf modules is an isomorphism if and only if it is bijective. -/
theorem isIso_iff_bijective (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f.hom where
  mp _ := Function.bijective_iff_has_inverse.2
    ⟨(inv f).hom, fun x ↦ by simpa only [asIso_hom, asIso_inv] using inv_hom_apply (asIso f) x,
      fun y ↦ by simpa only [asIso_hom, asIso_inv] using hom_inv_apply (asIso f) y⟩
  mpr hf := by
    obtain ⟨e, he⟩ : ∃ e : X ≃ₗ[A] Y, e.toLinearMap = f.hom :=
      ⟨LinearEquiv.ofBijective f.hom hf, LinearMap.ext fun _ ↦ LinearEquiv.ofBijective_apply ..⟩
    have h : f = (isoMk e fun x ↦ by rw [← LinearEquiv.coe_toLinearMap, he, f.map_coact]).hom :=
      hom_ext (by rw [isoMk_hom_hom, he])
    exact h ▸ Iso.isIso_hom _

instance : (toModuleCat.{w} R H A).ReflectsIsomorphisms where
  -- `(toModuleCat R H A).map f` is `ModuleCat.ofHom f.hom` by definition, so its underlying
  -- function is the one of `f.hom`.
  reflects f _ := (isIso_iff_bijective f).2
    (ConcreteCategory.bijective_of_isIso ((toModuleCat R H A).map f))

end RelativeHopfModuleCat

end TauCeti
