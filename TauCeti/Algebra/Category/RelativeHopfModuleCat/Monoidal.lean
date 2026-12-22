/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.BaseTensor
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Basic

/-!
# The tensor product of relative Hopf modules

Let `H` be a commutative bialgebra over a commutative semiring `R`, and let `A` be a commutative
`H`-comodule algebra. The tensor product `M ⊗[A] N` of two relative Hopf modules has the diagonal
coaction `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ m₁ n₁` (`TauCeti.IsRelativeHopfModule.baseTensor`). This file shows
that it makes the category of relative Hopf modules a symmetric monoidal category with unit `A`,
such that the functor to `A`-modules is a symmetric monoidal functor.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, this is the tensor product of
`G`-equivariant quasi-coherent modules on `X`.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.monoidalCategory`: the monoidal structure.
* `TauCeti.RelativeHopfModuleCat.symmetricCategory`: the symmetry.
* `TauCeti.RelativeHopfModuleCat.toModuleCatMonoidal`: the functor that forgets the coaction is
  monoidal.

## References

* M. Takeuchi, *Relative Hopf modules: equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v

namespace TauCeti.RelativeHopfModuleCat

open IsRelativeHopfModule

-- The diagonal coaction is not a global instance; see `TauCeti.IsRelativeHopfModule.baseTensor`.
attribute [local instance] baseTensor isRelativeHopfModule_baseTensor

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- An `A`-linear map commutes with the coactions if it underlies a morphism of comodules. -/
private theorem coact_apply_of_eq {X Y : RelativeHopfModuleCat.{w} R H A} (f : X →ₗ[A] Y)
    (φ : Comodule.Hom R H X Y) (h : φ.toLinearMap = f.restrictScalars R) (x : X) :
    Comodule.coact (R := R) (C := H) (f x) =
      (f.restrictScalars R).rTensor H (Comodule.coact x) := by
  rw [← h, ← LinearMap.restrictScalars_apply R f x, ← h]
  exact (LinearMap.congr_fun φ.map_coact x).symm

/-- The tensor product of two morphisms of relative Hopf modules. Use `f ⊗ₘ g` instead. -/
@[expose]
noncomputable def tensorMap {X Y X' Y' : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ X')
    (g : Y ⟶ Y') : of R H A (X ⊗[A] Y) ⟶ of R H A (X' ⊗[A] Y') :=
  homMk (TensorProduct.map f.hom g.hom) <| by
    exact coact_apply_of_eq _ (baseTensorMap f.hom g.hom
      ⟨f.hom.restrictScalars R, LinearMap.ext fun x ↦ (f.coact_hom x).symm⟩
      ⟨g.hom.restrictScalars R, LinearMap.ext fun y ↦ (g.coact_hom y).symm⟩ rfl rfl)
      (baseTensorMap_toLinearMap ..)

noncomputable instance : MonoidalCategoryStruct (RelativeHopfModuleCat.{w} R H A) where
  tensorObj X Y := of R H A (X ⊗[A] Y)
  tensorHom f g := tensorMap f g
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := of R H A A
  associator X Y Z := isoMk (TensorProduct.assoc A X Y Z) <| by
    exact coact_apply_of_eq _ (baseTensorAssoc R H A X Y Z) baseTensorAssoc_toLinearMap
  leftUnitor X := isoMk (TensorProduct.lid A X) <| by
    exact coact_apply_of_eq _ (baseTensorLid R H A X) baseTensorLid_toLinearMap
  rightUnitor X := isoMk (TensorProduct.rid A X) <| by
    exact coact_apply_of_eq _ (baseTensorRid R H A X) baseTensorRid_toLinearMap

section Hom

variable {X X' Y Y' Z : RelativeHopfModuleCat.{w} R H A}

@[simp]
theorem tensorHom_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom :=
  (rfl)

@[simp]
theorem whiskerLeft_hom (X : RelativeHopfModuleCat.{w} R H A) (g : Y ⟶ Y') :
    (X ◁ g).hom = g.hom.lTensor X :=
  (rfl)

@[simp]
theorem whiskerRight_hom (f : X ⟶ X') (Y : RelativeHopfModuleCat.{w} R H A) :
    (f ▷ Y).hom = f.hom.rTensor Y :=
  (rfl)

@[simp]
theorem associator_hom_hom : (α_ X Y Z).hom.hom = TensorProduct.assoc A X Y Z :=
  (rfl)

@[simp]
theorem associator_inv_hom : (α_ X Y Z).inv.hom = (TensorProduct.assoc A X Y Z).symm :=
  (rfl)

@[simp]
theorem leftUnitor_hom_hom : (λ_ X).hom.hom = TensorProduct.lid A X :=
  (rfl)

@[simp]
theorem leftUnitor_inv_hom : (λ_ X).inv.hom = (TensorProduct.lid A X).symm :=
  (rfl)

@[simp]
theorem rightUnitor_hom_hom : (ρ_ X).hom.hom = TensorProduct.rid A X :=
  (rfl)

@[simp]
theorem rightUnitor_inv_hom : (ρ_ X).inv.hom = (TensorProduct.rid A X).symm :=
  (rfl)

end Hom

/-- The functor to `A`-modules preserves the tensor product, the unit and the structure maps. -/
@[expose]
noncomputable def toModuleCatInducing :
    Monoidal.InducingFunctorData (toModuleCat.{w} R H A) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  whiskerRight_eq _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  tensorHom_eq _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  associator_eq _ _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ ↦ rfl)
  leftUnitor_eq _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  rightUnitor_eq _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- The monoidal category of relative Hopf modules, with the tensor product over `A`. -/
noncomputable instance monoidalCategory : MonoidalCategory (RelativeHopfModuleCat.{w} R H A) :=
  Monoidal.induced (toModuleCat R H A) toModuleCatInducing

/-- The functor that forgets the coaction is monoidal. -/
noncomputable instance toModuleCatMonoidal : (toModuleCat.{w} R H A).Monoidal :=
  Monoidal.fromInducedMonoidal (toModuleCat R H A) toModuleCatInducing

/-- The symmetry of the tensor product, `m ⊗ n ↦ n ⊗ m`. -/
@[expose]
noncomputable def braiding (X Y : RelativeHopfModuleCat.{w} R H A) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (TensorProduct.comm A X Y) <| by
    exact coact_apply_of_eq _ (baseTensorComm R H A X Y) baseTensorComm_toLinearMap

private theorem toModuleCat_map_braiding (X Y : RelativeHopfModuleCat.{w} R H A) :
    Functor.LaxMonoidal.μ (toModuleCat R H A) X Y ≫ (toModuleCat R H A).map (braiding X Y).hom =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (toModuleCat R H A) Y X :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- The category of relative Hopf modules over a commutative bialgebra is braided. -/
noncomputable instance braidedCategory : BraidedCategory (RelativeHopfModuleCat.{w} R H A) :=
  .ofFaithful (toModuleCat R H A) braiding (by exact toModuleCat_map_braiding)

/-- The category of relative Hopf modules over a commutative bialgebra is symmetric. -/
noncomputable instance symmetricCategory : SymmetricCategory (RelativeHopfModuleCat.{w} R H A) where
  symmetry X Y := by exact hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

@[simp]
theorem braiding_hom_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (β_ X Y).hom.hom = TensorProduct.comm A X Y :=
  (rfl)

/-- The functor that forgets the coaction is braided. -/
noncomputable instance : (toModuleCat.{w} R H A).Braided where
  braided X Y := by exact toModuleCat_map_braiding X Y

end TauCeti.RelativeHopfModuleCat
