/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Linear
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

/-- The tensor product of two morphisms of relative Hopf modules. Use `f ⊗ₘ g` instead. -/
noncomputable def tensorMap {X Y X' Y' : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ X')
    (g : Y ⟶ Y') : of R H A (X ⊗[A] Y) ⟶ of R H A (X' ⊗[A] Y') :=
  homMk (TensorProduct.map f.hom g.hom) <| by
    exact (baseTensorMap f.hom g.hom (Hom.toComoduleHom f) (Hom.toComoduleHom g)
      (Hom.toComoduleHom_toLinearMap f)
      (Hom.toComoduleHom_toLinearMap g)).coact_apply_of_toLinearMap_eq
        (baseTensorMap_toLinearMap ..)

@[simp]
theorem tensorMap_hom {X Y X' Y' : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorMap f g).hom = TensorProduct.map f.hom g.hom :=
  (rfl)

noncomputable instance : MonoidalCategoryStruct (RelativeHopfModuleCat.{w} R H A) where
  tensorObj X Y := of R H A (X ⊗[A] Y)
  tensorHom f g := tensorMap f g
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := of R H A A
  associator X Y Z := isoMk (TensorProduct.assoc A X Y Z) <| by
    exact (baseTensorAssoc R H A X Y Z).coact_apply_of_toLinearMap_eq baseTensorAssoc_toLinearMap
  leftUnitor X := isoMk (TensorProduct.lid A X) <| by
    exact (baseTensorLid R H A X).coact_apply_of_toLinearMap_eq baseTensorLid_toLinearMap
  rightUnitor X := isoMk (TensorProduct.rid A X) <| by
    exact (baseTensorRid R H A X).coact_apply_of_toLinearMap_eq baseTensorRid_toLinearMap

/-- The tensor product of two relative Hopf modules is the tensor product over `A`. -/
theorem tensorObj_def (X Y : RelativeHopfModuleCat.{w} R H A) : X ⊗ Y = of R H A (X ⊗[A] Y) :=
  (rfl)

/-- The unit of the tensor product is `A`. -/
theorem tensorUnit_def : 𝟙_ (RelativeHopfModuleCat.{w} R H A) = of R H A A :=
  (rfl)

/-- The coaction on the tensor product is the diagonal coaction. -/
@[simp]
theorem tensorObj_coact (X Y : RelativeHopfModuleCat.{w} R H A) :
    Comodule.coact (R := R) (C := H) (M := ↑(X ⊗ Y)) = baseTensorCoact R H A X Y :=
  (rfl)

/-- The coaction on the unit is the coaction of `A`. -/
@[simp]
theorem tensorUnit_coact :
    Comodule.coact (R := R) (C := H) (M := ↑(𝟙_ (RelativeHopfModuleCat.{w} R H A))) =
      Comodule.coact (M := A) :=
  (rfl)

section Hom

variable {X X' Y Y' Z : RelativeHopfModuleCat.{w} R H A}

/-- The tensor product of morphisms in the monoidal category is `tensorMap`. -/
theorem tensorHom_eq (f : X ⟶ X') (g : Y ⟶ Y') : f ⊗ₘ g = tensorMap f g :=
  (rfl)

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
  isoMk_hom_hom ..

@[simp]
theorem associator_inv_hom : (α_ X Y Z).inv.hom = (TensorProduct.assoc A X Y Z).symm :=
  isoMk_inv_hom ..

@[simp]
theorem leftUnitor_hom_hom : (λ_ X).hom.hom = TensorProduct.lid A X :=
  isoMk_hom_hom ..

@[simp]
theorem leftUnitor_inv_hom : (λ_ X).inv.hom = (TensorProduct.lid A X).symm :=
  isoMk_inv_hom ..

@[simp]
theorem rightUnitor_hom_hom : (ρ_ X).hom.hom = TensorProduct.rid A X :=
  isoMk_hom_hom ..

@[simp]
theorem rightUnitor_inv_hom : (ρ_ X).inv.hom = (TensorProduct.rid A X).symm :=
  isoMk_inv_hom ..

end Hom

/-- The functor to `A`-modules preserves the tensor product, the unit and the structure maps. -/
-- The identity comparisons are typed only up to unfolding `toModuleCat`, so the two sides of each
-- equation are compared on pure tensors.
noncomputable def toModuleCatInducingFunctorData :
    Monoidal.InducingFunctorData (toModuleCat.{w} R H A) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  whiskerRight_eq _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  tensorHom_eq _ _ := by exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  associator_eq _ _ _ := by
    exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ ↦
      LinearMap.congr_fun associator_hom_hom _)
  leftUnitor_eq _ := by
    exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ LinearMap.congr_fun leftUnitor_hom_hom _)
  rightUnitor_eq _ := by
    exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ LinearMap.congr_fun rightUnitor_hom_hom _)

/-- The monoidal category of relative Hopf modules, with the tensor product over `A`. -/
noncomputable instance monoidalCategory : MonoidalCategory (RelativeHopfModuleCat.{w} R H A) :=
  Monoidal.induced (toModuleCat R H A) toModuleCatInducingFunctorData

/-- The functor that forgets the coaction is monoidal. -/
noncomputable instance toModuleCatMonoidal : (toModuleCat.{w} R H A).Monoidal :=
  Monoidal.fromInducedMonoidal (toModuleCat R H A) toModuleCatInducingFunctorData

section Comparison

variable (X Y : RelativeHopfModuleCat.{w} R H A)

@[simp]
theorem toModuleCat_μ : Functor.LaxMonoidal.μ (toModuleCat R H A) X Y = 𝟙 _ :=
  (rfl)

@[simp]
theorem toModuleCat_δ : Functor.OplaxMonoidal.δ (toModuleCat R H A) X Y = 𝟙 _ :=
  (rfl)

@[simp]
theorem toModuleCat_ε : Functor.LaxMonoidal.ε (toModuleCat.{w} R H A) = 𝟙 _ :=
  (rfl)

@[simp]
theorem toModuleCat_η : Functor.OplaxMonoidal.η (toModuleCat.{w} R H A) = 𝟙 _ :=
  (rfl)

end Comparison

instance : MonoidalPreadditive (RelativeHopfModuleCat.{w} R H A) :=
  monoidalPreadditive_of_faithful (toModuleCat R H A)

-- The object `X ⊗ Y` is `of R H A (X ⊗[A] Y)` only up to unfolding, so `simp` cannot use the lemmas
-- on tensors in the equations of the underlying maps. They are proved for `X ⊗[A] Y` first.
instance : MonoidalLinear R (RelativeHopfModuleCat.{w} R H A) where
  whiskerLeft_smul X _ _ r f := by
    have h : (r • f.hom).lTensor X = r • f.hom.lTensor X := TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.lTensor_tmul, LinearMap.smul_apply, TensorProduct.tmul_smul]
    refine hom_ext ?_
    simp only [whiskerLeft_hom, smul_hom]
    exact h
  smul_whiskerRight r _ _ f Z := by
    have h : (r • f.hom).rTensor Z = r • f.hom.rTensor Z := TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.rTensor_tmul, LinearMap.smul_apply, TensorProduct.smul_tmul']
    refine hom_ext ?_
    simp only [whiskerRight_hom, smul_hom]
    exact h

/-- The symmetry of the tensor product, `m ⊗ n ↦ n ⊗ m`. -/
noncomputable def braiding (X Y : RelativeHopfModuleCat.{w} R H A) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (TensorProduct.comm A X Y) <| by
    exact (baseTensorComm R H A X Y).coact_apply_of_toLinearMap_eq baseTensorComm_toLinearMap

private theorem braiding_hom_eq (X Y : RelativeHopfModuleCat.{w} R H A) :
    (braiding X Y).hom.hom = TensorProduct.comm A X Y :=
  isoMk_hom_hom ..

-- The comparisons `μ` are identities typed only up to unfolding `toModuleCat`, so a rewrite with
-- `toModuleCat_μ` and the identity laws does not typecheck. Both sides are compared on pure
-- tensors.
private theorem toModuleCat_map_braiding (X Y : RelativeHopfModuleCat.{w} R H A) :
    Functor.LaxMonoidal.μ (toModuleCat R H A) X Y ≫ (toModuleCat R H A).map (braiding X Y).hom =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (toModuleCat R H A) Y X :=
  ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ LinearMap.congr_fun (braiding_hom_eq X Y) _)

/-- The category of relative Hopf modules for a commutative bialgebra `H` and a commutative
comodule algebra `A` is braided. -/
noncomputable instance braidedCategory : BraidedCategory (RelativeHopfModuleCat.{w} R H A) :=
  .ofFaithful (toModuleCat R H A) braiding (by exact toModuleCat_map_braiding)

@[simp]
theorem braiding_hom_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (β_ X Y).hom.hom = TensorProduct.comm A X Y :=
  isoMk_hom_hom ..

@[simp]
theorem braiding_inv_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (β_ X Y).inv.hom = (TensorProduct.comm A X Y).symm :=
  isoMk_inv_hom ..

/-- The braiding of the monoidal category is `braiding`. -/
theorem braiding_eq (X Y : RelativeHopfModuleCat.{w} R H A) : β_ X Y = braiding X Y :=
  (rfl)

/-- The functor that forgets the coaction is braided. -/
noncomputable instance : (toModuleCat.{w} R H A).Braided where
  braided X Y := by exact toModuleCat_map_braiding X Y

/-- The category of relative Hopf modules for a commutative bialgebra `H` and a commutative
comodule algebra `A` is symmetric. -/
noncomputable instance symmetricCategory : SymmetricCategory (RelativeHopfModuleCat.{w} R H A) :=
  .ofFaithful (toModuleCat R H A)

end TauCeti.RelativeHopfModuleCat
