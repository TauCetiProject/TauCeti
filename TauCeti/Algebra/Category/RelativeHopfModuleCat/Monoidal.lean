/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.BaseTensor
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Basic

/-!
# The tensor product of relative Hopf modules

Let `H` be a commutative bialgebra over a commutative semiring `R`, and let `A` be a commutative
`H`-comodule algebra. The tensor product `M ⊗[A] N` of two relative Hopf modules has the diagonal
coaction `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ m₁ n₁` (`TauCeti.IsRelativeHopfModule.baseTensor`). This file shows
that it makes the category of relative Hopf modules a symmetric monoidal category with unit `A`,
such that the functor to `A`-modules is a symmetric monoidal functor. The tensor product of
morphisms is `R`-linear in each variable.

The associator, the unitors and the braiding are those of `A`-modules. The functor to `A`-modules is
faithful, so the coherence laws follow from those of `A`-modules.

If `R` is a commutative ring and `H` is a Hopf algebra, this is the tensor product of quasi-coherent
modules on `X = Spec A` that are equivariant for the affine group scheme `G = Spec H`.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.monoidalCategory`: the monoidal structure.
* `TauCeti.RelativeHopfModuleCat.braidedCategory`: the braiding `m ⊗ n ↦ n ⊗ m`.
* `TauCeti.RelativeHopfModuleCat.symmetricCategory`: the braiding is a symmetry.
* `TauCeti.RelativeHopfModuleCat.tensorLift`: the morphism out of `X ⊗ Y` given by an `A`-bilinear
  map that commutes with the coactions.

## Main results

* `forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A)` is a braided monoidal functor. Its
  comparison maps are identities (`TauCeti.RelativeHopfModuleCat.forget₂_moduleCat_μ_hom`).
* `TauCeti.RelativeHopfModuleCat.tensor_ext`: a morphism out of `X ⊗ Y` is determined by its values
  on pure tensors.

## Implementation notes

As in the file `Basic.lean`, the simp lemmas on elements are `simp↓` lemmas. In addition, their pure
tensors are not indexed: a pure tensor contains the types of its two factors, and these can also be
`M` and `N` in place of `↑(of R H A M)` and `↑(of R H A N)`.

## References

The construction by `Monoidal.induced` and `BraidedCategory.ofFaithful` along the forgetful functor
to modules follows `Mathlib.Algebra.Category.CoalgCat.Monoidal`,
`Mathlib.Algebra.Category.AlgCat.Monoidal` and `Mathlib.Algebra.Category.AlgCat.Symmetric`. The
lemmas on elements, `tensorLift` and the extensionality lemmas follow
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic`.

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II, 1990, §1.7, for the tensor
  product of representations of a groupoid.
* M. Takeuchi, *Relative Hopf modules: equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v

namespace TauCeti.RelativeHopfModuleCat

open Comodule (coact)
open IsRelativeHopfModule

-- The diagonal coaction is not a global instance; see `TauCeti.IsRelativeHopfModule.baseTensor`.
attribute [local instance] baseTensor isRelativeHopfModule_baseTensor

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The tensor product of the linear maps of two morphisms commutes with the diagonal coactions. -/
private theorem coact_map_apply {X Y X' Y' : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ X')
    (g : Y ⟶ Y') (z : X ⊗[A] Y) :
    coact (R := R) (C := H) (TensorProduct.map f.hom g.hom z) =
      ((TensorProduct.map f.hom g.hom).restrictScalars R).rTensor H (coact z) :=
  -- `restrictScalars` does not change the underlying function.
  Comodule.Hom.coact_apply_of_toLinearMap_eq
    (baseTensorMap f.hom g.hom (Hom.toComoduleHom f) (Hom.toComoduleHom g)
      (Hom.toComoduleHom_toLinearMap f) (Hom.toComoduleHom_toLinearMap g))
    (baseTensorMap_toLinearMap ..) z

/-- The tensor product over `A` with the diagonal coaction, the unit `A`, and the associators and
unitors of `A`-modules. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (RelativeHopfModuleCat.{w} R H A) where
  tensorObj X Y := of R H A (X ⊗[A] Y)
  -- `coact_map_apply` is private, so this exposed instance can use it only inside `by`.
  tensorHom f g := ofHom (TensorProduct.map f.hom g.hom) (by exact coact_map_apply f g)
  whiskerLeft X _ _ g := ofHom (g.hom.lTensor X) <| by
    simpa only [LinearMap.lTensor_def, hom_id] using coact_map_apply (𝟙 X) g
  whiskerRight f Y := ofHom (f.hom.rTensor Y) <| by
    simpa only [LinearMap.rTensor_def, hom_id] using coact_map_apply f (𝟙 Y)
  tensorUnit := of R H A A
  -- In the three comparisons, `toLinearMap` and `restrictScalars` do not change the underlying
  -- function of the linear equivalence.
  associator X Y Z := isoMk (TensorProduct.assoc A X Y Z) <|
    (baseTensorAssoc R H A X Y Z).coact_apply_of_toLinearMap_eq baseTensorAssoc_toLinearMap
  leftUnitor X := isoMk (TensorProduct.lid A X) <|
    (baseTensorLid R H A X).coact_apply_of_toLinearMap_eq baseTensorLid_toLinearMap
  rightUnitor X := isoMk (TensorProduct.rid A X) <|
    (baseTensorRid R H A X).coact_apply_of_toLinearMap_eq baseTensorRid_toLinearMap

-- The lemmas below on the underlying linear maps are not simp lemmas; the ones on elements are.
-- After a rewrite of the underlying linear map alone, `simp` cannot evaluate it on pure tensors.

/-- The tensor product of two relative Hopf modules is `X ⊗[A] Y` with the diagonal coaction. -/
theorem tensorObj_def (X Y : RelativeHopfModuleCat.{w} R H A) : X ⊗ Y = of R H A (X ⊗[A] Y) :=
  (rfl)

/-- The unit of the tensor product is `A` with its own coaction. -/
theorem tensorUnit_def : 𝟙_ (RelativeHopfModuleCat.{w} R H A) = of R H A A :=
  (rfl)

/-- The coaction on the tensor product is the diagonal coaction. -/
theorem tensorObj_coact (X Y : RelativeHopfModuleCat.{w} R H A) :
    coact (R := R) (C := H) (M := ↑(X ⊗ Y)) = baseTensorCoact R H A X Y :=
  (rfl)

/-- The coaction on the unit is the coaction of `A`. -/
theorem tensorUnit_coact :
    coact (R := R) (C := H) (M := ↑(𝟙_ (RelativeHopfModuleCat.{w} R H A))) = coact (M := A) :=
  (rfl)

section Hom

variable {X X' Y Y' Z : RelativeHopfModuleCat.{w} R H A}

/-- The tensor product of morphisms is the tensor product of the underlying linear maps. -/
theorem tensorHom_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom :=
  (rfl)

/-- Left whiskering tensors the underlying linear map with the identity on the left. -/
theorem whiskerLeft_hom (X : RelativeHopfModuleCat.{w} R H A) (g : Y ⟶ Y') :
    (X ◁ g).hom = g.hom.lTensor X :=
  (rfl)

/-- Right whiskering tensors the underlying linear map with the identity on the right. -/
theorem whiskerRight_hom (f : X ⟶ X') (Y : RelativeHopfModuleCat.{w} R H A) :
    (f ▷ Y).hom = f.hom.rTensor Y :=
  (rfl)

/-- The associator is the one of `A`-modules. -/
theorem associator_hom_hom : (α_ X Y Z).hom.hom = TensorProduct.assoc A X Y Z :=
  isoMk_hom_hom ..

/-- The inverse associator is the one of `A`-modules. -/
theorem associator_inv_hom : (α_ X Y Z).inv.hom = (TensorProduct.assoc A X Y Z).symm :=
  isoMk_inv_hom ..

/-- The left unitor is the one of `A`-modules. -/
theorem leftUnitor_hom_hom : (λ_ X).hom.hom = TensorProduct.lid A X :=
  isoMk_hom_hom ..

/-- The inverse left unitor is the one of `A`-modules. -/
theorem leftUnitor_inv_hom : (λ_ X).inv.hom = (TensorProduct.lid A X).symm :=
  isoMk_inv_hom ..

/-- The right unitor is the one of `A`-modules. -/
theorem rightUnitor_hom_hom : (ρ_ X).hom.hom = TensorProduct.rid A X :=
  isoMk_hom_hom ..

/-- The inverse right unitor is the one of `A`-modules. -/
theorem rightUnitor_inv_hom : (ρ_ X).inv.hom = (TensorProduct.rid A X).symm :=
  isoMk_inv_hom ..

/-- Morphisms out of a tensor product are determined by their values on pure tensors. -/
@[ext]
theorem tensor_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : X) (y : Y), f.hom (x ⊗ₜ[A] y) = g.hom (x ⊗ₜ[A] y)) : f = g :=
  hom_ext (TensorProduct.ext' h)

/-- The tensor product of morphisms acts on pure tensors factorwise. -/
@[simp↓]
theorem tensorHom_tmul (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    (f ⊗ₘ g).hom (no_index (x ⊗ₜ[A] y)) = f.hom x ⊗ₜ[A] g.hom y :=
  TensorProduct.map_tmul ..

/-- Left whiskering acts on the right factor of a pure tensor. -/
@[simp↓]
theorem whiskerLeft_tmul (g : Y ⟶ Y') (x : X) (y : Y) :
    (X ◁ g).hom (no_index (x ⊗ₜ[A] y)) = x ⊗ₜ[A] g.hom y :=
  LinearMap.lTensor_tmul ..

/-- Right whiskering acts on the left factor of a pure tensor. -/
@[simp↓]
theorem whiskerRight_tmul (f : X ⟶ X') (x : X) (y : Y) :
    (f ▷ Y).hom (no_index (x ⊗ₜ[A] y)) = f.hom x ⊗ₜ[A] y :=
  LinearMap.rTensor_tmul ..

/-- The associator reassociates pure tensors. -/
@[simp↓]
theorem associator_hom_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.hom (no_index ((x ⊗ₜ[A] y) ⊗ₜ[A] z)) = x ⊗ₜ[A] (y ⊗ₜ[A] z) :=
  (LinearMap.congr_fun associator_hom_hom _).trans (TensorProduct.assoc_tmul x y z)

/-- The inverse associator reassociates pure tensors. -/
@[simp↓]
theorem associator_inv_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).inv.hom (no_index (x ⊗ₜ[A] (y ⊗ₜ[A] z))) = (x ⊗ₜ[A] y) ⊗ₜ[A] z :=
  (LinearMap.congr_fun associator_inv_hom _).trans (TensorProduct.assoc_symm_tmul x y z)

/-- Morphisms out of `(X ⊗ Y) ⊗ Z` are determined by their values on pure tensors. -/
theorem tensor_ext₃' {f g : (X ⊗ Y) ⊗ Z ⟶ X'} (h : ∀ (x : X) (y : Y) (z : Z),
    f.hom ((x ⊗ₜ[A] y) ⊗ₜ[A] z) = g.hom ((x ⊗ₜ[A] y) ⊗ₜ[A] z)) : f = g :=
  hom_ext (TensorProduct.ext_threefold h)

/-- Morphisms out of `X ⊗ (Y ⊗ Z)` are determined by their values on pure tensors. -/
theorem tensor_ext₃ {f g : X ⊗ (Y ⊗ Z) ⟶ X'} (h : ∀ (x : X) (y : Y) (z : Z),
    f.hom (x ⊗ₜ[A] (y ⊗ₜ[A] z)) = g.hom (x ⊗ₜ[A] (y ⊗ₜ[A] z))) : f = g := by
  rw [← cancel_epi (α_ X Y Z).hom]
  exact tensor_ext₃' fun x y z ↦ by simpa using h x y z

/-- The left unitor is the action of `A`. -/
@[simp↓]
theorem leftUnitor_hom_tmul (a : A) (x : X) : (λ_ X).hom.hom (no_index (a ⊗ₜ[A] x)) = a • x :=
  (LinearMap.congr_fun leftUnitor_hom_hom _).trans (TensorProduct.lid_tmul x a)

/-- The inverse left unitor inserts the unit of `A`. -/
@[simp↓]
theorem leftUnitor_inv_apply (x : X) : (λ_ X).inv.hom x = (1 : A) ⊗ₜ[A] x :=
  (LinearMap.congr_fun leftUnitor_inv_hom x).trans (TensorProduct.lid_symm_apply x)

/-- The right unitor is the action of `A`. -/
@[simp↓]
theorem rightUnitor_hom_tmul (x : X) (a : A) : (ρ_ X).hom.hom (no_index (x ⊗ₜ[A] a)) = a • x :=
  (LinearMap.congr_fun rightUnitor_hom_hom _).trans (TensorProduct.rid_tmul x a)

/-- The inverse right unitor inserts the unit of `A`. -/
@[simp↓]
theorem rightUnitor_inv_apply (x : X) : (ρ_ X).inv.hom x = x ⊗ₜ[A] (1 : A) :=
  (LinearMap.congr_fun rightUnitor_inv_hom x).trans (TensorProduct.rid_symm_apply x)

/-- The coaction on the tensor product, on elements. -/
@[simp↓]
theorem tensorObj_coact_apply (z : X ⊗[A] Y) :
    coact (R := R) (C := H) (M := ↑(X ⊗ Y)) z = baseTensorCoact R H A X Y z :=
  (rfl)

/-- The coaction on the unit, on elements. -/
@[simp↓]
theorem tensorUnit_coact_apply (a : A) :
    coact (R := R) (C := H) (M := ↑(𝟙_ (RelativeHopfModuleCat.{w} R H A))) a = coact (M := A) a :=
  (rfl)

/-- The universal property of the tensor product: an `A`-bilinear map that commutes with the
coactions on pure tensors gives a morphism out of `X ⊗ Y`. -/
noncomputable def tensorLift (f : X →ₗ[A] Y →ₗ[A] Z) (hf : ∀ (x : X) (y : Y),
    coact (R := R) (C := H) (f x y) = ((TensorProduct.lift f).restrictScalars R).rTensor H
      (baseTensorCoact R H A X Y (x ⊗ₜ[A] y))) : X ⊗ Y ⟶ Z :=
  ofHom (TensorProduct.lift f) fun z ↦ by
    induction z with
    | tmul x y => rw [TensorProduct.lift.tmul, hf, baseTensor_coact]
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The linear map under `tensorLift f hf` is the lift of `f`. -/
theorem tensorLift_hom (f : X →ₗ[A] Y →ₗ[A] Z) (hf) :
    (tensorLift (R := R) (H := H) f hf).hom = TensorProduct.lift f :=
  (rfl)

/-- The value of `tensorLift f hf` on a pure tensor. -/
@[simp↓]
theorem tensorLift_tmul (f : X →ₗ[A] Y →ₗ[A] Z) (hf) (x : X) (y : Y) :
    (tensorLift (R := R) (H := H) f hf).hom (no_index (x ⊗ₜ[A] y)) = f x y :=
  TensorProduct.lift.tmul ..

end Hom

-- The comparisons with the tensor product of `A`-modules are identities, but they are typed only up
-- to unfolding `forget₂`. So the two sides of each equation are compared on pure tensors, where the
-- comparisons compute by definition.
/-- The monoidal category of relative Hopf modules, with the tensor product over `A`. -/
noncomputable instance monoidalCategory : MonoidalCategory (RelativeHopfModuleCat.{w} R H A) :=
  Monoidal.induced (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A))
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' (whiskerLeft_tmul _))
      whiskerRight_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' (whiskerRight_tmul _))
      tensorHom_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' (tensorHom_tmul _ _))
      associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold associator_hom_tmul)
      leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' leftUnitor_hom_tmul)
      rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' rightUnitor_hom_tmul) }

/-- The functor that forgets the coaction is monoidal. -/
noncomputable instance :
    (forget₂ (RelativeHopfModuleCat.{w} R H A) (ModuleCat.{w} A)).Monoidal :=
  Monoidal.fromInducedMonoidal _ _

section Comparison

variable (X Y : RelativeHopfModuleCat.{w} R H A)

-- These lemmas are about the underlying linear maps. If `simp` replaced the comparison maps
-- themselves by identities, then Mathlib's simp lemmas on monoidal functors, for example
-- `Functor.Monoidal.μ_δ`, would no longer apply.
/-- The comparison map of the functor to `A`-modules is the identity of `X ⊗[A] Y`. -/
@[simp]
theorem forget₂_moduleCat_μ_hom :
    (Functor.LaxMonoidal.μ (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A)) X Y).hom =
      (LinearMap.id : X ⊗[A] Y →ₗ[A] X ⊗[A] Y) :=
  (rfl)

/-- The inverse comparison map of the functor to `A`-modules is the identity of `X ⊗[A] Y`. -/
@[simp]
theorem forget₂_moduleCat_δ_hom :
    (Functor.OplaxMonoidal.δ (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A)) X Y).hom =
      (LinearMap.id : X ⊗[A] Y →ₗ[A] X ⊗[A] Y) :=
  (rfl)

/-- The unit comparison map of the functor to `A`-modules is the identity of `A`. -/
@[simp]
theorem forget₂_moduleCat_ε_hom :
    (Functor.LaxMonoidal.ε (forget₂ (RelativeHopfModuleCat.{w} R H A) (ModuleCat.{w} A))).hom =
      (LinearMap.id : A →ₗ[A] A) :=
  (rfl)

/-- The inverse unit comparison map of the functor to `A`-modules is the identity of `A`. -/
@[simp]
theorem forget₂_moduleCat_η_hom :
    (Functor.OplaxMonoidal.η (forget₂ (RelativeHopfModuleCat.{w} R H A) (ModuleCat.{w} A))).hom =
      (LinearMap.id : A →ₗ[A] A) :=
  (rfl)

end Comparison

/-- The tensor product of morphisms is additive in each variable. -/
instance : MonoidalPreadditive (RelativeHopfModuleCat.{w} R H A) :=
  monoidalPreadditive_of_faithful (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A))

-- Mathlib has `MonoidalLinear` for `ModuleCat A` only over `A` itself and not over `R`, so
-- `MonoidalLinear.ofFaithful` does not apply to the functor to `ModuleCat A`.
/-- The tensor product of morphisms is `R`-linear in each variable. -/
instance : MonoidalLinear R (RelativeHopfModuleCat.{w} R H A) where
  whiskerLeft_smul _ _ _ _ _ := tensor_ext fun _ _ ↦ by simp
  smul_whiskerRight _ _ _ _ _ := tensor_ext fun _ _ ↦ by simp [← TensorProduct.smul_tmul']

-- As for `monoidalCategory`, the compatibility with the comparisons is checked on pure tensors.
/-- The category of relative Hopf modules for a commutative bialgebra `H` and a commutative
comodule algebra `A` is braided, with the braiding `m ⊗ n ↦ n ⊗ m`. -/
noncomputable instance braidedCategory : BraidedCategory (RelativeHopfModuleCat.{w} R H A) :=
  .ofFaithful (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A))
    (fun X Y ↦ isoMk (TensorProduct.comm A X Y) <|
      (baseTensorComm R H A X Y).coact_apply_of_toLinearMap_eq baseTensorComm_toLinearMap)
    fun X Y ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦
      LinearMap.congr_fun (isoMk_hom_hom (TensorProduct.comm A X Y) _) _)

section Braiding

variable (X Y : RelativeHopfModuleCat.{w} R H A)

/-- The braiding is the one of `A`-modules. -/
theorem braiding_hom_hom : (β_ X Y).hom.hom = TensorProduct.comm A X Y :=
  isoMk_hom_hom ..

/-- The inverse braiding is the one of `A`-modules. -/
theorem braiding_inv_hom : (β_ X Y).inv.hom = (TensorProduct.comm A X Y).symm :=
  isoMk_inv_hom ..

variable {X Y}

/-- The braiding exchanges the factors of a pure tensor. -/
@[simp↓]
theorem braiding_hom_tmul (x : X) (y : Y) : (β_ X Y).hom.hom (no_index (x ⊗ₜ[A] y)) = y ⊗ₜ[A] x :=
  (LinearMap.congr_fun (braiding_hom_hom X Y) _).trans (TensorProduct.comm_tmul A X Y x y)

/-- The inverse braiding exchanges the factors of a pure tensor. -/
@[simp↓]
theorem braiding_inv_tmul (x : X) (y : Y) : (β_ X Y).inv.hom (no_index (y ⊗ₜ[A] x)) = x ⊗ₜ[A] y :=
  (LinearMap.congr_fun (braiding_inv_hom X Y) _).trans (TensorProduct.comm_symm_tmul A X Y x y)

end Braiding

/-- The functor that forgets the coaction is braided. -/
noncomputable instance :
    (forget₂ (RelativeHopfModuleCat.{w} R H A) (ModuleCat.{w} A)).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' braiding_hom_tmul)

/-- The category of relative Hopf modules for a commutative bialgebra `H` and a commutative
comodule algebra `A` is symmetric. -/
noncomputable instance symmetricCategory : SymmetricCategory (RelativeHopfModuleCat.{w} R H A) :=
  .ofFaithful (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A))

end TauCeti.RelativeHopfModuleCat
