/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.Algebra.Category.LatticePair.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Lattice
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Module.Submodule.Bilinear

/-!
# Tensor products of lattice pairs

Let `(T, Ξ)` and `(T', Ξ')` be lattice pairs over `R` and `A ⊆ B`, where `B` is the total fraction
ring of `A`. Their tensor product is `T ⊗[R] T'` with the lattice `Ξ Ξ'`: the `A`-span in
`B ⊗[R] (T ⊗[R] T')` of the products `x y` of `x ∈ Ξ` and `y ∈ Ξ'`, where the product of `b ⊗ t`
and `b' ⊗ t'` is `b b' ⊗ (t ⊗ t')`. This is a free full lattice, and the abstract tensor product
`Ξ ⊗[A] Ξ'` maps isomorphically onto it.

The unit is the pair `(R, A)`. The associator, the unitors and the symmetry of `R`-modules respect
the lattices, so lattice pairs form a symmetric monoidal category and the forgetful functor
`(T, Ξ) ↦ T` is symmetric monoidal. The tensor product of the standard pairs of `T` and `T'` is the
standard pair of `T ⊗[R] T'`, and `(R, u A) ⊗ (R, u' A)` has lattice `u u' A`.

## Main definitions

* `TauCeti.LatticePair.instMonoidalCategory`: the monoidal structure.
* The `SymmetricCategory` instance; the braiding is `x ⊗ y ↦ y ⊗ x`.
* `TauCeti.LatticePair.latticeTensorObjEquiv`: the isomorphism `Ξ ⊗[A] Ξ' ≃ Ξ Ξ'`.

## Main results

* `TauCeti.LatticePair.lattice_tensorObj_eq_span`: the lattice of a tensor product is the span of
  the products of lattice vectors.
* `TauCeti.LatticePair.coe_latticeTensorObjEquiv_tmul`: `Ξ ⊗[A] Ξ' ≃ Ξ Ξ'` sends `x ⊗ y` to the
  product `x y`.
* `TauCeti.LatticePair.latticeMap_tensorHom_comp_latticeTensorObjEquiv`: that isomorphism is
  natural in morphisms.
* `TauCeti.LatticePair.lattice_standard_tensorObj_standard`,
  `TauCeti.LatticePair.lattice_line_tensorObj_line`: tensor products of standard pairs and of
  rank-one pairs.
* `TauCeti.LatticePair.lattice_tensorUnit_eq_standardLattice`: the unit is the standard pair.

## Implementation notes

As for `TauCeti.PhiNLatticeModule`, the monoidal structure is `Monoidal.induced` along the faithful
forgetful functor, and only the lattice conditions are new.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Theorem 4.28, <https://arxiv.org/abs/1602.03148>.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), Theorem 14.1.1.
-/

public section

open CategoryTheory Module TensorProduct Submodule
open TensorProduct.AlgebraTensorModule (distribBaseChange tmulBaseChange)
open scoped MonoidalCategory

universe u v w

namespace TauCeti

namespace LatticePair

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B] [IsFractionRing A B]

namespace instMonoidalCategory

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the tensor
lattice of `X` and `Y` in `(B ⊗[R] X) ⊗[B] (B ⊗[R] Y)`. -/
noncomputable abbrev tensorLattice (X Y : LatticePair.{u} R A B) :
    Submodule A ((B ⊗[R] X) ⊗[B] (B ⊗[R] Y)) :=
  map₂ ((TensorProduct.mk B (B ⊗[R] X) (B ⊗[R] Y)).restrictScalars₁₂ A A) X.lattice Y.lattice

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the inverse of
`distribBaseChange` identifies `tensorLattice X Y` with its image in `B ⊗[R] (X ⊗[R] Y)`. -/
noncomputable abbrev tensorLatticeEquiv (X Y : LatticePair.{u} R A B) :
    tensorLattice X Y ≃ₗ[A]
      (tensorLattice X Y).map ((distribBaseChange R B X Y).symm.toLinearMap.restrictScalars A) :=
  Submodule.equivMapOfInjective ((distribBaseChange R B X Y).symm.toLinearMap.restrictScalars A)
    (distribBaseChange R B X Y).symm.injective _

/-- The image of `tensorLattice X Y` in `B ⊗[R] (X ⊗[R] Y)` is a full lattice. -/
theorem isFullLattice_map_tensorLattice (X Y : LatticePair.{u} R A B) :
    ((tensorLattice X Y).map
      ((distribBaseChange R B X Y).symm.toLinearMap.restrictScalars A)).IsFullLattice B :=
  haveI := isFullLattice_map₂_tensorProductMk_of_isLocalization (K := B) X.lattice Y.lattice
    (nonZeroDivisors A)
  IsFullLattice.map (A := B) (V := (B ⊗[R] X) ⊗[B] (B ⊗[R] Y)) (W := B ⊗[R] (X ⊗[R] Y))
    (tensorLattice X Y) (distribBaseChange R B X Y).symm

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the tensor
product `X ⊗[R] Y` with the lattice spanned by the products of the two lattices. -/
noncomputable abbrev tensorObj (X Y : LatticePair.{u} R A B) : LatticePair.{u} R A B :=
  haveI := isFullLattice_map_tensorLattice X Y
  haveI := Module.Free.of_equiv (tensorLatticeEquiv X Y)
  of (X ⊗[R] Y)
    ((tensorLattice X Y).map ((distribBaseChange R B X Y).symm.toLinearMap.restrictScalars A))

end instMonoidalCategory

open instMonoidalCategory

private theorem lattice_tensorObj_eq_map₂_aux (X Y : LatticePair.{u} R A B) :
    (tensorObj X Y).lattice =
      map₂ ((tmulBaseChange R B X Y).restrictScalars₁₂ A A) X.lattice Y.lattice := by
  rw [AlgebraTensorModule.tmulBaseChange_eq]
  exact map_map₂ _ _ _ _

namespace instMonoidalCategory

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the tensor
product of two morphisms, the tensor product of their linear maps. -/
noncomputable abbrev tensorHom {X₁ X₂ X₃ X₄ : LatticePair.{u} R A B} (f : X₁ ⟶ X₂)
    (g : X₃ ⟶ X₄) : tensorObj X₁ X₃ ⟶ tensorObj X₂ X₄ :=
  ofHom (TensorProduct.map f.hom g.hom) fun w hw ↦ by
    rw [lattice_tensorObj_eq_map₂_aux] at hw ⊢
    refine mem_comap.1 ((map₂_le (r := comap
      (((TensorProduct.map f.hom g.hom).baseChange B).restrictScalars A) _)).2
        (fun x hx y hy ↦ ?_) hw)
    have := apply_mem_map₂ ((tmulBaseChange R B X₂ X₄).restrictScalars₁₂ A A)
      (f.baseChange_mem_lattice hx) (g.baseChange_mem_lattice hy)
    simpa [AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange] using this

end instMonoidalCategory

private theorem map_lattice_assoc (X Y Z : LatticePair.{u} R A B) :
    (tensorObj (tensorObj X Y) Z).lattice.map
        (((TensorProduct.assoc R X Y Z).toLinearMap.baseChange B).restrictScalars A) =
      (tensorObj X (tensorObj Y Z)).lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_tensorObj_eq_map₂_aux,
    lattice_tensorObj_eq_map₂_aux, lattice_tensorObj_eq_map₂_aux, map_map₂]
  exact map₂_assoc (fun x y z ↦ by
    simpa using AlgebraTensorModule.baseChange_assoc_distribBaseChange_symm_tmul x y z) _ _ _

private theorem map_lattice_comm (X Y : LatticePair.{u} R A B) :
    (tensorObj X Y).lattice.map
        (((TensorProduct.comm R X Y).toLinearMap.baseChange B).restrictScalars A) =
      (tensorObj Y X).lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_tensorObj_eq_map₂_aux, map_map₂,
    ← map₂_flip ((tmulBaseChange R B Y X).restrictScalars₁₂ A A)]
  congr 1
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  simpa using AlgebraTensorModule.baseChange_comm_distribBaseChange_symm_tmul x y

private theorem map_lattice_lid (X : LatticePair.{u} R A B) :
    (tensorObj (line R A 1) X).lattice.map
        (((TensorProduct.lid R X).toLinearMap.baseChange B).restrictScalars A) = X.lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_line, map₂_span_singleton_eq_map,
    ← Submodule.map_comp]
  convert map_id X.lattice
  refine LinearMap.ext fun x ↦ ?_
  simpa using AlgebraTensorModule.baseChange_lid_distribBaseChange_symm_one_tmul x

private theorem map_lattice_rid (X : LatticePair.{u} R A B) :
    (tensorObj X (line R A 1)).lattice.map
        (((TensorProduct.rid R X).toLinearMap.baseChange B).restrictScalars A) = X.lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_line, map₂_span_singleton_eq_map_flip,
    ← Submodule.map_comp]
  convert map_id X.lattice
  refine LinearMap.ext fun x ↦ ?_
  simpa using AlgebraTensorModule.baseChange_rid_distribBaseChange_symm_tmul_one x

namespace instMonoidalCategory

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the associator
of `R`-modules. -/
noncomputable def associator (X Y Z : LatticePair.{u} R A B) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoMk (TensorProduct.assoc R X Y Z)
    (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_assoc X Y Z))

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the left unitor
of `R`-modules. -/
noncomputable def leftUnitor (X : LatticePair.{u} R A B) : tensorObj (line R A 1) X ≅ X :=
  isoMk (TensorProduct.lid R X) (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_lid X))

/-- Auxiliary definition used to build `TauCeti.LatticePair.instMonoidalCategory`: the right unitor
of `R`-modules. -/
noncomputable def rightUnitor (X : LatticePair.{u} R A B) : tensorObj X (line R A 1) ≅ X :=
  isoMk (TensorProduct.rid R X) (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_rid X))

/-- Auxiliary definition used to build the braiding of `TauCeti.LatticePair`: the symmetry of
`R`-modules. -/
noncomputable def braiding (X Y : LatticePair.{u} R A B) : tensorObj X Y ≅ tensorObj Y X :=
  isoMk (TensorProduct.comm R X Y)
    (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_comm X Y))

end instMonoidalCategory

noncomputable instance : MonoidalCategoryStruct (LatticePair.{u} R A B) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f X := tensorHom f (𝟙 X)
  tensorHom := tensorHom
  tensorUnit := line R A 1
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-! ### The tensor product, the unit and the structure maps -/

variable {X₁ X₂ X₃ X₄ : LatticePair.{u} R A B}

/-- The lattice of `X ⊗ Y` is the image of the products of the vectors of the two lattices under
the bilinear product `TensorProduct.AlgebraTensorModule.tmulBaseChange`. -/
theorem lattice_tensorObj_eq_map₂ (X Y : LatticePair.{u} R A B) :
    (X ⊗ Y).lattice =
      map₂ ((tmulBaseChange R B X Y).restrictScalars₁₂ A A) X.lattice Y.lattice :=
  lattice_tensorObj_eq_map₂_aux X Y

/-- The lattice of `X ⊗ Y` is the `A`-span of the products of the vectors of the two lattices,
where `b ⊗ t` times `b' ⊗ t'` is `b b' ⊗ (t ⊗ t')`. -/
theorem lattice_tensorObj_eq_span (X Y : LatticePair.{u} R A B) :
    (X ⊗ Y).lattice = span A (Set.image2
      (fun x y ↦ (distribBaseChange R B X Y).symm (x ⊗ₜ[B] y)) X.lattice Y.lattice) :=
  (lattice_tensorObj_eq_map₂ X Y).trans (by simp [map₂_eq_span_image2])

/-- The product of a vector of the lattice of `X` and one of the lattice of `Y` lies in the lattice
of `X ⊗ Y`. -/
theorem distribBaseChange_symm_tmul_mem_lattice_tensorObj {X Y : LatticePair.{u} R A B}
    {x : B ⊗[R] X} {y : B ⊗[R] Y} (hx : x ∈ X.lattice) (hy : y ∈ Y.lattice) :
    (distribBaseChange R B X Y).symm (x ⊗ₜ[B] y) ∈ (X ⊗ Y).lattice :=
  mem_map_of_mem (apply_mem_map₂ _ hx hy)

/-- The unit object is the pair `(R, A)`. -/
theorem tensorUnit_eq : 𝟙_ (LatticePair.{u} R A B) = line R A 1 := (rfl)

@[simp]
theorem lattice_tensorUnit :
    (𝟙_ (LatticePair.{u} R A B)).lattice = span A {(1 : B) ⊗ₜ[R] (1 : R)} :=
  (lattice_line R A (1 : Bˣ)).trans (by rw [Units.val_one])

@[simp]
theorem hom_tensorHom (f : X₁ ⟶ X₂) (g : X₃ ⟶ X₄) :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom := (rfl)

@[simp]
theorem hom_whiskerLeft (X : LatticePair.{u} R A B) (f : X₁ ⟶ X₂) :
    (X ◁ f).hom = f.hom.lTensor X := (rfl)

@[simp]
theorem hom_whiskerRight (f : X₁ ⟶ X₂) (X : LatticePair.{u} R A B) :
    (f ▷ X).hom = f.hom.rTensor X := (rfl)

@[simp]
theorem hom_hom_associator (X Y Z : LatticePair.{u} R A B) :
    (α_ X Y Z).hom.hom = (TensorProduct.assoc R X Y Z).toLinearMap := 
  isoMk_hom_hom _ _

@[simp]
theorem hom_inv_associator (X Y Z : LatticePair.{u} R A B) :
    (α_ X Y Z).inv.hom = (TensorProduct.assoc R X Y Z).symm.toLinearMap := 
  isoMk_inv_hom _ _

@[simp]
theorem hom_hom_leftUnitor (X : LatticePair.{u} R A B) :
    (λ_ X).hom.hom = (TensorProduct.lid R X).toLinearMap := 
  isoMk_hom_hom _ _

@[simp]
theorem hom_inv_leftUnitor (X : LatticePair.{u} R A B) :
    (λ_ X).inv.hom = (TensorProduct.lid R X).symm.toLinearMap := 
  isoMk_inv_hom _ _

@[simp]
theorem hom_hom_rightUnitor (X : LatticePair.{u} R A B) :
    (ρ_ X).hom.hom = (TensorProduct.rid R X).toLinearMap := 
  isoMk_hom_hom _ _

@[simp]
theorem hom_inv_rightUnitor (X : LatticePair.{u} R A B) :
    (ρ_ X).inv.hom = (TensorProduct.rid R X).symm.toLinearMap := 
  isoMk_inv_hom _ _

/-! ### The lattice of a tensor product is the tensor product of the lattices -/

/-- The lattice of `X ⊗ Y` is the tensor product over `A` of the lattices of `X` and `Y`, by
`x ⊗ y ↦ x y`. -/
noncomputable def latticeTensorObjEquiv (X Y : LatticePair.{u} R A B) :
    X.lattice ⊗[A] Y.lattice ≃ₗ[A] (X ⊗ Y).lattice :=
  (X.lattice.tensorProductEquiv (K := B) Y.lattice).trans (tensorLatticeEquiv X Y)

@[simp]
theorem coe_latticeTensorObjEquiv_tmul (X Y : LatticePair.{u} R A B) (x : X.lattice)
    (y : Y.lattice) :
    (latticeTensorObjEquiv X Y (x ⊗ₜ[A] y) : B ⊗[R] (X ⊗[R] Y)) =
      (distribBaseChange R B X Y).symm ((x : B ⊗[R] X) ⊗ₜ[B] (y : B ⊗[R] Y)) := by
  simp only [latticeTensorObjEquiv, LinearEquiv.trans_apply, tensorProductEquiv_tmul]
  exact coe_equivMapOfInjective_apply _ _ _ _

/-- The isomorphism `Ξ ⊗[A] Ξ' ≃ Ξ Ξ'` intertwines the tensor product of the lattice maps of two
morphisms with the lattice map of their tensor product. -/
theorem latticeMap_tensorHom_comp_latticeTensorObjEquiv (f : X₁ ⟶ X₂) (g : X₃ ⟶ X₄) :
    latticeMap (f ⊗ₘ g) ∘ₗ (latticeTensorObjEquiv X₁ X₃).toLinearMap =
      (latticeTensorObjEquiv X₂ X₄).toLinearMap ∘ₗ
        TensorProduct.map (latticeMap f) (latticeMap g) := by
  refine TensorProduct.ext' fun x y ↦ Subtype.ext ?_
  simp [AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange]

/-! ### The symmetric monoidal structure -/

noncomputable instance instMonoidalCategory : MonoidalCategory (LatticePair.{u} R A B) :=
  Monoidal.induced forget
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl
      whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl
      tensorHom_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl
      associator_eq _ _ _ := by
        ext1
        simp only [forget_map, hom_hom_associator]
        exact TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      leftUnitor_eq _ := by
        ext1
        simp only [forget_map, hom_hom_leftUnitor]
        exact TensorProduct.ext' fun _ _ ↦ rfl
      rightUnitor_eq _ := by
        ext1
        simp only [forget_map, hom_hom_rightUnitor]
        exact TensorProduct.ext' fun _ _ ↦ rfl }

/-- The forgetful functor to `R`-modules is monoidal. -/
noncomputable instance : (forget (R := R) (A := A) (B := B)).Monoidal :=
  Monoidal.fromInducedMonoidal _ _

/-- The braiding of lattice pairs is the symmetry `x ⊗ y ↦ y ⊗ x`. -/
noncomputable instance : BraidedCategory (LatticePair.{u} R A B) :=
  .ofFaithful forget braiding fun X Y ↦ by
    ext1
    simp only [forget_map, braiding, isoMk_hom_hom]
    exact TensorProduct.ext' fun _ _ ↦ rfl

@[simp]
theorem hom_hom_braiding (X Y : LatticePair.{u} R A B) :
    (β_ X Y).hom.hom = (TensorProduct.comm R X Y).toLinearMap := 
  isoMk_hom_hom _ _

@[simp]
theorem hom_inv_braiding (X Y : LatticePair.{u} R A B) :
    (β_ X Y).inv.hom = (TensorProduct.comm R X Y).symm.toLinearMap := 
  isoMk_inv_hom _ _

/-- The forgetful functor to `R`-modules is braided. -/
noncomputable instance : (forget (R := R) (A := A) (B := B)).Braided where

noncomputable instance : SymmetricCategory (LatticePair.{u} R A B) :=
  .ofFaithful forget

/-! ### Tensor products of standard and of rank-one pairs -/

/-- The product of two rank-one lattices: `(R, u A) ⊗ (R, u' A)` has the lattice `u u' A`. -/
theorem lattice_line_tensorObj_line (u u' : Bˣ) :
    (line R A u ⊗ line R A u').lattice =
      span A {((u * u' : Bˣ) : B) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R))} := by
  rw [lattice_tensorObj_eq_map₂, lattice_line, lattice_line, map₂_span_span,
    Set.image2_singleton]
  simp

section Standard

variable [Algebra R A] [IsScalarTower R A B]

/-- The unit object is the standard pair on `R`. -/
theorem lattice_tensorUnit_eq_standardLattice :
    (𝟙_ (LatticePair.{u} R A B)).lattice = standardLattice R A B R :=
  (standardLattice_self R A B).symm

/-- The tensor product of the standard pairs of `T` and `T'` is the standard pair of
`T ⊗[R] T'`. -/
theorem lattice_standard_tensorObj_standard (T T' : Type u) [AddCommGroup T] [Module R T]
    [Module.Free R T] [Module.Finite R T] [AddCommGroup T'] [Module R T'] [Module.Free R T']
    [Module.Finite R T'] :
    (standard R A B T ⊗ standard R A B T').lattice = standardLattice R A B (T ⊗[R] T') := by
  let b := Module.Free.chooseBasis R T
  let b' := Module.Free.chooseBasis R T'
  rw [lattice_tensorObj_eq_map₂, lattice_standard, lattice_standard,
    standardLattice_eq_span_baseChange R A B b, standardLattice_eq_span_baseChange R A B b',
    standardLattice_eq_span_baseChange R A B (b.tensorProduct b'), map₂_span_span]
  congr 1
  ext x
  simp [Set.mem_image2, Basis.tensorProduct_apply']

end Standard

end LatticePair

end TauCeti
