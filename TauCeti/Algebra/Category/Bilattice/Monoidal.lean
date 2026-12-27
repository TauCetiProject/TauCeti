/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.Bilattice.Basic

/-!
# Tensor products of bilattices

For a domain `R` with fraction field `K`, the tensor product of two bilattices is the tensor
product over `K` with the two lattices spanned by pure tensors from the corresponding lattices.
The unit is `(K, R, R)`. These operations give a symmetric monoidal category. The coherence
maps are the usual ones on vector spaces, so a tensor construction on bilattices remembers
the same comparison maps after forgetting the lattices.

Over a valuation ring, tensoring on either side preserves short exact sequences.
We use `Submodule.tensorProductEquiv` to compare each lattice sequence with the tensor
product over `R` of the corresponding integral sequence.

The construction follows Howe and Klevdal, *Admissible pairs and p-adic Hodge structures I*,
§3.2, <https://arxiv.org/abs/2308.11065>. As in
`TauCeti.Algebra.Category.PhiNLatticeModule.Monoidal` and
`TauCeti.Algebra.Category.FiniteIsocrystal.Monoidal`, we use `Monoidal.induced`
along a faithful forgetful functor and `Submodule.map₂_assoc` for the lattices.
We take the carrier universe to be that of `K`, as for the monoidal structure on `ModuleCat K`.
-/

public section

noncomputable section

open CategoryTheory Submodule
open MonoidalCategory
open scoped TensorProduct

universe u v w

namespace TauCeti.Bilattice

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]

/-- Forget both lattices, retaining the underlying vector space. -/
@[expose, simps]
def forgetToModuleCat : Bilattice.{w} R K ⥤ ModuleCat.{w} K where
  obj X := ModuleCat.of K X
  map f := ModuleCat.ofHom f.hom

instance : (forgetToModuleCat.{u,v,w} (R := R) (K := K)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

variable [IsFractionRing R K]

section Construction

variable {X Y Z W : Bilattice.{v} R K}

namespace instMonoidalCategory

/-- The tensor product with the two corresponding tensor lattices. -/
abbrev tensorObj (X Y : Bilattice.{v} R K) : Bilattice.{v} R K :=
  of K (map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R) X.lattice₁ Y.lattice₁)
    (map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R) X.lattice₂ Y.lattice₂)

/-- The tensor product of two morphisms, acting on pure tensors componentwise. -/
abbrev tensorHom (f : X ⟶ Y) (g : Z ⟶ W) : tensorObj X Z ⟶ tensorObj Y W :=
  ofHom (TensorProduct.map f.hom g.hom)
    (map_mem_map₂_tensorProductMk f.apply_mem_lattice₁ g.apply_mem_lattice₁)
    (map_mem_map₂_tensorProductMk f.apply_mem_lattice₂ g.apply_mem_lattice₂)

end instMonoidalCategory

open instMonoidalCategory

instance : MonoidalCategoryStruct (Bilattice.{v} R K) where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f X := tensorHom f (𝟙 X)
  tensorUnit := unit R K
  associator X Y Z := isoMk (TensorProduct.assoc K X Y Z)
    (map_map₂_tensorProductMk_assoc X.lattice₁ Y.lattice₁ Z.lattice₁)
    (map_map₂_tensorProductMk_assoc X.lattice₂ Y.lattice₂ Z.lattice₂)
  leftUnitor X := isoMk (TensorProduct.lid K X)
    (map_map₂_tensorProductMk_lid X.lattice₁) (map_map₂_tensorProductMk_lid X.lattice₂)
  rightUnitor X := isoMk (TensorProduct.rid K X)
    (map_map₂_tensorProductMk_rid X.lattice₁) (map_map₂_tensorProductMk_rid X.lattice₂)

end Construction

variable {X Y Z W : Bilattice.{v} R K}

@[simp]
theorem tensorObj_lattice₁ (X Y : Bilattice.{v} R K) :
    (X ⊗ Y).lattice₁ = map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R)
      X.lattice₁ Y.lattice₁ := (rfl)

@[simp]
theorem tensorObj_lattice₂ (X Y : Bilattice.{v} R K) :
    (X ⊗ Y).lattice₂ = map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R)
      X.lattice₂ Y.lattice₂ := (rfl)

theorem tensorUnit_eq : 𝟙_ (Bilattice.{v} R K) = unit R K := (rfl)

@[simp]
theorem tensorUnit_lattice₁ : (𝟙_ (Bilattice.{v} R K)).lattice₁ = span R {1} := (rfl)

@[simp]
theorem tensorUnit_lattice₂ : (𝟙_ (Bilattice.{v} R K)).lattice₂ = span R {1} := (rfl)

@[simp]
theorem type_tensorUnit [IsDomain R] [IsDiscreteValuationRing R] :
    (𝟙_ (Bilattice.{v} R K)).type = {0} := by
  rw [tensorUnit_eq, type_unit]

@[simp]
theorem hom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom := (rfl)

@[simp]
theorem hom_whiskerLeft (X : Bilattice.{v} R K) (f : Y ⟶ Z) :
    (X ◁ f).hom = f.hom.lTensor X := (rfl)

@[simp]
theorem hom_whiskerRight (f : Y ⟶ Z) (X : Bilattice.{v} R K) :
    (f ▷ X).hom = f.hom.rTensor X := (rfl)

@[simp]
theorem hom_hom_associator (X Y Z : Bilattice.{v} R K) :
    (α_ X Y Z).hom.hom = (TensorProduct.assoc K X Y Z).toLinearMap := isoMk_hom_hom _ _ _

@[simp]
theorem hom_inv_associator (X Y Z : Bilattice.{v} R K) :
    (α_ X Y Z).inv.hom = (TensorProduct.assoc K X Y Z).symm.toLinearMap := isoMk_inv_hom _ _ _

@[simp]
theorem hom_hom_leftUnitor (X : Bilattice.{v} R K) :
    (λ_ X).hom.hom = (TensorProduct.lid K X).toLinearMap := isoMk_hom_hom _ _ _

@[simp]
theorem hom_inv_leftUnitor (X : Bilattice.{v} R K) :
    (λ_ X).inv.hom = (TensorProduct.lid K X).symm.toLinearMap := isoMk_inv_hom _ _ _

@[simp]
theorem hom_hom_rightUnitor (X : Bilattice.{v} R K) :
    (ρ_ X).hom.hom = (TensorProduct.rid K X).toLinearMap := isoMk_hom_hom _ _ _

@[simp]
theorem hom_inv_rightUnitor (X : Bilattice.{v} R K) :
    (ρ_ X).inv.hom = (TensorProduct.rid K X).symm.toLinearMap := isoMk_inv_hom _ _ _

instance instMonoidalCategory : MonoidalCategory (Bilattice.{v} R K) :=
  Monoidal.induced forgetToModuleCat
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl
      whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl
      tensorHom_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl
      associator_eq _ _ _ := by
        ext1
        simp only [forgetToModuleCat_map, hom_hom_associator]
        exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq _ := by
        ext1
        simp only [forgetToModuleCat_map, hom_hom_leftUnitor]
        exact TensorProduct.ext rfl
      rightUnitor_eq _ := by
        ext1
        simp only [forgetToModuleCat_map, hom_hom_rightUnitor]
        exact TensorProduct.ext rfl }

instance : (forgetToModuleCat.{u,v,v} (R := R) (K := K)).Monoidal :=
  Monoidal.fromInducedMonoidal _ _

instance : BraidedCategory (Bilattice.{v} R K) :=
  .ofFaithful forgetToModuleCat
    (fun X Y ↦ isoMk (X := X ⊗ Y) (Y := Y ⊗ X) (TensorProduct.comm K X Y)
      (map_map₂_tensorProductMk_comm X.lattice₁ Y.lattice₁)
      (map_map₂_tensorProductMk_comm X.lattice₂ Y.lattice₂))
    fun X Y ↦ by
      ext1
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, forgetToModuleCat_map,
        isoMk_hom_hom]
      exact TensorProduct.ext' fun _ _ ↦ rfl

@[simp]
theorem hom_hom_braiding (X Y : Bilattice.{v} R K) :
    (β_ X Y).hom.hom = (TensorProduct.comm K X Y).toLinearMap :=
  isoMk_hom_hom (X := X ⊗ Y) (Y := Y ⊗ X) _ _ _

@[simp]
theorem hom_inv_braiding (X Y : Bilattice.{v} R K) :
    (β_ X Y).inv.hom = (TensorProduct.comm K X Y).symm.toLinearMap :=
  isoMk_inv_hom (X := X ⊗ Y) (Y := Y ⊗ X) _ _ _

instance : (forgetToModuleCat.{u,v,v} (R := R) (K := K)).Braided where

instance : SymmetricCategory (Bilattice.{v} R K) := .ofFaithful forgetToModuleCat

@[simp]
theorem forgetToModuleCat_ε :
    Functor.LaxMonoidal.ε (forgetToModuleCat (R := R) (K := K)) = 𝟙 (𝟙_ (ModuleCat.{v} K)) :=
  (rfl)

@[simp]
theorem forgetToModuleCat_η :
    Functor.OplaxMonoidal.η (forgetToModuleCat (R := R) (K := K)) = 𝟙 (𝟙_ (ModuleCat.{v} K)) :=
  (rfl)

@[simp]
theorem forgetToModuleCat_μ (X Y : Bilattice.{v} R K) :
    Functor.LaxMonoidal.μ forgetToModuleCat X Y =
      𝟙 (forgetToModuleCat.obj X ⊗ forgetToModuleCat.obj Y) := (rfl)

@[simp]
theorem forgetToModuleCat_δ (X Y : Bilattice.{v} R K) :
    Functor.OplaxMonoidal.δ forgetToModuleCat X Y =
      𝟙 (forgetToModuleCat.obj X ⊗ forgetToModuleCat.obj Y) := (rfl)

/-- The type of a tensor product consists of all pairwise sums, with multiplicity. -/
@[simp]
theorem type_tensorObj [IsDomain R] [IsDiscreteValuationRing R] (X Y : Bilattice.{v} R K) :
    (X ⊗ Y).type = (X.type ×ˢ Y.type).map fun p ↦ p.1 + p.2 := by
  rw [type_def, type_def, type_def]
  exact latticeElementaryDivisors_map₂_tensorProductMk X.lattice₁ X.lattice₂ Y.lattice₁ Y.lattice₂

/-! ### Exactness on both lattices -/

/-- Surjectivity on the first lattice is preserved by tensor products. -/
theorem surjective_lattice₁Map_tensorHom {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : Function.Surjective f.lattice₁Map) (hg : Function.Surjective g.lattice₁Map) :
    Function.Surjective (f ⊗ₘ g).lattice₁Map := by
  rw [surjective_lattice₁Map_iff] at hf hg ⊢
  rw [hom_tensorHom, tensorObj_lattice₁, tensorObj_lattice₁, map_map₂_tensorProductMk, hf, hg]

/-- Surjectivity on the second lattice is preserved by tensor products. -/
theorem surjective_lattice₂Map_tensorHom {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : Function.Surjective f.lattice₂Map) (hg : Function.Surjective g.lattice₂Map) :
    Function.Surjective (f ⊗ₘ g).lattice₂Map := by
  rw [surjective_lattice₂Map_iff] at hf hg ⊢
  rw [hom_tensorHom, tensorObj_lattice₂, tensorObj_lattice₂, map_map₂_tensorProductMk, hf, hg]

variable [IsDomain R] [ValuationRing R] {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Tensoring on the left by any bilattice preserves short exact sequences. -/
theorem ShortExact.whiskerLeft (h : ShortExact f g) (W : Bilattice.{v} R K) :
    ShortExact (W ◁ f) (W ◁ g) := by
  obtain ⟨hi, he, hs, he₁, hs₁, he₂, hs₂⟩ := h
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap _ hi,
    lTensor_exact W he hs, LinearMap.lTensor_surjective W hs,
    ?_, ?_, ?_, ?_⟩
  · simp only [Hom.lattice₁Map_def, hom_whiskerLeft] at he₁ hs₁ ⊢
    exact exact_restrict_lTensor W.lattice₁ f.apply_mem_lattice₁ g.apply_mem_lattice₁ he₁ hs₁
  · rw [← MonoidalCategory.id_tensorHom]
    exact surjective_lattice₁Map_tensorHom (f := (𝟙 W)) (g := g)
      (by simp [Function.surjective_id]) hs₁
  · simp only [Hom.lattice₂Map_def, hom_whiskerLeft] at he₂ hs₂ ⊢
    exact exact_restrict_lTensor W.lattice₂ f.apply_mem_lattice₂ g.apply_mem_lattice₂ he₂ hs₂
  · rw [← MonoidalCategory.id_tensorHom]
    exact surjective_lattice₂Map_tensorHom (f := (𝟙 W)) (g := g)
      (by simp [Function.surjective_id]) hs₂

/-- Tensoring on the right by any bilattice preserves short exact sequences. -/
theorem ShortExact.whiskerRight (h : ShortExact f g) (W : Bilattice.{v} R K) :
    ShortExact (f ▷ W) (g ▷ W) := by
  obtain ⟨hi, he, hs, he₁, hs₁, he₂, hs₂⟩ := h
  refine ⟨Module.Flat.rTensor_preserves_injective_linearMap _ hi,
    rTensor_exact W he hs, LinearMap.rTensor_surjective W hs,
    ?_, ?_, ?_, ?_⟩
  · simp only [Hom.lattice₁Map_def, hom_whiskerRight] at he₁ hs₁ ⊢
    exact exact_restrict_rTensor W.lattice₁ f.apply_mem_lattice₁ g.apply_mem_lattice₁ he₁ hs₁
  · rw [← MonoidalCategory.tensorHom_id]
    exact surjective_lattice₁Map_tensorHom (f := g) (g := (𝟙 W))
      hs₁ (by simp [Function.surjective_id])
  · simp only [Hom.lattice₂Map_def, hom_whiskerRight] at he₂ hs₂ ⊢
    exact exact_restrict_rTensor W.lattice₂ f.apply_mem_lattice₂ g.apply_mem_lattice₂ he₂ hs₂
  · rw [← MonoidalCategory.tensorHom_id]
    exact surjective_lattice₂Map_tensorHom (f := g) (g := (𝟙 W))
      hs₂ (by simp [Function.surjective_id])

end TauCeti.Bilattice
