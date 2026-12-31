/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.Bilattice.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Flat

/-!
# Tensor products of bilattices

For a domain `R` with fraction field `K`, the tensor product of two bilattices is the tensor
product over `K` with the two lattices spanned by pure tensors from the corresponding lattices.
The unit is `(K, R, R)`. These operations give a symmetric monoidal category. The coherence
maps are the usual ones on vector spaces, so a tensor construction on bilattices remembers
the same comparison maps after forgetting the lattices.

Tensoring on either side preserves short exact sequences over a valuation ring.
More generally, it suffices that the lattices in the first tensor factor of the final
term are flat. This makes the final tensor comparison injective, so exactness over
`R` descends to the tensor images.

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

universe u v

namespace TauCeti.Bilattice

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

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

/-- A morphism out of a tensor product is determined by its values on pure tensors. -/
theorem tensor_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : X) (y : Y), f.hom (x ⊗ₜ[K] y) = g.hom (x ⊗ₜ[K] y)) : f = g :=
  hom_ext (TensorProduct.ext' h)

section Lift

variable (f : X →ₗ[K] Y →ₗ[K] Z)
  (h₁ : ∀ x ∈ X.lattice₁, ∀ y ∈ Y.lattice₁, f x y ∈ Z.lattice₁)
  (h₂ : ∀ x ∈ X.lattice₂, ∀ y ∈ Y.lattice₂, f x y ∈ Z.lattice₂)

/-- Lift a bilinear map preserving each pair of corresponding lattices. -/
def tensorLift : X ⊗ Y ⟶ Z :=
  ofHom (TensorProduct.lift f)
    (map₂_le (r := Z.lattice₁.comap ((TensorProduct.lift f).restrictScalars R)) |>.mpr
      fun x hx y hy ↦ by simpa using h₁ x hx y hy)
    (map₂_le (r := Z.lattice₂.comap ((TensorProduct.lift f).restrictScalars R)) |>.mpr
      fun x hx y hy ↦ by simpa using h₂ x hx y hy)

/-- The underlying linear map of the bilattice lift is the ordinary tensor lift. -/
theorem hom_tensorLift : (tensorLift f h₁ h₂).hom = TensorProduct.lift f := (rfl)

/-- The lift agrees with the bilinear map on pure tensors. -/
@[simp]
theorem tensorLift_tmul (x : X) (y : Y) :
    (tensorLift f h₁ h₂).hom (x ⊗ₜ[K] y) = f x y := by
  rw [hom_tensorLift, TensorProduct.lift.tmul]

/-- Agreement on pure tensors characterizes the lift uniquely. -/
theorem eq_tensorLift (g : X ⊗ Y ⟶ Z)
    (h : ∀ (x : X) (y : Y), g.hom (x ⊗ₜ[K] y) = f x y) : g = tensorLift f h₁ h₂ :=
  tensor_ext fun x y ↦ by rw [h, tensorLift_tmul]

end Lift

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

instance : (forgetToModuleCat.{v,u,v} (R := R) (K := K)).Monoidal :=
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

instance : (forgetToModuleCat.{v,u,v} (R := R) (K := K)).Braided where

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

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Left tensoring by a bilattice with flat lattices preserves short exact sequences. -/
theorem ShortExact.whiskerLeft (h : ShortExact f g) (W : Bilattice.{v} R K)
    [Module.Flat R W.lattice₁] [Module.Flat R W.lattice₂] :
    ShortExact (W ◁ f) (W ◁ g) := by
  obtain ⟨hi, he, hs, he₁, hs₁, he₂, hs₂⟩ := h
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap _ hi,
    lTensor_exact W he hs, LinearMap.lTensor_surjective W hs,
    ?_, ?_, ?_, ?_⟩
  · simp only [Hom.lattice₁Map_def, hom_whiskerLeft] at he₁ ⊢
    exact exact_restrict_lTensor W.lattice₁
      (tensorProductMap_injective_of_flat (nonZeroDivisors R) W.lattice₁ Z.lattice₁)
      f.apply_mem_lattice₁ g.apply_mem_lattice₁ he₁
  · rw [← MonoidalCategory.id_tensorHom]
    exact surjective_lattice₁Map_tensorHom (f := (𝟙 W)) (g := g)
      (by simp [Function.surjective_id]) hs₁
  · simp only [Hom.lattice₂Map_def, hom_whiskerLeft] at he₂ ⊢
    exact exact_restrict_lTensor W.lattice₂
      (tensorProductMap_injective_of_flat (nonZeroDivisors R) W.lattice₂ Z.lattice₂)
      f.apply_mem_lattice₂ g.apply_mem_lattice₂ he₂
  · rw [← MonoidalCategory.id_tensorHom]
    exact surjective_lattice₂Map_tensorHom (f := (𝟙 W)) (g := g)
      (by simp [Function.surjective_id]) hs₂

/-- Tensoring on the right by any bilattice preserves short exact sequences
when both lattices of the quotient are flat. -/
theorem ShortExact.whiskerRight (h : ShortExact f g) (W : Bilattice.{v} R K)
    [Module.Flat R Z.lattice₁] [Module.Flat R Z.lattice₂] :
    ShortExact (f ▷ W) (g ▷ W) := by
  obtain ⟨hi, he, hs, he₁, hs₁, he₂, hs₂⟩ := h
  refine ⟨Module.Flat.rTensor_preserves_injective_linearMap _ hi,
    rTensor_exact W he hs, LinearMap.rTensor_surjective W hs,
    ?_, ?_, ?_, ?_⟩
  · simp only [Hom.lattice₁Map_def, hom_whiskerRight] at he₁ hs₁ ⊢
    exact exact_restrict_rTensor W.lattice₁
      (tensorProductMap_injective_of_flat (nonZeroDivisors R) Z.lattice₁ W.lattice₁)
      f.apply_mem_lattice₁ g.apply_mem_lattice₁ he₁ hs₁
  · rw [← MonoidalCategory.tensorHom_id]
    exact surjective_lattice₁Map_tensorHom (f := g) (g := (𝟙 W))
      hs₁ (by simp [Function.surjective_id])
  · simp only [Hom.lattice₂Map_def, hom_whiskerRight] at he₂ hs₂ ⊢
    exact exact_restrict_rTensor W.lattice₂
      (tensorProductMap_injective_of_flat (nonZeroDivisors R) Z.lattice₂ W.lattice₂)
      f.apply_mem_lattice₂ g.apply_mem_lattice₂ he₂ hs₂
  · rw [← MonoidalCategory.tensorHom_id]
    exact surjective_lattice₂Map_tensorHom (f := g) (g := (𝟙 W))
      hs₂ (by simp [Function.surjective_id])

end TauCeti.Bilattice
