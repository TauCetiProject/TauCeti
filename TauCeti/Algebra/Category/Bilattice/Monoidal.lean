/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.Bilattice.Basic
public import TauCeti.LinearAlgebra.TensorProduct.BilinearImage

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
    (map_le_iff_le_comap.mp <|
      (map_map₂_tensorProductMk X.lattice₁ Z.lattice₁ f.hom g.hom).trans_le <|
        map₂_le_map₂ (map_lattice₁_le f) (map_lattice₁_le g))
    (map_le_iff_le_comap.mp <|
      (map_map₂_tensorProductMk X.lattice₂ Z.lattice₂ f.hom g.hom).trans_le <|
        map₂_le_map₂ (map_lattice₂_le f) (map_lattice₂_le g))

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

@[simp]
theorem tensorUnit_eq : 𝟙_ (Bilattice.{v} R K) = unit R K := (rfl)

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

/-- The first lattice of a tensor product realizes the tensor product of the first lattices
naturally in both variables. -/
theorem lattice₁Map_tensorHom_comp_tensorProductEquiv
    [Module.Free R X.lattice₁] [Module.Free R Y.lattice₁] (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).lattice₁Map ∘ₗ (X.lattice₁.tensorProductEquiv (K := K) Z.lattice₁).toLinearMap =
      (Y.lattice₁.tensorProductEquiv (K := K) W.lattice₁).toLinearMap ∘ₗ
        TensorProduct.map f.lattice₁Map g.lattice₁Map := by
  refine TensorProduct.ext' fun x y ↦ Subtype.ext ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    tensorProductEquiv_tmul, Hom.coe_lattice₁Map_apply, hom_tensorHom, TensorProduct.map_tmul]
  exact TensorProduct.map_tmul _ _ _ _

/-- The second lattice of a tensor product realizes the tensor product of the second lattices
naturally in both variables. -/
theorem lattice₂Map_tensorHom_comp_tensorProductEquiv
    [Module.Free R X.lattice₂] [Module.Free R Y.lattice₂] (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).lattice₂Map ∘ₗ (X.lattice₂.tensorProductEquiv (K := K) Z.lattice₂).toLinearMap =
      (Y.lattice₂.tensorProductEquiv (K := K) W.lattice₂).toLinearMap ∘ₗ
        TensorProduct.map f.lattice₂Map g.lattice₂Map := by
  refine TensorProduct.ext' fun x y ↦ Subtype.ext ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    tensorProductEquiv_tmul, Hom.coe_lattice₂Map_apply, hom_tensorHom, TensorProduct.map_tmul]
  exact TensorProduct.map_tmul _ _ _ _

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
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap _ h.injective,
    lTensor_exact W h.exact h.surjective, LinearMap.lTensor_surjective W h.surjective,
    ?_, ?_, ?_, ?_⟩
  · rw [← id_tensorHom, ← id_tensorHom,
      Function.Exact.iff_of_ladder_linearEquiv
      (lattice₁Map_tensorHom_comp_tensorProductEquiv (𝟙 W) f)
      (lattice₁Map_tensorHom_comp_tensorProductEquiv (𝟙 W) g)]
    rw [lattice₁Map_id, ← LinearMap.lTensor_def, ← LinearMap.lTensor_def]
    exact lTensor_exact W.lattice₁ h.exact_lattice₁Map h.surjective_lattice₁Map
  · exact surjective_lattice₁Map_tensorHom (f := (𝟙 W)) (g := g)
      (by simp [Function.surjective_id]) h.surjective_lattice₁Map
  · rw [← id_tensorHom, ← id_tensorHom,
      Function.Exact.iff_of_ladder_linearEquiv
      (lattice₂Map_tensorHom_comp_tensorProductEquiv (𝟙 W) f)
      (lattice₂Map_tensorHom_comp_tensorProductEquiv (𝟙 W) g)]
    rw [lattice₂Map_id, ← LinearMap.lTensor_def, ← LinearMap.lTensor_def]
    exact lTensor_exact W.lattice₂ h.exact_lattice₂Map h.surjective_lattice₂Map
  · exact surjective_lattice₂Map_tensorHom (f := (𝟙 W)) (g := g)
      (by simp [Function.surjective_id]) h.surjective_lattice₂Map

/-- Tensoring on the right by any bilattice preserves short exact sequences. -/
theorem ShortExact.whiskerRight (h : ShortExact f g) (W : Bilattice.{v} R K) :
    ShortExact (f ▷ W) (g ▷ W) := by
  refine ⟨Module.Flat.rTensor_preserves_injective_linearMap _ h.injective,
    rTensor_exact W h.exact h.surjective, LinearMap.rTensor_surjective W h.surjective,
    ?_, ?_, ?_, ?_⟩
  · rw [← tensorHom_id, ← tensorHom_id,
      Function.Exact.iff_of_ladder_linearEquiv
      (lattice₁Map_tensorHom_comp_tensorProductEquiv f (𝟙 W))
      (lattice₁Map_tensorHom_comp_tensorProductEquiv g (𝟙 W))]
    rw [lattice₁Map_id, ← LinearMap.rTensor_def, ← LinearMap.rTensor_def]
    exact rTensor_exact W.lattice₁ h.exact_lattice₁Map h.surjective_lattice₁Map
  · exact surjective_lattice₁Map_tensorHom (f := g) (g := (𝟙 W))
      h.surjective_lattice₁Map (by simp [Function.surjective_id])
  · rw [← tensorHom_id, ← tensorHom_id,
      Function.Exact.iff_of_ladder_linearEquiv
      (lattice₂Map_tensorHom_comp_tensorProductEquiv f (𝟙 W))
      (lattice₂Map_tensorHom_comp_tensorProductEquiv g (𝟙 W))]
    rw [lattice₂Map_id, ← LinearMap.rTensor_def, ← LinearMap.rTensor_def]
    exact rTensor_exact W.lattice₂ h.exact_lattice₂Map h.surjective_lattice₂Map
  · exact surjective_lattice₂Map_tensorHom (f := g) (g := (𝟙 W))
      h.surjective_lattice₂Map (by simp [Function.surjective_id])

end TauCeti.Bilattice
