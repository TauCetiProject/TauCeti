/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Inserter.Basic
public import TauCeti.CategoryTheory.Linear.FullSubcategory
import Mathlib.CategoryTheory.Inserter.Limits

/-!
# Preadditive structure on inserters

Let `F G : C ⥤ D` be additive functors between preadditive categories. The condition on a morphism
of `C` to be a morphism of the inserter of `F` and `G` is additive in the morphism. So
`Inserter F G` is a preadditive category, with sums and differences formed in `C`, and the
projection to `C` is additive. If `C` and `D` only have zero morphisms and `F` and `G` preserve
them, then the inserter has zero morphisms and the projection preserves them.
The full subcategory `CategoryTheory.Inserter.IsoInserter` also inherits the preadditive
structure and zero morphisms under the corresponding assumptions.

A zero object in the source gives a zero object in the inserter, and for additive
functors binary biproducts in the source give binary biproducts in the inserter.
-/

public section

namespace CategoryTheory.Inserter

open Limits

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} {x y : Inserter F G}

section Zero

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms]

/-- The zero morphism of an inserter is zero in the source of the functors. -/
instance instZeroHom : Zero (x ⟶ y) where
  zero := ⟨0, by simp⟩

/-- The zero morphism has zero as underlying morphism. -/
@[simp]
lemma zero_hom : (0 : x ⟶ y).hom = 0 :=
  (rfl)

/-- The inserter of two functors that preserve zero morphisms has zero morphisms. -/
instance instHasZeroMorphisms : HasZeroMorphisms (Inserter F G) where
  comp_zero _ _ := hom_ext comp_zero
  zero_comp _ _ _ _ := hom_ext zero_comp

/-- The projection from an inserter preserves zero morphisms. -/
instance preservesZeroMorphisms_proj : (proj F G).PreservesZeroMorphisms where
  map_zero _ _ := zero_hom

open ZeroObject in
/-- The zero object with the zero structure map is a zero object of the inserter. -/
instance hasZeroObject [HasZeroObject C] : HasZeroObject (Inserter F G) where
  zero := ⟨{ obj := 0, hom := 0 }, (IsZero.iff_id_eq_zero _).mpr
    (hom_ext ((IsZero.iff_id_eq_zero _).mp (isZero_zero C)))⟩

end Zero

section Preadditive

variable [Preadditive C] [Preadditive D] [F.Additive] [G.Additive]

/-- Morphisms of an inserter are added in the source of the functors. -/
instance instAddHom : Add (x ⟶ y) where
  add f g := ⟨f.hom + g.hom, by simp⟩

/-- The negative of a morphism of an inserter is formed in the source of the functors. -/
instance instNegHom : Neg (x ⟶ y) where
  neg f := ⟨-f.hom, by simp⟩

/-- Morphisms of an inserter are subtracted in the source of the functors. -/
instance instSubHom : Sub (x ⟶ y) where
  sub f g := ⟨f.hom - g.hom, by simp⟩

/-- Natural multiples of a morphism of an inserter are formed in the source of the functors. -/
instance instSMulNatHom : SMul ℕ (x ⟶ y) where
  smul n f := ⟨n • f.hom, by
    simp only [Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, comm]⟩

/-- Integer multiples of a morphism of an inserter are formed in the source of the functors. -/
instance instSMulIntHom : SMul ℤ (x ⟶ y) where
  smul n f := ⟨n • f.hom, by
    simp only [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, comm]⟩

/-- The underlying morphism of a sum is the sum of the underlying morphisms. -/
@[simp]
lemma add_hom (f g : x ⟶ y) : (f + g).hom = f.hom + g.hom :=
  (rfl)

/-- The underlying morphism of `-f` is the negative of that of `f`. -/
@[simp]
lemma neg_hom (f : x ⟶ y) : (-f).hom = -f.hom :=
  (rfl)

/-- The underlying morphism of a difference is the difference of the underlying morphisms. -/
@[simp]
lemma sub_hom (f g : x ⟶ y) : (f - g).hom = f.hom - g.hom :=
  (rfl)

/-- The underlying morphism of a natural multiple of `f` is that multiple of the one of `f`. -/
@[simp]
lemma nsmul_hom (n : ℕ) (f : x ⟶ y) : (n • f).hom = n • f.hom :=
  (rfl)

/-- The underlying morphism of an integer multiple of `f` is that multiple of the one of `f`. -/
@[simp]
lemma zsmul_hom (n : ℤ) (f : x ⟶ y) : (n • f).hom = n • f.hom :=
  (rfl)

/-- The inserter of two additive functors is a preadditive category. Morphisms are added in the
source of the functors. -/
instance instPreadditive : Preadditive (Inserter F G) where
  homGroup x y :=
    Function.Injective.addCommGroup (Hom.hom : (x ⟶ y) → (x.obj ⟶ y.obj)) (fun _ _ ↦ hom_ext)
      zero_hom add_hom neg_hom sub_hom (fun f n ↦ nsmul_hom n f) (fun f n ↦ zsmul_hom n f)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

example : (instHasZeroMorphisms : HasZeroMorphisms (Inserter F G)) =
    Preadditive.preadditiveHasZeroMorphisms := by
  with_reducible_and_instances rfl

/-- The projection from the inserter of two additive functors is additive. -/
instance additive_proj : (proj F G).Additive where
  map_add := add_hom _ _

/-- The underlying morphism of a finite sum is the sum of the underlying morphisms. -/
@[simp]
lemma sum_hom {ι : Type*} (s : Finset ι) (f : ι → (x ⟶ y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (proj F G).map_sum f s

/-- Binary biproducts lift to an inserter of additive functors since the second
functor preserves binary products. -/
instance hasBinaryBiproducts [HasBinaryBiproducts C] : HasBinaryBiproducts (Inserter F G) :=
  HasBinaryBiproducts.of_hasBinaryProducts

-- In the full subcategory `IsoInserter F G`, `simp` computes underlying morphisms.
example {x y : IsoInserter F G} (n : ℤ) (f g : x ⟶ y) :
    (n • f - g).hom.hom = n • f.hom.hom - g.hom.hom := by
  simp

end Preadditive

end CategoryTheory.Inserter
