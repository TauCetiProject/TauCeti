/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Set.Finite.Basic

/-!
# Biproducts of families with finite support

Criteria for biproducts over an index type that may be infinite.

* `CategoryTheory.Limits.isBilimitOfTotalFinset`: in a preadditive category, a bicone is a biproduct
  if a finite sum of the idempotents `π j ≫ ι j` is the identity. The members of the family outside
  the finite set are then zero objects (`CategoryTheory.Limits.Bicone.isZero_of_total_of_notMem`).
* `CategoryTheory.Limits.hasBiproduct_of_finite_setOf_not_isZero`: in a category with zero morphisms
  and finite biproducts, a family with only finitely many nonzero members has a biproduct.

In a preadditive category, a finite sum of composites with the inclusions of a bicone has the
expected components (`CategoryTheory.Limits.Bicone.sum_comp_ι_comp_π`).
-/

public section

universe w v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {J : Type w} {f : J → C}

/-- The sum of the composites `gᵢ ≫ ιᵢ` over a finite set `S` of indices has the component `gⱼ` for
every `j` in `S`. The bicone need not be a biproduct. -/
@[reassoc]
theorem Bicone.sum_comp_ι_comp_π [Preadditive C] (b : Bicone f) {S : Finset J} {j : J} (hj : j ∈ S)
    {X : C} (g : ∀ i, X ⟶ f i) : (∑ i ∈ S, g i ≫ b.ι i) ≫ b.π j = g j := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j hj fun i _ hij ↦ by
    rw [Category.assoc, bicone_ι_π_ne b hij, comp_zero], Category.assoc, bicone_ι_π_self,
    Category.comp_id]

/-- If the sum of the idempotents `πⱼ ≫ ιⱼ` of a bicone over a finite set `S` of indices is the
identity, then the members of the family outside `S` are zero objects. -/
theorem Bicone.isZero_of_total_of_notMem [Preadditive C] (b : Bicone f) {S : Finset J}
    (total : ∑ j ∈ S, b.π j ≫ b.ι j = 𝟙 b.pt) {j : J} (hj : j ∉ S) : IsZero (f j) := by
  have h : b.ι j ≫ (∑ i ∈ S, b.π i ≫ b.ι i) = 0 := by
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← Category.assoc, bicone_ι_π_ne b (ne_of_mem_of_not_mem hi hj).symm, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← bicone_ι_π_self b j, ← Category.comp_id (b.ι j), ← total, h,
    zero_comp]

/-- A bicone in a preadditive category is a biproduct if a finite sum of the idempotents `πⱼ ≫ ιⱼ`
is the identity. The index type may be infinite.

This generalizes `CategoryTheory.Limits.isBilimitOfTotal`, whose proof it follows, from the sum over
a finite index type to a sum over a `Finset`. -/
def isBilimitOfTotalFinset [Preadditive C] (b : Bicone f) (S : Finset J)
    (total : ∑ j ∈ S, b.π j ≫ b.ι j = 𝟙 b.pt) : b.IsBilimit := by
  classical
  exact
  { isLimit :=
      { lift := fun s ↦ ∑ j ∈ S, s.π.app ⟨j⟩ ≫ b.ι j
        fac := by
          rintro s ⟨j⟩
          rw [Bicone.toCone_π_app, Preadditive.sum_comp, Finset.sum_eq_single j]
          · rw [Category.assoc, bicone_ι_π_self b]
            exact Category.comp_id _
          · intro i _ hij
            rw [Category.assoc, bicone_ι_π_ne b hij, comp_zero]
          · exact fun hj ↦ (b.isZero_of_total_of_notMem total hj).eq_of_tgt _ _
        uniq := fun s m hm ↦ by
          have hm (j : J) : m ≫ b.π j = s.π.app ⟨j⟩ := by simpa using hm ⟨j⟩
          rw [← Category.comp_id m]
          dsimp only [Bicone.toCone_pt]
          rw [← total, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Category.assoc, hm] }
    isColimit :=
      { desc := fun s ↦ ∑ j ∈ S, b.π j ≫ s.ι.app ⟨j⟩
        fac := by
          rintro s ⟨j⟩
          rw [Bicone.toCocone_ι_app, Preadditive.comp_sum, Finset.sum_eq_single j]
          · rw [← Category.assoc, bicone_ι_π_self b]
            exact Category.id_comp _
          · intro i _ hij
            rw [← Category.assoc, bicone_ι_π_ne b hij.symm, zero_comp]
          · exact fun hj ↦ (b.isZero_of_total_of_notMem total hj).eq_of_src _ _
        uniq := fun s m hm ↦ by
          have hm (j : J) : b.ι j ≫ m = s.ι.app ⟨j⟩ := by simpa using hm ⟨j⟩
          rw [← Category.id_comp m]
          dsimp only [Bicone.toCocone_pt]
          rw [← total, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Category.assoc, hm] } }

/-- In a category with zero morphisms and finite biproducts, a family with only finitely many
nonzero members has a biproduct: the biproduct of the nonzero members.

This is the counterpart for biproducts of `TauCeti.hasCoproduct_of_finite_setOf_not_isZero`. -/
theorem hasBiproduct_of_finite_setOf_not_isZero [HasZeroMorphisms C] [HasFiniteBiproducts C]
    (hf : {j | ¬ IsZero (f j)}.Finite) : HasBiproduct f := by
  classical
  let S := hf.toFinset
  let g : S → C := fun j ↦ f j
  have hS {j : J} (hj : j ∉ S) : IsZero (f j) := by simpa [S] using hj
  let b : Bicone f :=
    { pt := ⨁ g
      π := fun j ↦ if hj : j ∈ S then biproduct.π g ⟨j, hj⟩ else 0
      ι := fun j ↦ if hj : j ∈ S then biproduct.ι g ⟨j, hj⟩ else 0
      ι_π := fun i j ↦ by
        by_cases hi : i ∈ S
        · by_cases hj : j ∈ S
          · by_cases hij : i = j
            · subst hij
              simp [hi, g]
            · simp [hi, hj, hij]
          · exact (hS hj).eq_of_tgt _ _
        · exact (hS hi).eq_of_src _ _ }
  refine HasBiproduct.mk ⟨b, ?_, ?_⟩
  · exact
    { lift := fun s ↦ biproduct.lift fun j : S ↦ s.π.app ⟨j⟩
      fac := by
        rintro s ⟨j⟩
        by_cases hj : j ∈ S
        · simp [b, hj]
        · exact (hS hj).eq_of_tgt _ _
      uniq := fun s m hm ↦ biproduct.hom_ext _ _ fun j ↦ by
        simpa [b, j.property] using hm ⟨j⟩ }
  · exact
    { desc := fun s ↦ biproduct.desc fun j : S ↦ s.ι.app ⟨j⟩
      fac := by
        rintro s ⟨j⟩
        by_cases hj : j ∈ S
        · simp [b, hj]
        · exact (hS hj).eq_of_src _ _
      uniq := fun s m hm ↦ biproduct.hom_ext' _ _ fun j ↦ by
        simpa [b, j.property] using hm ⟨j⟩ }

end CategoryTheory.Limits
