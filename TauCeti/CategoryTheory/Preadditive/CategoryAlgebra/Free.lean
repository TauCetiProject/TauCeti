/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.CategoryTheory.Linear.Free
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Basic

/-!
# The category algebra of the linearization of a finite poset

Let `k` be a commutative ring and `α` a finite preorder, viewed as a thin category. Its
`k`-linearization `CategoryTheory.Free k α` has a morphism group `a ⟶ b` that is a copy of `k`
when `a ≤ b` and zero otherwise. So an element of the category algebra
`TauCeti.CategoryAlgebra (Free k α)` is a family of scalars `x(a, b)`, vanishing unless `a ≤ b`,
and the diagrammatic product `(x * y)(a, c) = ∑_b x(a, b) y(b, c)` only involves `a ≤ b ≤ c`.
This is the incidence algebra of `α` ([Mitchell, §7, Example 1]): the category algebra of
`Free k α` is `IncidenceAlgebra k α`, as a ring, and as a `k`-algebra when `α` is a partial order.
Reading off the scalar of a morphism of `Free k α` is its augmentation
`CategoryTheory.Free.augmentation`, the sum of its coefficients.

For a finite linear order the incidence algebra is the algebra of upper triangular matrices
(`IncidenceAlgebra.upperTriangularAlgEquiv`). So the category algebra of the `k`-linear quiver
`0 → 1`, the linearization `Free k (Fin 2)` of the poset `0 < 1`, is the algebra `T₂(k)` of upper
triangular `2 × 2` matrices, and by [Mitchell, Theorem 7.1]
(`TauCeti.CategoryAlgebra.moduleCatEquivModCat`) its modules are the left `T₂(k)`-modules.

## Main definitions

* `TauCeti.categoryAlgebraFreeRingEquiv k α : CategoryAlgebra (Free k α) ≃+* IncidenceAlgebra k α`
  for a finite preorder `α`, sending `x` to `(a, b) ↦ augmentation (x (a, b))`.
* `TauCeti.categoryAlgebraFreeAlgEquiv k α`: the same identification as `k`-algebras, for a finite
  partial order `α`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §7, Example 1, p. 33 (for
  a finite poset `π` and a ring `R`, the ring `[Rπ]` of the free additive category is the ring of
  `|π| × |π|` matrices `[r_pq]` with `r_pq = 0` unless `p ≤ q`, the incidence algebra of Rota, and
  for a totally ordered set of `n` elements it is the ring of `n × n` triangular matrices).
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

variable (k : Type*) [CommRing k] (α : Type*)

section Preorder

variable [Preorder α]

/-- The morphism `a ⟶ b` of `Free k α` with augmentation `c`, for `a ≤ b`, and `0` otherwise. -/
private def homOfScalar (a b : α) (c : k) :
    (Free.embedding k α).obj a ⟶ (Free.embedding k α).obj b :=
  open Classical in
  if h : a ≤ b then c • (Free.embedding k α).map (homOfLE h) else 0

private theorem augmentation_homOfScalar {a b : α} (h : a ≤ b) (c : k) :
    Free.augmentation k (homOfScalar k α a b c) = c := by
  rw [homOfScalar, dite_eq_left h, map_smul, Free.augmentation_embedding_map, smul_eq_mul, mul_one]

private theorem homOfScalar_augmentation (a b : α)
    (f : (Free.embedding k α).obj a ⟶ (Free.embedding k α).obj b) :
    homOfScalar k α a b (Free.augmentation k f) = f := by
  by_cases h : a ≤ b
  · rw [homOfScalar, dite_eq_left h]
    obtain ⟨r, rfl⟩ := Free.exists_eq_smul_embedding_map k f (homOfLE h)
    rw [map_smul, Free.augmentation_embedding_map, smul_eq_mul, mul_one]
  · rw [Free.eq_zero_of_not_le k h f]
    exact Free.eq_zero_of_not_le k h _

/-- The entries of an element of the category algebra of `Free k α`, read as scalars. -/
private def toIncidenceAlgebra (x : CategoryAlgebra (Free k α)) : IncidenceAlgebra k α :=
  ⟨fun a b ↦ Free.augmentation k (x ((Free.embedding k α).obj a, (Free.embedding k α).obj b)),
    fun a b h ↦ by
      rw [Free.eq_zero_of_not_le k h (x ((Free.embedding k α).obj a, _)), map_zero]⟩

private theorem toIncidenceAlgebra_apply (x : CategoryAlgebra (Free k α)) (a b : α) :
    toIncidenceAlgebra k α x a b =
      Free.augmentation k (x ((Free.embedding k α).obj a, (Free.embedding k α).obj b)) :=
  (rfl)

variable [Fintype α]

/-- The element of the category algebra of `Free k α` with the entries of an element of the
incidence algebra as augmentations. -/
private def ofIncidenceAlgebra (f : IncidenceAlgebra k α) : CategoryAlgebra (Free k α) :=
  ∑ p : α × α, CategoryAlgebra.single _ _ (homOfScalar k α p.1 p.2 (f p.1 p.2))

private theorem ofIncidenceAlgebra_apply (f : IncidenceAlgebra k α) (a b : α) :
    ofIncidenceAlgebra k α f ((Free.embedding k α).obj a, (Free.embedding k α).obj b) =
      homOfScalar k α a b (f a b) := by
  rw [ofIncidenceAlgebra, CategoryAlgebra.finsetSum_apply]
  refine (Finset.sum_eq_single_of_mem (a, b) (Finset.mem_univ _) fun p _ hp ↦ ?_).trans ?_
  · exact CategoryAlgebra.single_apply_of_ne (C := Free k α)
      (fun h ↦ hp (Prod.ext_iff.2 (Prod.ext_iff.1 h))) _
  exact CategoryAlgebra.single_apply_same _

variable [LocallyFiniteOrder α]

/-- **The category algebra of the linearization of a finite preorder is its incidence algebra.**
An element `x` of the category algebra of `Free k α` goes to the function `(a, b) ↦ x(a, b)`,
where the morphism `x(a, b) : a ⟶ b` of `Free k α` is read as a scalar through its augmentation.
-/
def categoryAlgebraFreeRingEquiv : CategoryAlgebra (Free k α) ≃+* IncidenceAlgebra k α where
  toFun := toIncidenceAlgebra k α
  invFun := ofIncidenceAlgebra k α
  left_inv x := by
    ext a b
    -- The objects of `Free k α` are the elements of `α`.
    obtain ⟨a, rfl⟩ : ∃ a' : α, (Free.embedding k α).obj a' = a := ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b' : α, (Free.embedding k α).obj b' = b := ⟨b, rfl⟩
    rw [ofIncidenceAlgebra_apply, toIncidenceAlgebra_apply, homOfScalar_augmentation]
  right_inv f := by
    ext a b h
    rw [toIncidenceAlgebra_apply, ofIncidenceAlgebra_apply, augmentation_homOfScalar k α h]
  map_add' x y := by
    ext a b
    simp only [toIncidenceAlgebra_apply, CategoryAlgebra.add_apply, map_add,
      IncidenceAlgebra.add_apply]
  map_mul' x y := by
    classical
    ext a c
    -- Only the composites through objects `b` with `a ≤ b ≤ c` can be nonzero.
    have hs : ∀ b ∉ (Finset.Icc a c).image (Free.embedding k α).obj,
        x ((Free.embedding k α).obj a, b) ≫ y (b, (Free.embedding k α).obj c) = 0 := by
      intro b hb
      obtain ⟨b, rfl⟩ : ∃ b' : α, (Free.embedding k α).obj b' = b := ⟨b, rfl⟩
      rw [Finset.mem_image] at hb
      rcases not_and_or.1 fun h ↦ hb ⟨b, Finset.mem_Icc.2 h, rfl⟩ with h | h
      · rw [Free.eq_zero_of_not_le k h (x ((Free.embedding k α).obj a, _)), Limits.zero_comp]
      · rw [Free.eq_zero_of_not_le k h (y (_, (Free.embedding k α).obj c)), Limits.comp_zero]
    rw [toIncidenceAlgebra_apply, CategoryAlgebra.mul_apply_eq_sum _ _ _ _ _ hs, map_sum,
      Finset.sum_image (g := (Free.embedding k α).obj) fun _ _ _ _ h ↦ h,
      IncidenceAlgebra.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ Free.augmentation_comp k _ _

@[simp]
theorem categoryAlgebraFreeRingEquiv_apply (x : CategoryAlgebra (Free k α)) (a b : α) :
    categoryAlgebraFreeRingEquiv k α x a b =
      Free.augmentation k (x ((Free.embedding k α).obj a, (Free.embedding k α).obj b)) :=
  (rfl)

/-- The matrix unit with entry `f : a ⟶ b` goes to the function with the single nonzero value
`augmentation f` at `(a, b)`. -/
theorem categoryAlgebraFreeRingEquiv_single [DecidableEq α] {a b : α}
    (f : (Free.embedding k α).obj a ⟶ (Free.embedding k α).obj b) (a' b' : α) :
    categoryAlgebraFreeRingEquiv k α (CategoryAlgebra.single _ _ f) a' b' =
      if a = a' ∧ b = b' then Free.augmentation k f else 0 := by
  rw [categoryAlgebraFreeRingEquiv_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [CategoryAlgebra.single_apply_same]
  · rw [CategoryAlgebra.single_apply_of_ne (x := (Free.embedding k α).obj a)
      (y := (Free.embedding k α).obj b) (x' := (Free.embedding k α).obj a')
      (y' := (Free.embedding k α).obj b') (fun h' ↦ h (Prod.ext_iff.1 h')) f, map_zero]

/-- For `a ≤ b`, the entry at `(a, b)` of the element of the category algebra corresponding to `f`
is `f a b` times the morphism `a ⟶ b` of `α`. The entries at `(a, b)` with `¬a ≤ b` vanish, as
there are no nonzero morphisms `a ⟶ b`. -/
theorem categoryAlgebraFreeRingEquiv_symm_apply (f : IncidenceAlgebra k α) {a b : α}
    (h : a ≤ b) :
    (categoryAlgebraFreeRingEquiv k α).symm f
        ((Free.embedding k α).obj a, (Free.embedding k α).obj b) =
      f a b • (Free.embedding k α).map (homOfLE h) :=
  (ofIncidenceAlgebra_apply k α f a b).trans (by rw [homOfScalar, dite_eq_left h])

/-- The identification of the category algebra of `Free k α` with the incidence algebra is
`k`-linear. -/
theorem categoryAlgebraFreeRingEquiv_smul (r : k) (x : CategoryAlgebra (Free k α)) :
    categoryAlgebraFreeRingEquiv k α (r • x) = r • categoryAlgebraFreeRingEquiv k α x := by
  ext a b
  simp only [categoryAlgebraFreeRingEquiv_apply, CategoryAlgebra.smul_apply, map_smul,
    IncidenceAlgebra.constSMul_apply]

end Preorder

section PartialOrder

variable [PartialOrder α] [Fintype α] [DecidableEq α] [LocallyFiniteOrder α]

/-- **The category algebra of the linearization of a finite poset is its incidence algebra**, as
`k`-algebras ([Mitchell, §7, Example 1]). This is `TauCeti.categoryAlgebraFreeRingEquiv`, which
is `k`-linear. -/
def categoryAlgebraFreeAlgEquiv : CategoryAlgebra (Free k α) ≃ₐ[k] IncidenceAlgebra k α :=
  AlgEquiv.ofCommutes (categoryAlgebraFreeRingEquiv k α) fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, categoryAlgebraFreeRingEquiv_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one]

@[simp]
theorem categoryAlgebraFreeAlgEquiv_apply (x : CategoryAlgebra (Free k α)) :
    categoryAlgebraFreeAlgEquiv k α x = categoryAlgebraFreeRingEquiv k α x :=
  (rfl)

@[simp]
theorem categoryAlgebraFreeAlgEquiv_symm_apply (f : IncidenceAlgebra k α) :
    (categoryAlgebraFreeAlgEquiv k α).symm f = (categoryAlgebraFreeRingEquiv k α).symm f :=
  (rfl)

end PartialOrder

end TauCeti
