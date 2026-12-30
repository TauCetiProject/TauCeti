/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.SumOfUnits
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import TauCeti.CategoryTheory.Monoidal.Epi
import TauCeti.CategoryTheory.Monoidal.Mono

/-!
# Subquotient hulls and tensor products

If the tensor product is additive and preserves monomorphisms and epimorphisms in each variable, the
tensor product of a member of the hull of `X` and a member of the hull of `X'` lies in the hull of
`X ⊗ X'` (`TauCeti.subquotientHull.tensor`). In an abelian monoidal category, if the hull of
`X` is closed under tensor products and contains the member `S μ` of a family in which `S (μ + ν)`
is a constituent of `S μ ⊗ S ν`, it contains all the `S (n • μ)` with `n ≠ 0`
(`TauCeti.subquotientHull.nsmul`).

A monoidal equivalence identifies the hulls of corresponding objects, including the condition
that these hulls are closed under tensor products. Together with transport of sums of units,
this allows representation-theoretic criteria to be stated in an equivalent tensor category.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, Corollary 2.22.
-/

public section

namespace TauCeti

open CategoryTheory Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- **Tensor products of subquotients.** If `Y` is a subquotient of a finite sum of copies of `X`,
and `Y'` of a finite sum of copies of `X'`, then `Y ⊗ Y'` is a subquotient of a finite sum of copies
of `X ⊗ X'`, provided that tensoring is additive and preserves monomorphisms and epimorphisms in
each variable. -/
theorem subquotientHull.tensor [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
    [∀ X : C, (tensorRight X).PreservesMonomorphisms]
    [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
    [∀ X : C, (tensorRight X).PreservesEpimorphisms] {X X' Y Y' : C}
    (h : subquotientHull X Y) (h' : subquotientHull X' Y') :
    subquotientHull (X ⊗ X') (Y ⊗ Y') := by
  obtain ⟨ι, _, Z, i, p, _, _⟩ := subquotientHull_iff.1 h
  obtain ⟨κ, _, Z', i', p', _, _⟩ := subquotientHull_iff.1 h'
  have : Mono (i ⊗ₘ i') := by
    rw [MonoidalCategory.tensorHom_def]
    infer_instance
  exact subquotientHull.mk ((i ⊗ₘ i') ≫ (rightDistributor _ _ ≪≫
    (biproduct.mapIso fun _ ↦ leftDistributor _ _) ≪≫
    biproductBiproductIso (fun _ : ι ↦ κ) fun _ _ ↦ X ⊗ X').hom) (p ⊗ₘ p')

section Abelian

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Multiples in a tensor-closed hull.** Let `S` be a family of objects of an abelian monoidal
category, indexed by an additive monoid, such that `S (μ + ν)` is a subquotient of a finite sum of
copies of `S μ ⊗ S ν`. If the hull of `X` is closed under tensor products and contains `S μ`, it
contains `S (n • μ)` for all `n ≠ 0`. -/
theorem subquotientHull.nsmul {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    {M : Type*} [AddMonoid M] {S : M → C} {X : C}
    [(subquotientHull X).TensorLE (subquotientHull X) (subquotientHull X)] {μ : M}
    (h : subquotientHull X (S μ)) (hS : ∀ μ ν, subquotientHull (S μ ⊗ S ν) (S (μ + ν))) {n : ℕ}
    (hn : n ≠ 0) : subquotientHull X (S (n • μ)) := by
  induction n, Nat.one_le_iff_ne_zero.2 hn using Nat.le_induction with
  | base => rwa [one_nsmul]
  | succ n hn ih =>
    rw [succ_nsmul]
    exact subquotientHull_le_of_mem (ObjectProperty.prop_tensor (ih (by lia)) h) _ (hS _ _)

end Abelian

end TauCeti

namespace CategoryTheory.Equivalence

open Limits MonoidalCategory TauCeti

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [HasFiniteBiproducts D] [MonoidalCategory D]

/-- A monoidal equivalence preserves and reflects tensor closure of finite-sum and
subquotient hulls. Neither rigidity nor symmetry is needed. -/
@[simp]
theorem tensorLE_subquotientHull_obj_iff (E : C ≌ D) [E.functor.Monoidal] (X : C) :
    (subquotientHull (E.functor.obj X)).TensorLE
        (subquotientHull (E.functor.obj X)) (subquotientHull (E.functor.obj X)) ↔
      (subquotientHull X).TensorLE (subquotientHull X) (subquotientHull X) := by
  constructor
  · intro h
    exact ⟨fun Y Z hY hZ ↦ (E.subquotientHull_obj_iff X (Y ⊗ Z)).1
      ((subquotientHull (E.functor.obj X)).prop_of_iso (Functor.Monoidal.μIso E.functor Y Z)
        (h.prop_tensor _ _ ((E.subquotientHull_obj_iff X Y).2 hY)
          ((E.subquotientHull_obj_iff X Z).2 hZ)))⟩
  · intro h
    refine ⟨fun Y Z hY hZ ↦ ?_⟩
    have hY' : subquotientHull X (E.inverse.obj Y) := (E.subquotientHull_obj_iff _ _).1
      ((subquotientHull (E.functor.obj X)).prop_of_iso (E.counitIso.app Y).symm hY)
    have hZ' : subquotientHull X (E.inverse.obj Z) := (E.subquotientHull_obj_iff _ _).1
      ((subquotientHull (E.functor.obj X)).prop_of_iso (E.counitIso.app Z).symm hZ)
    exact (subquotientHull (E.functor.obj X)).prop_of_iso
      ((Functor.Monoidal.μIso E.functor _ _).symm ≪≫
        tensorIso (E.counitIso.app Y) (E.counitIso.app Z))
      ((E.subquotientHull_obj_iff _ _).2 (h.prop_tensor _ _ hY' hZ'))

/-- Existence of a nontrivial object with tensor-closed hull is invariant under monoidal
equivalence. Here nontrivial means that the object is not a finite sum of units. -/
theorem exists_not_isSumOfUnits_tensorLE_subquotientHull_iff
    (E : C ≌ D) [E.functor.Monoidal] :
    (∃ X : C, ¬ IsSumOfUnits X ∧
      (subquotientHull X).TensorLE (subquotientHull X) (subquotientHull X)) ↔
    ∃ Y : D, ¬ IsSumOfUnits Y ∧
      (subquotientHull Y).TensorLE (subquotientHull Y) (subquotientHull Y) := by
  let := E.inverseMonoidal
  constructor
  · rintro ⟨X, hX, hT⟩
    exact ⟨E.functor.obj X, hX ∘ (E.isSumOfUnits_obj_iff X).1,
      (E.tensorLE_subquotientHull_obj_iff X).2 hT⟩
  · rintro ⟨Y, hY, hT⟩
    exact ⟨E.inverse.obj Y, hY ∘ (E.symm.isSumOfUnits_obj_iff Y).1,
      (E.symm.tensorLE_subquotientHull_obj_iff Y).2 hT⟩

end CategoryTheory.Equivalence
