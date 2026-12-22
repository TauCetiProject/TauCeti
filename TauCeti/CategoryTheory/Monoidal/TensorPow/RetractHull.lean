/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
import Mathlib.Basic.Finite.Sigma
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.ObjectProperty.Biproducts

/-!
# Retracts of finite sums of tensor powers

For an object `X` of a monoidal category with finite biproducts, `TauCeti.tensorPowRetractHull X`
is the class of retracts of finite biproducts of tensor powers `X^{⊗ n}` with `n ≥ 0`. The zeroth
tensor power is the unit, so the hull contains the unit.

If the tensor product is additive in both variables, the hull is the smallest class of objects
which contains `X` and is closed under tensor products, finite products and retracts, and which
contains the unit (`TauCeti.tensorPowRetractHull_le_iff`).

Compare `TauCeti.IsTensorGenerator`, which also allows tensor powers of the dual of `X` and
subquotients in place of retracts. Over a general coefficient ring, a subquotient of a
representation on a finite projective module need not have a projective underlying module, while a
retract does. So the retract hull is the notion for representations on finite projective modules.

## Main definitions

* `TauCeti.tensorPowRetractHull`: retracts of finite biproducts of tensor powers of an object.

## Main results

* `TauCeti.tensorPowRetractHull_le_iff`: the universal property of the hull.
* `TauCeti.tensorPowRetractHull_le_tensorPowRetractHull_iff`: the hull of `Y` is contained in the
  hull of `X` exactly when `Y` is in the hull of `X`.
* `TauCeti.tensorPowRetractHull_obj`: a monoidal functor preserving finite biproducts maps the hull
  of `X` into the hull of its image.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u v' u'

namespace TauCeti

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  [HasFiniteBiproducts C]

/-- The class of retracts of finite biproducts of tensor powers `X^{⊗ n}`, `n ≥ 0`. -/
def tensorPowRetractHull (X : C) : ObjectProperty C := fun Y ↦
  ∃ (ι : Type) (_ : Finite ι) (a : ι → ℕ), Nonempty (Retract Y (⨁ fun j ↦ tensorPow X (a j)))

/-- Unfolding `tensorPowRetractHull`. -/
theorem tensorPowRetractHull_iff (X Y : C) :
    tensorPowRetractHull X Y ↔ ∃ (ι : Type) (_ : Finite ι) (a : ι → ℕ),
      Nonempty (Retract Y (⨁ fun j ↦ tensorPow X (a j))) :=
  Iff.rfl

variable (X : C)

/-- The hull contains the tensor powers of `X`. -/
theorem tensorPowRetractHull_tensorPow (n : ℕ) : tensorPowRetractHull X (tensorPow X n) :=
  ⟨Unit, inferInstance, fun _ ↦ n,
    ⟨.ofIso (biproductUniqueIso fun _ ↦ tensorPow X n).symm⟩⟩

instance : (tensorPowRetractHull X).IsStableUnderRetracts where
  of_retract r := fun ⟨ι, _, a, ⟨s⟩⟩ ↦ ⟨ι, inferInstance, a, ⟨r.trans s⟩⟩

/-- The hull contains `X`. -/
theorem tensorPowRetractHull_self : tensorPowRetractHull X X :=
  (tensorPowRetractHull X).prop_of_iso (ρ_ X) (tensorPowRetractHull_tensorPow X 1)

instance : (tensorPowRetractHull X).ContainsUnit where
  prop_unit := tensorPowRetractHull_tensorPow X 0

variable {X}

/-- The hull is closed under finite biproducts. -/
theorem tensorPowRetractHull_biproduct {J : Type} [Finite J] {Y : J → C}
    (hY : ∀ j, tensorPowRetractHull X (Y j)) : tensorPowRetractHull X (⨁ Y) := by
  choose ι _ a r using hY
  refine ⟨Σ j, ι j, inferInstance, fun p ↦ a p.1 p.2, ⟨Retract.trans ?_ (.ofIso
    (biproductBiproductIso (fun j ↦ ι j) fun j i ↦ tensorPow X (a j i)))⟩⟩
  exact { i := biproduct.map fun j ↦ (r j).some.i, r := biproduct.map fun j ↦ (r j).some.r }

instance : (tensorPowRetractHull X).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun _ _ _ ↦
    tensorPowRetractHull_biproduct

/-- The hull of `X` is contained in every class which contains the tensor powers of `X` and is
closed under finite products and retracts. -/
theorem tensorPowRetractHull_le_of_tensorPow {P : ObjectProperty C} [P.IsStableUnderRetracts]
    [P.IsClosedUnderFiniteProducts] (h : ∀ n, P (tensorPow X n)) : tensorPowRetractHull X ≤ P := by
  rintro Y ⟨ι, _, a, ⟨r⟩⟩
  exact P.prop_of_retract r (P.prop_of_isLimit_fan (biproduct.isLimit _) fun j ↦ h (a j))

/-- **Universal property of the hull.** The hull of `X` is contained in a monoidal class closed
under finite products and retracts exactly when `X` is in the class. -/
theorem tensorPowRetractHull_le_iff {P : ObjectProperty C} [P.IsMonoidal]
    [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts] :
    tensorPowRetractHull X ≤ P ↔ P X := by
  refine ⟨fun h ↦ h _ (tensorPowRetractHull_self X), fun h ↦
    tensorPowRetractHull_le_of_tensorPow fun n ↦ ?_⟩
  induction n with
  | zero => exact P.prop_unit
  | succ n ih => exact ObjectProperty.prop_tensor h ih

end Basic

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C] {X Y : C}

/-- The hull is closed under tensor products and contains the unit. -/
instance : (tensorPowRetractHull X).IsMonoidal where
  prop_tensor := by
    rintro Y Z ⟨ι, _, a, ⟨r⟩⟩ ⟨κ, _, b, ⟨s⟩⟩
    refine (tensorPowRetractHull X).prop_of_retract
      (Y := (⨁ fun i ↦ tensorPow X (a i)) ⊗ ⨁ fun k ↦ tensorPow X (b k))
      ⟨r.i ⊗ₘ s.i, r.r ⊗ₘ s.r, by simp⟩ ?_
    refine (tensorPowRetractHull X).prop_of_iso (rightDistributor _ _).symm
      (tensorPowRetractHull_biproduct fun i ↦ ?_)
    refine (tensorPowRetractHull X).prop_of_iso (leftDistributor _ _).symm
      (tensorPowRetractHull_biproduct fun k ↦ ?_)
    exact (tensorPowRetractHull X).prop_of_iso (tensorPowAddIso X (a i) (b k)).symm
      (tensorPowRetractHull_tensorPow X _)

/-- The hull of `Y` is contained in the hull of `X` exactly when `Y` is in the hull of `X`. -/
theorem tensorPowRetractHull_le_tensorPowRetractHull_iff :
    tensorPowRetractHull Y ≤ tensorPowRetractHull X ↔ tensorPowRetractHull X Y :=
  tensorPowRetractHull_le_iff

end Preadditive

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [HasZeroMorphisms D]
  [HasFiniteBiproducts D]

/-- A monoidal functor preserving finite biproducts maps the hull of `X` into the hull of the image
of `X`. -/
theorem tensorPowRetractHull_obj (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteBiproducts F] {X Y : C} (h : tensorPowRetractHull X Y) :
    tensorPowRetractHull (F.obj X) (F.obj Y) := by
  obtain ⟨ι, _, a, ⟨r⟩⟩ := h
  exact ⟨ι, inferInstance, a, ⟨(r.map F).trans (.ofIso (F.mapBiproduct _ ≪≫
    biproduct.mapIso fun j ↦ F.mapTensorPowIso X (a j)))⟩⟩

end Functor

end TauCeti
