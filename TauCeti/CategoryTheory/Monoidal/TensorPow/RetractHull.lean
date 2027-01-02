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
public import TauCeti.CategoryTheory.ObjectProperty.BiproductRetractClosure
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import TauCeti.CategoryTheory.Monoidal.Subcategory.BiproductRetractClosure
import TauCeti.CategoryTheory.Monoidal.TensorPow.Nilpotent

/-!
# Retracts of tensor powers

In a monoidal category the tensor powers of a retract are retracts. If the category has zero
morphisms, then for `n ≥ 1` the biproduct of the powers `(X j)^{⊗ n}` is a retract of the power
`(⨁ X)^{⊗ n}` of the biproduct, provided both biproducts exist. The tensor product need not preserve
zero morphisms or biproducts.

For an object `X` of a monoidal category with finite biproducts, `TauCeti.tensorPowRetractHull X`
is the class of retracts of finite biproducts of tensor powers `X^{⊗ n}` with `n ≥ 0`: the
biproduct-retract closure (`CategoryTheory.ObjectProperty.biproductRetractClosure`) of the tensor
powers. The zeroth tensor power is the unit, so the hull contains the unit.

If the tensor product is additive in both variables, the hull is the smallest class of objects
which contains `X` and is closed under tensor products, finite products and retracts, and which
contains the unit (`TauCeti.tensorPowRetractHull_le_iff`).

Compare `TauCeti.IsTensorGenerator`, which also allows tensor powers of the dual of `X` and
subquotients in place of retracts. Over a general coefficient ring, a subquotient of a
representation on a finite projective module need not have a projective underlying module, while a
retract does. So the retract hull is the notion for representations on finite projective modules.

## Main definitions

* `CategoryTheory.Retract.tensorPow`: the tensor powers of a retract.
* `CategoryTheory.Retract.unitTensorPowMul`: if the unit is a retract of `X^{⊗ m}`, it is a retract
  of `X^{⊗ (m * n)}`.
* `TauCeti.biproductTensorPowRetract`: `⨁ j, (X j)^{⊗ (n + 1)}` as a retract of `(⨁ X)^{⊗ (n + 1)}`.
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

namespace CategoryTheory.Retract

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- The `n`-th tensor power of a retract. -/
def tensorPow (r : Retract X Y) (n : ℕ) :
    Retract (TauCeti.tensorPow X n) (TauCeti.tensorPow Y n) :=
  r.map (TauCeti.tensorPowFunctor C n)

@[simp]
theorem tensorPow_i (r : Retract X Y) (n : ℕ) :
    (r.tensorPow n).i = TauCeti.tensorPowMap r.i n := (rfl)

@[simp]
theorem tensorPow_r (r : Retract X Y) (n : ℕ) :
    (r.tensorPow n).r = TauCeti.tensorPowMap r.r n := (rfl)

/-- If the tensor unit is a retract of `X^{⊗m}`, it is a retract of `X^{⊗(m * n)}`. -/
def unitTensorPowMul {m : ℕ} (r : Retract (𝟙_ C) (TauCeti.tensorPow X m)) (n : ℕ) :
    Retract (𝟙_ C) (TauCeti.tensorPow X (m * n)) :=
  (Retract.ofIso (TauCeti.tensorPowUnitIso n).symm).trans
    ((r.tensorPow n).trans (.ofIso (TauCeti.tensorPowMulIso X m n)))

@[simp]
theorem unitTensorPowMul_i {m : ℕ} (r : Retract (𝟙_ C) (TauCeti.tensorPow X m)) (n : ℕ) :
    (r.unitTensorPowMul n).i = (TauCeti.tensorPowUnitIso n).inv ≫
      TauCeti.tensorPowMap r.i n ≫ (TauCeti.tensorPowMulIso X m n).hom := (rfl)

@[simp]
theorem unitTensorPowMul_r {m : ℕ} (r : Retract (𝟙_ C) (TauCeti.tensorPow X m)) (n : ℕ) :
    (r.unitTensorPowMul n).r = ((TauCeti.tensorPowMulIso X m n).inv ≫
      TauCeti.tensorPowMap r.r n) ≫ (TauCeti.tensorPowUnitIso n).hom := (rfl)

end CategoryTheory.Retract

namespace TauCeti

section BiproductTensorPow

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C]

variable {ι : Type*} (X : ι → C) [HasBiproduct X]

/-- The biproduct of the positive tensor powers `(X j)^{⊗(n+1)}` is a retract of the tensor power
`(⨁ X)^{⊗(n+1)}`, through the tensor powers of the inclusions and projections of `⨁ X`. -/
noncomputable def biproductTensorPowRetract (n : ℕ)
    [h : HasBiproduct fun j ↦ tensorPow (X j) (n + 1)] :
    Retract (⨁ fun j ↦ tensorPow (X j) (n + 1)) (tensorPow (⨁ X) (n + 1)) :=
  -- The powers `(X j)^{⊗(n+1)}` are the values of the functor `tensorPowFunctor C (n + 1)`.
  have : HasBiproduct ((tensorPowFunctor C (n + 1)).obj ∘ X) := h
  { i := (tensorPowFunctor C (n + 1)).biproductComparison' X
    r := (tensorPowFunctor C (n + 1)).biproductComparison X
    retract := (tensorPowFunctor C (n + 1)).biproductComparison'_comp_biproductComparison X }

@[simp]
theorem biproductTensorPowRetract_i (n : ℕ) [HasBiproduct fun j ↦ tensorPow (X j) (n + 1)] :
    (biproductTensorPowRetract X n).i =
      biproduct.desc fun j ↦ tensorPowMap (biproduct.ι X j) (n + 1) := (rfl)

@[simp]
theorem biproductTensorPowRetract_r (n : ℕ) [HasBiproduct fun j ↦ tensorPow (X j) (n + 1)] :
    (biproductTensorPowRetract X n).r =
      biproduct.lift fun j ↦ tensorPowMap (biproduct.π X j) (n + 1) := (rfl)

end BiproductTensorPow

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  [HasFiniteBiproducts C]

/-- The class of retracts of finite biproducts of tensor powers `X^{⊗ n}`, `n ≥ 0`. -/
abbrev tensorPowRetractHull (X : C) : ObjectProperty C :=
  (ObjectProperty.ofObj (tensorPow X)).biproductRetractClosure

/-- An object is in the hull of `X` exactly when it is a retract of a biproduct of tensor powers of
`X`, indexed by some finite type. -/
theorem tensorPowRetractHull_iff (X Y : C) :
    tensorPowRetractHull X Y ↔ ∃ (ι : Type) (_ : Finite ι) (a : ι → ℕ),
      Nonempty (Retract Y (⨁ fun j ↦ tensorPow X (a j))) := by
  refine (ObjectProperty.biproductRetractClosure_iff_exists_finite _).trans
    ⟨fun ⟨ι, _, W, hW, r⟩ ↦ ?_, fun ⟨ι, _, a, r⟩ ↦
      ⟨ι, inferInstance, _, fun j ↦ ObjectProperty.ofObj_apply _ (a j), r⟩⟩
  choose a ha using fun j ↦ (ObjectProperty.ofObj_iff _ _).1 (hW j)
  obtain rfl : (fun j ↦ tensorPow X (a j)) = W := funext ha
  exact ⟨ι, inferInstance, a, r⟩

variable (X : C)

/-- The hull contains the tensor powers of `X`. -/
theorem tensorPowRetractHull_tensorPow (n : ℕ) : tensorPowRetractHull X (tensorPow X n) :=
  ObjectProperty.le_biproductRetractClosure _ _ (ObjectProperty.ofObj_apply _ n)

/-- The hull contains `X`. -/
theorem tensorPowRetractHull_self : tensorPowRetractHull X X :=
  (tensorPowRetractHull X).prop_of_iso (ρ_ X) (tensorPowRetractHull_tensorPow X 1)

instance : (tensorPowRetractHull X).ContainsUnit where
  prop_unit := tensorPowRetractHull_tensorPow X 0

variable {X}

/-- The hull is closed under finite biproducts. -/
theorem tensorPowRetractHull_biproduct {J : Type} [Finite J] {Y : J → C}
    (hY : ∀ j, tensorPowRetractHull X (Y j)) : tensorPowRetractHull X (⨁ Y) :=
  (tensorPowRetractHull X).prop_biproduct_iff.2 hY

/-- The hull of `X` is contained in every class which contains the tensor powers of `X` and is
closed under finite products and retracts. -/
theorem tensorPowRetractHull_le_of_tensorPow {P : ObjectProperty C} [P.IsStableUnderRetracts]
    [P.IsClosedUnderFiniteProducts] (h : ∀ n, P (tensorPow X n)) : tensorPowRetractHull X ≤ P :=
  ObjectProperty.biproductRetractClosure_le_iff.2 ((ObjectProperty.ofObj_le_iff _ _).2 h)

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
  toTensorLE :=
    have : ObjectProperty.TensorLE (.ofObj (tensorPow X)) (.ofObj (tensorPow X))
        (tensorPowRetractHull X) := ⟨by
      rintro _ _ ⟨m⟩ ⟨n⟩
      exact (tensorPowRetractHull X).prop_of_iso (tensorPowAddIso X m n).symm
        (tensorPowRetractHull_tensorPow X _)⟩
    ObjectProperty.tensorLE_biproductRetractClosure _ _ _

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
  obtain ⟨ι, _, a, ⟨r⟩⟩ := (tensorPowRetractHull_iff X Y).mp h
  exact (tensorPowRetractHull_iff _ _).mpr ⟨ι, inferInstance, a, ⟨(r.map F).trans
    (.ofIso (F.mapBiproduct _ ≪≫ biproduct.mapIso fun j ↦ F.mapTensorPowIso X (a j)))⟩⟩

end Functor

end TauCeti
