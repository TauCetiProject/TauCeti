/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Generation of a tensor category by tensor products, sums and subquotients

Let `S` be a property of objects of a monoidal category `C` with binary biproducts. Its closure
`CategoryTheory.ObjectProperty.tensorSubquotientClosure S` is the smallest property that contains
`S` and the unit object and is closed under tensor products, binary biproducts, subobjects and
quotients. For an abelian tensor category, `S.tensorSubquotientClosure = ⊤` says that the objects
in `S` generate `C` as an abelian tensor category. No duals are used, unlike in
`TauCeti.IsTensorGenerator`, so the notion applies to categories not yet known to be rigid.

## Main declarations

* `CategoryTheory.ObjectProperty.tensorSubquotientClosure`: the closure.
* `CategoryTheory.ObjectProperty.tensorSubquotientClosure_le_iff`: it is the smallest property with
  the closure properties above.
* `CategoryTheory.ObjectProperty.isMonoidal_inverseImage`: monoidal properties pull back along
  strong monoidal functors.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse image of a monoidal property along a strong monoidal functor is monoidal. -/
instance isMonoidal_inverseImage {D : Type*} [Category* D] [MonoidalCategory D]
    (P : ObjectProperty D) [P.IsMonoidal] [P.IsClosedUnderIsomorphisms] (F : C ⥤ D) [F.Monoidal] :
    (P.inverseImage F).IsMonoidal where
  prop_unit := P.prop_of_iso (Functor.Monoidal.εIso F) P.prop_unit
  prop_tensor X Y hX hY := P.prop_of_iso (Functor.Monoidal.μIso F X Y) (prop_tensor hX hY)

variable [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- The objects obtained from those satisfying `S` and the unit object by tensor products, binary
biproducts, subobjects and quotients. -/
inductive tensorSubquotientClosure (S : ObjectProperty C) : ObjectProperty C
  | of_prop {X : C} (hX : S X) : tensorSubquotientClosure S X
  | unit : tensorSubquotientClosure S (𝟙_ C)
  | tensor {X Y : C} (hX : tensorSubquotientClosure S X) (hY : tensorSubquotientClosure S Y) :
      tensorSubquotientClosure S (X ⊗ Y)
  | biprod {X Y : C} (hX : tensorSubquotientClosure S X) (hY : tensorSubquotientClosure S Y) :
      tensorSubquotientClosure S (X ⊞ Y)
  | of_mono {X Y : C} (i : X ⟶ Y) [Mono i] (hY : tensorSubquotientClosure S Y) :
      tensorSubquotientClosure S X
  | of_epi {X Y : C} (p : X ⟶ Y) [Epi p] (hX : tensorSubquotientClosure S X) :
      tensorSubquotientClosure S Y

variable (S : ObjectProperty C)

/-- A property is contained in its closure. -/
theorem le_tensorSubquotientClosure : S ≤ S.tensorSubquotientClosure :=
  fun _ ↦ .of_prop

instance : S.tensorSubquotientClosure.IsClosedUnderSubobjects where
  prop_of_mono i _ := .of_mono i

instance : S.tensorSubquotientClosure.IsClosedUnderQuotients where
  prop_of_epi p _ := .of_epi p

instance : S.tensorSubquotientClosure.IsMonoidal where
  prop_unit := .unit
  prop_tensor _ _ := .tensor

instance : S.tensorSubquotientClosure.IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ↦ .biprod

variable {S}

/-- The closure of `S` is contained in `P` exactly when `S` is, for every property `P` that contains
the unit object and is closed under tensor products, sums, subobjects and quotients. -/
theorem tensorSubquotientClosure_le_iff {P : ObjectProperty C} [P.IsMonoidal]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] :
    S.tensorSubquotientClosure ≤ P ↔ S ≤ P := by
  refine ⟨S.le_tensorSubquotientClosure.trans, fun h X hX ↦ ?_⟩
  induction hX with
  | of_prop hX => exact h _ hX
  | unit => exact P.prop_unit
  | tensor _ _ hX hY => exact prop_tensor hX hY
  | biprod _ _ hX hY => exact P.prop_biprod_of_isClosedUnderBinaryProducts hX hY
  | of_mono i _ hY => exact P.prop_of_mono i hY
  | of_epi p _ hX => exact P.prop_of_epi p hX

/-- The closure is monotone. -/
@[gcongr]
theorem tensorSubquotientClosure_mono {T : ObjectProperty C} (h : S ≤ T) :
    S.tensorSubquotientClosure ≤ T.tensorSubquotientClosure :=
  tensorSubquotientClosure_le_iff.2 (h.trans T.le_tensorSubquotientClosure)

end CategoryTheory.ObjectProperty
