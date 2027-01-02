/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
public import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Semisimple.ObjectProperty

public import TauCeti.CategoryTheory.Simple.Classes
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Simple constituents of tensor products

A simple constituent of a semisimple object `Y` is a simple object with a nonzero morphism to `Y`.
In a monoidal category which is preadditive, this file relates the simple constituents of a tensor
product `X ⊗ Y` to those of a semisimple factor. The results on whiskering need kernels, for Schur's
lemma, and those extracting a constituent need the tensor product to be additive in each variable.
The result on functors needs only zero morphisms, and no object is assumed to be semisimple there.

If all tensor powers of `X` are semisimple, the simple retracts of finite biproducts of these
powers are their simple constituents.

## Main results

* `TauCeti.SimpleClasses.exists_map_hom_ne_zero`: a faithful monoidal functor which sends simple
  objects to simple objects preserves the simple constituents of tensor products of simple objects.
* `TauCeti.comp_whiskerRight_ne_zero` and `TauCeti.comp_whiskerLeft_ne_zero`: if the category has
  kernels (`[HasKernels C]`), a nonzero morphism into `X ⊗ Y` stays nonzero after whiskering a
  nonzero morphism from a simple factor to a semisimple object onto it.
* `TauCeti.exists_simple_of_nonzero_to_tensor_left` and
  `TauCeti.exists_simple_of_nonzero_to_tensor_right`: if the tensor product is additive in each
  variable (`[MonoidalPreadditive C]`), a nonzero morphism into `X ⊗ Y` gives a nonzero morphism
  into `W ⊗ Y` (resp. `X ⊗ W`) for a simple constituent `W` of the semisimple factor `X`
  (resp. `Y`).
* `TauCeti.tensorPowRetractHull_iff_of_simple`: if the category has kernels and finite biproducts,
  and the tensor powers of `X` are semisimple, a simple object is in the hull of `X` exactly when it
  has a nonzero morphism to some tensor power.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u v' u'

section Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [MonoidalCategory D]

/-- A faithful monoidal functor which sends simple objects to simple objects preserves the simple
constituents of tensor products of simple objects: a nonzero morphism `U ⟶ S ⊗ T` gives one between
the images of the classes. -/
theorem SimpleClasses.exists_map_hom_ne_zero (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) {S T U : SimpleClasses C}
    {f : U.repr ⟶ S.repr ⊗ T.repr} (hf : f ≠ 0) :
    ∃ g : (U.map F hF).repr ⟶ (S.map F hF).repr ⊗ (T.map F hF).repr, g ≠ 0 :=
  let j := (Functor.Monoidal.μIso F _ _).symm ≪≫
    ((S.mapReprIso F hF).symm ⊗ᵢ (T.mapReprIso F hF).symm)
  ⟨(U.mapReprIso F hF).hom ≫ F.map f ≫ j.hom, fun h ↦ hf <| F.eq_zero_of_map_eq_zero <|
    zero_of_comp_mono j.hom (zero_of_epi_comp _ h)⟩

end Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

section Kernels

variable [HasKernels C]

/-- A nonzero morphism into `X ⊗ Y`, with `X` simple, stays nonzero after whiskering a nonzero
morphism from `X` to a semisimple object onto it. -/
theorem comp_whiskerRight_ne_zero {U X X' Y : C} [Simple X] (hX' : IsSemisimpleObject X')
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) {g : X ⟶ X'} (hg : g ≠ 0) : f ≫ g ▷ Y ≠ 0 := fun h ↦ by
  have := isSplitMono_of_nonzero_from_simple hX' hg
  exact hf (by simpa [← comp_whiskerRight] using h =≫ retraction g ▷ Y)

/-- A nonzero morphism into `X ⊗ Y`, with `Y` simple, stays nonzero after whiskering a nonzero
morphism from `Y` to a semisimple object onto it. -/
theorem comp_whiskerLeft_ne_zero {U X Y Y' : C} [Simple Y] (hY' : IsSemisimpleObject Y')
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) {g : Y ⟶ Y'} (hg : g ≠ 0) : f ≫ X ◁ g ≠ 0 := fun h ↦ by
  have := isSplitMono_of_nonzero_from_simple hY' hg
  exact hf (by simpa [← whiskerLeft_comp] using h =≫ X ◁ retraction g)

/-- **Simple objects of the hull.** In a monoidal preadditive category with kernels and finite
biproducts, suppose that all tensor powers `X^{⊗ n}`, `n ≥ 0`, are semisimple. A simple object is in
the hull of `X` if and only if it has a nonzero morphism to one of them. The tensor product need not
be additive. -/
theorem tensorPowRetractHull_iff_of_simple [HasFiniteBiproducts C] {X S : C} [Simple S]
    (hX : ∀ n, IsSemisimpleObject (tensorPow X n)) :
    tensorPowRetractHull X S ↔ ∃ (n : ℕ) (f : S ⟶ tensorPow X n), f ≠ 0 := by
  refine (ObjectProperty.biproductRetractClosure_iff_of_simple
    ((ObjectProperty.ofObj_le_iff _ _).2 hX)).trans ⟨?_, fun ⟨n, f, hf⟩ ↦
      ⟨_, ObjectProperty.ofObj_apply _ n, f, hf⟩⟩
  rintro ⟨_, ⟨n⟩, f, hf⟩
  exact ⟨n, f, hf⟩

end Kernels

variable [MonoidalPreadditive C]

/-- A nonzero morphism into `X ⊗ Y`, with `X` semisimple, gives a nonzero morphism into `W ⊗ Y`
for some simple constituent `W` of `X`: a summand of a decomposition of `X` into simple objects. -/
theorem exists_simple_of_nonzero_to_tensor_left {U X Y : C} (hX : IsSemisimpleObject X)
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ W ⊗ Y) (j : W ⟶ X), g ≠ 0 ∧ j ≠ 0 :=
  (tensorRight Y).exists_simple_of_nonzero_to_obj hX hf

/-- A nonzero morphism into `X ⊗ Y`, with `Y` semisimple, gives a nonzero morphism into `X ⊗ W`
for some simple constituent `W` of `Y`: a summand of a decomposition of `Y` into simple objects. -/
theorem exists_simple_of_nonzero_to_tensor_right {U X Y : C} (hY : IsSemisimpleObject Y)
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ X ⊗ W) (j : W ⟶ Y), g ≠ 0 ∧ j ≠ 0 :=
  (tensorLeft X).exists_simple_of_nonzero_to_obj hY hf

end TauCeti
