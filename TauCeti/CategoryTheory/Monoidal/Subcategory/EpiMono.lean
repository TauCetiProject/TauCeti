/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tensor products, epimorphisms and monomorphisms in full monoidal subcategories

Let `P` be a property of objects of a monoidal category `C` that contains the unit and is closed
under tensor products, so that the full subcategory of `P` is monoidal. If tensoring with `V`
preserves epimorphisms in `C`, and the inclusion of the full subcategory preserves epimorphisms,
then tensoring with `V` preserves epimorphisms in the full subcategory. The same holds for
monomorphisms, and for tensoring on either side.

The inclusion preserves epimorphisms and monomorphisms for instance if `C` is abelian and `P` is
closed under kernels and cokernels, by
`ObjectProperty.preservesEpimorphisms_ι_of_isNormalMonoCategory` and
`ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory`.

## Main results

The results are in the namespace `CategoryTheory.ObjectProperty`.

* `preservesEpimorphisms_tensorLeft`, `preservesEpimorphisms_tensorRight`: tensoring with an object
  of the full subcategory preserves epimorphisms.
* `preservesMonomorphisms_tensorLeft`, `preservesMonomorphisms_tensorRight`: it preserves
  monomorphisms.
-/

public section

namespace CategoryTheory.ObjectProperty

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]
  (V : P.FullSubcategory)

-- In the proofs, the inclusion of the full subcategory maps `V ◁ f` to `V.obj ◁ f.hom` by
-- definition, and it reflects epimorphisms and monomorphisms because it is faithful.
/-- Tensoring on the left with an object of a full monoidal subcategory preserves epimorphisms if it
does so in the ambient category and the inclusion preserves epimorphisms. -/
instance preservesEpimorphisms_tensorLeft [P.ι.PreservesEpimorphisms]
    [(tensorLeft V.obj).PreservesEpimorphisms] : (tensorLeft V).PreservesEpimorphisms where
  preserves f _ :=
    P.ι.epi_of_epi_map (inferInstanceAs (Epi ((tensorLeft V.obj).map (P.ι.map f))))

/-- Tensoring on the left with an object of a full monoidal subcategory preserves monomorphisms if
it does so in the ambient category and the inclusion preserves monomorphisms. -/
instance preservesMonomorphisms_tensorLeft [P.ι.PreservesMonomorphisms]
    [(tensorLeft V.obj).PreservesMonomorphisms] : (tensorLeft V).PreservesMonomorphisms where
  preserves f _ :=
    P.ι.mono_of_mono_map (inferInstanceAs (Mono ((tensorLeft V.obj).map (P.ι.map f))))

/-- Tensoring on the right with an object of a full monoidal subcategory preserves epimorphisms if
it does so in the ambient category and the inclusion preserves epimorphisms. -/
instance preservesEpimorphisms_tensorRight [P.ι.PreservesEpimorphisms]
    [(tensorRight V.obj).PreservesEpimorphisms] : (tensorRight V).PreservesEpimorphisms where
  preserves f _ :=
    P.ι.epi_of_epi_map (inferInstanceAs (Epi ((tensorRight V.obj).map (P.ι.map f))))

/-- Tensoring on the right with an object of a full monoidal subcategory preserves monomorphisms if
it does so in the ambient category and the inclusion preserves monomorphisms. -/
instance preservesMonomorphisms_tensorRight [P.ι.PreservesMonomorphisms]
    [(tensorRight V.obj).PreservesMonomorphisms] : (tensorRight V).PreservesMonomorphisms where
  preserves f _ :=
    P.ι.mono_of_mono_map (inferInstanceAs (Mono ((tensorRight V.obj).map (P.ι.map f))))

end CategoryTheory.ObjectProperty
