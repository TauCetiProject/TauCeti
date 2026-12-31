/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import TauCeti.CategoryTheory.Monoidal.Braided.Shift
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfAdditive

/-!
# Tensor triangulated categories

A *tensor triangulated category* is a triangulated category with a symmetric monoidal structure
whose tensor product is exact in each variable and compatible with the shift. The tensor product
commutes with the shift by isomorphisms `X⟦m⟧ ⊗ Y ≅ (X ⊗ Y)⟦m⟧` and `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧`. These
are data, given by Mathlib's `Functor.CommShift₂Int`, which includes the sign `(-1) ^ (m * n)` for
the interchange of the two shifts. The class `CategoryTheory.IsTensorTriangulated` asks that they
make the functors `X ⊗ -` triangulated, and that they are compatible with the associator and the
symmetry.

By symmetry the functors `- ⊗ Y` are then triangulated too, and the tensor product is additive. The
compatibility with the unitors also follows, in
`CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_rightUnitor` and
`CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_leftUnitor`. The symmetry of `(𝟙_ C)⟦1⟧`
with itself is `-1`, by
`CategoryTheory.MonoidalCategory.selfBraidingScalar_shift_one_tensorUnit`.

## Main declarations

* `CategoryTheory.IsTensorTriangulated`: tensor triangulated categories;
* `CategoryTheory.IsTensorTriangulated.isTriangulated_tensorRight`: the functors `- ⊗ Y` are
  triangulated;
* `CategoryTheory.IsTensorTriangulated.monoidalPreadditive`: the tensor product is additive in each
  variable.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*, J. Reine Angew.
  Math. 588 (2005), Definition 1.1.
* M. Hovey, J. H. Palmieri, N. P. Strickland, *Axiomatic stable homotopy theory*, Mem. Amer. Math.
  Soc. 610 (1997), Appendix A.
-/

public section

namespace CategoryTheory

open Limits MonoidalCategory

variable (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [SymmetricCategory C] [(curriedTensor C).CommShift₂Int]

/-- A *tensor triangulated category* is a triangulated category with a symmetric monoidal structure
such that tensoring with a fixed object is a triangulated functor, and such that the isomorphisms
which move shifts out of a tensor product are compatible with the associator and the symmetry. -/
class IsTensorTriangulated : Prop extends
    IsTriangulated C, BraidedCategory.IsCompatibleWithShift C ℤ where
  /-- Tensoring on the left with a fixed object is a triangulated functor. -/
  isTriangulated_tensorLeft (X : C) : (tensorLeft X).IsTriangulated

namespace IsTensorTriangulated

attribute [instance] isTriangulated_tensorLeft

variable [IsTensorTriangulated C]

variable {C} in
/-- In a tensor triangulated category, tensoring on the right with a fixed object is a triangulated
functor. -/
instance isTriangulated_tensorRight (Y : C) : (tensorRight Y).IsTriangulated :=
  Functor.isTriangulated_of_iso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- The tensor product of a tensor triangulated category is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive C :=
  TauCeti.monoidalPreadditive_of_braided C

end IsTensorTriangulated

end CategoryTheory
