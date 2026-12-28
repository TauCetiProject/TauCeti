/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# External tensor products of line bundles

For line bundles `L` on `A` and `M` on `B` over a common base, this file defines their
external tensor product on the fibre product as the tensor of the two projection pullbacks.
Its line-bundle class is the product of the two pulled back classes.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonoidalCategory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {A B : Over S}
  (L : InvertibleSheaf A.left) (M : InvertibleSheaf B.left)

/-- The tensor product of the two projection pullbacks on the product over the common base. -/
def InvertibleSheaf.externalTensorProduct : InvertibleSheaf (A ⊗ B).left :=
  tensorProduct ((pullback (fst A B).left).obj L) ((pullback (snd A B).left).obj M)

/-- The external tensor product is the tensor of the two projection pullbacks. -/
theorem InvertibleSheaf.externalTensorProduct_def :
    L.externalTensorProduct M =
      tensorProduct ((pullback (fst A B).left).obj L) ((pullback (snd A B).left).obj M) := (rfl)

/-- The external tensor product has class the product of the two projection pullbacks. -/
@[simp]
theorem LineBundleClass.mk_externalTensorProduct :
    mk (L.externalTensorProduct M) = pullback (fst A B).left (mk L) *
      pullback (snd A B).left (mk M) := by
  rw [InvertibleSheaf.externalTensorProduct_def, mk_tensorProduct, pullback_mk, pullback_mk]

end TauCeti.AlgebraicGeometry
