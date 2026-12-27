/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Square
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic

/-!
# The first decomposition of the standard representation

When `2` is invertible, the tensor square of the standard representation of the general linear
group splits into its symmetric and exterior squares. The corresponding character identity
requires no hypothesis on `2`. The coefficient ring `k : Type` is as in `TauCeti.symPowerRep`.

## Main definitions

* `TauCeti.tensorSquareRepEquiv` is the splitting for the standard representation of `GL n k`.
* `TauCeti.tensorSquareFDRepIso` bundles the splitting as an isomorphism in `FDRep`.

## Main results

* `TauCeti.char_tensorSquare_stdRep` expresses the square of the matrix trace as the sum of
  the symmetric-square and exterior-square characters.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Lecture 6.
-/

public section

open CategoryTheory
open Matrix
open scoped TensorProduct

namespace TauCeti

variable (k : Type) (n : ℕ) [CommRing k]

section Splitting

variable [Invertible (2 : k)]

/-- The tensor square of the standard representation is equivalent to the product of its
symmetric and exterior squares. -/
noncomputable abbrev tensorSquareRepEquiv : (tensorPowerRep k n 2).Equiv
      ((symPowerRep k n 2).prod (extPowerRep k n 2)) :=
  (stdRep k n).tensorSquareEquivSymmetricExterior

/-- The tensor-square decomposition bundled as an isomorphism in `FDRep`. The product
representation is the direct sum of the symmetric and exterior squares. -/
noncomputable def tensorSquareFDRepIso :
    tensorPowerFDRep k n 2 ≅
      FDRep.of ((symPowerRep k n 2).prod (extPowerRep k n 2)) :=
  Action.mkIso
    (tensorSquareRepEquiv k n).toLinearEquiv.toFGModuleCatIso
    fun g ↦ by
      apply FGModuleCat.hom_ext
      exact (tensorSquareRepEquiv k n).isIntertwining' g

/-- The forward map of the bundled tensor-square decomposition is the natural representation
equivalence. -/
@[simp]
theorem tensorSquareFDRepIso_hom_hom : (tensorSquareFDRepIso k n).hom.hom =
      ConcreteCategory.ofHom (tensorSquareRepEquiv k n).toLinearMap :=
  by
    rw [tensorSquareFDRepIso]
    rfl

/-- The inverse map of the bundled tensor-square decomposition is the inverse natural
representation equivalence. -/
@[simp]
theorem tensorSquareFDRepIso_inv_hom : (tensorSquareFDRepIso k n).inv.hom =
      ConcreteCategory.ofHom (tensorSquareRepEquiv k n).symm.toLinearMap :=
  by
    rw [tensorSquareFDRepIso]
    rfl

end Splitting

/-- The square of the standard character is the sum of the symmetric-square and exterior-square
characters, even when the decomposition does not split. -/
theorem char_tensorSquare_stdRep (g : GL (Fin n) k) :
    Matrix.trace (g : Matrix (Fin n) (Fin n) k) ^ 2 =
      (symPowerRep k n 2).character g + (extPowerRep k n 2).character g := by
  rw [← char_stdRep]
  exact Representation.char_tensorSquare (stdRep k n) g

end TauCeti
