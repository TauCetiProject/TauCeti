/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Pseudocharacter
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.RingTheory.PiTensorProduct.Equiv

/-!
# The word algebra of an infinite cyclic group for the multiplicative group

For the free group on one letter and the multiplicative group `𝔾ₘ`, the universal relations of
excursion operators give the ring of Laurent polynomials: the variable `T` is the class of the
coordinate of `𝔾ₘ` at the letter, and there are no more relations.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti.Examples

open _root_.TauCeti.HopfAlgebra _root_.TauCeti.HopfAlgebra.Pseudocharacter

variable (k : Type*) [CommRing k]

/-- The word algebra of the free group on one letter for `𝔾ₘ` is the ring of Laurent polynomials. -/
def wordAlgebraMultiplicativeGroupEquiv :
    WordAlgebra k k[T;T⁻¹] (FreeGroup (Fin 1)) ≃ₐ[k] k[T;T⁻¹] :=
  (wordAlgebraFreeGroupEquiv k k[T;T⁻¹] 1).trans <|
    (Subalgebra.equivOfEq _ _ <|
      (BialgHom.id k k[T;T⁻¹]).tupleInvariantsAlong_eq_top (Fin 1)).trans <|
      Subalgebra.topEquiv.trans (PiTensorProduct.subsingletonAlgEquiv 0 fun _ ↦ k[T;T⁻¹])

/-- A Laurent polynomial `f` is the class at the letter of the function `f` on `𝔾ₘ`. -/
theorem wordAlgebraMultiplicativeGroupEquiv_universal (f : k[T;T⁻¹]) :
    wordAlgebraMultiplicativeGroupEquiv k ((universal k k[T;T⁻¹] (FreeGroup (Fin 1))).toAlgHom 1
      ⟨PiTensorProduct.singleAlgHom 0 f, by simp⟩ FreeGroup.of) = f := by
  simp only [wordAlgebraMultiplicativeGroupEquiv, AlgEquiv.trans_apply,
    wordAlgebraFreeGroupEquiv_universal, substituteInvariants_of, AlgHom.id_apply,
    Subalgebra.equivOfEq_apply, Subalgebra.topEquiv_apply]
  exact PiTensorProduct.subsingletonAlgEquiv_singleAlgHom 0 (fun _ ↦ k[T;T⁻¹]) f

end TauCeti.Examples
