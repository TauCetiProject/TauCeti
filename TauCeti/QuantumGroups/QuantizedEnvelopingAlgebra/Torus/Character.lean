/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.LaurentEval
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# The characters of the torus attached to weights

For a unit `u` of a commutative semiring `K`, a weight `μ ∈ X` gives the character
`e_y ↦ u^⟨μ, y⟩` of the group algebra `K[Y]`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.torusCharacter D u μ`: the character.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [CommSemiring K]
  (D : CartanDatum ι X Y)

/-- The character `K[Y] → K`, `e_y ↦ u^⟨μ, y⟩`. -/
noncomputable def torusCharacter (u : Kˣ) (μ : X) : AddMonoidAlgebra K Y →ₐ[K] K :=
  AddMonoidAlgebra.lift K K Y
    ((Units.coeHom K).comp ((zpowersHom Kˣ u).comp
      (D.pairing μ).toAddMonoidHom.toMultiplicative))

@[simp]
theorem torusCharacter_single (u : Kˣ) (μ : X) (y : Y) (a : K) :
    torusCharacter D u μ (AddMonoidAlgebra.single y a) = a * ↑(u ^ D.pairing μ y) := by
  simp [torusCharacter]

/-- On the subalgebra of one cocharacter `y`, the character is evaluation at `u^⟨μ, y⟩`. -/
@[simp]
theorem torusCharacter_groupAlgebraEval (u : Kˣ) (μ : X) (y : Y) (p : K[T;T⁻¹]) :
    torusCharacter D u μ (groupAlgebraEval K y p) = laurentEval (u ^ D.pairing μ y) p := by
  rw [← AlgHom.comp_apply, comp_laurentEval]
  congr 2
  exact Units.ext (by simp)

end TauCeti.QuantizedEnvelopingAlgebra
