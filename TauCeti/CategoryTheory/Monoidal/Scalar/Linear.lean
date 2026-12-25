/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Linear
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center

/-!
# Linearity over the central ring

A preadditive monoidal category whose left tensoring is additive is linear over its central ring
`End (𝟙_ C)`: a scalar `r` multiplies a morphism by precomposing with the left action of `r` on
the source. This is `TauCeti.linearEndTensorUnit`. It is not an instance, since the action on the
right gives a second structure when the two actions differ.

In a braided preadditive monoidal category the two actions agree, and the tensor product is
linear over the central ring in both variables
(`TauCeti.monoidalLinear_endTensorUnit`).

## References

* Paul Balmer, *Spectra, spectra, spectra - tensor triangular spectra versus Zariski
  spectra of endomorphism rings*, Algebraic & Geometric Topology 10 (2010), §2.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

namespace TauCeti

/-- The linear structure of a preadditive monoidal category over its central ring, through the
left action of scalars. -/
@[implicit_reducible]
def linearEndTensorUnit [(tensoringLeft C).Additive] : Linear (End (𝟙_ C)) C :=
  Linear.ofRingMorphism (scalarLeftRingHom C)

end TauCeti

namespace CategoryTheory.End

open TauCeti

variable {C}

/-- A scalar multiplies a morphism by precomposing with its left action on the source. -/
theorem linearEndTensorUnit_smul [(tensoringLeft C).Additive] (r : End (𝟙_ C)) {X Y : C}
    (f : X ⟶ Y) :
    letI := linearEndTensorUnit C
    r • f = (scalarLeftRingHom C r).app X ≫ f :=
  (rfl)

end CategoryTheory.End

namespace TauCeti

/-- In a braided preadditive monoidal category, the tensor product is linear over the central
ring in both variables. -/
theorem monoidalLinear_endTensorUnit [MonoidalPreadditive C] [BraidedCategory C] :
    letI := linearEndTensorUnit C
    MonoidalLinear (End (𝟙_ C)) C := by
  let := linearEndTensorUnit C
  refine ⟨fun X Y Z r f ↦ ?_, fun r Y Z f X ↦ ?_⟩
  · rw [End.linearEndTensorUnit_smul, End.linearEndTensorUnit_smul,
      MonoidalCategory.whiskerLeft_comp, scalarLeftRingHom_eq_scalarRightRingHom,
      End.scalarRightRingHom_app_tensor]
  · rw [End.linearEndTensorUnit_smul, End.linearEndTensorUnit_smul, comp_whiskerRight,
      End.scalarLeftRingHom_app_tensor]

end TauCeti

end
