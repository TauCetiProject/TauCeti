/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.CategoryTheory.Shift.Conjugate

/-!
# Shifts of homotopies and shifted conjugates

The components of the shift of a homotopy between cochain maps (`Homotopy.shift`) are given by
`Homotopy.shift_hom`.

For cochain complexes, the shifted conjugate `CategoryTheory.Iso.shiftedConjugate D₁ D₀ r` of a
cochain map `r` by isomorphisms `D₁ : Y₁ ≅ X₁⟦d₁⟧` and `D₀ : Y₀ ≅ X₀⟦d₀⟧` depends on `r` only up
to chain homotopy: `Homotopy.shiftedConjugate` carries a homotopy between `r` and `r'` to one
between their shifted conjugates, through the shift of homotopies (`Homotopy.shift`) composed
on both sides (`Homotopy.compLeftRightOfEq`). In
particular, homotopic cochain maps have shifted conjugates inducing the same maps on homology.
-/

public section

open CategoryTheory

namespace Homotopy

variable {C : Type*} [Category C] [Preadditive C]

/-- The shift by `n` of a homotopy between cochain maps has the components of the homotopy, with the
sign `(-1)^n`. -/
@[simp]
lemma shift_hom {K L : CochainComplex C ℤ} {φ₁ φ₂ : K ⟶ L} (h : Homotopy φ₁ φ₂) (n p q : ℤ) :
    (h.shift n).hom p q = n.negOnePow • h.hom (p + n) (q + n) :=
  (rfl)

/-- A homotopy between cochain maps `r` and `r'` gives a homotopy between their shifted
conjugates (`CategoryTheory.Iso.shiftedConjugate`) by `D₁ : Y₁ ≅ X₁⟦d₁⟧` and
`D₀ : Y₀ ≅ X₀⟦d₀⟧`: the shift of the homotopy by `d₁`, composed on both sides. -/
def shiftedConjugate {d₀ d₁ : ℤ} {Y₁ X₁ Y₀ X₀ : CochainComplex C ℤ} (D₁ : Y₁ ≅ X₁⟦d₁⟧)
    (D₀ : Y₀ ≅ X₀⟦d₀⟧) {r r' : X₁ ⟶ X₀} (h : Homotopy r r') :
    Homotopy (D₁.shiftedConjugate D₀ r) (D₁.shiftedConjugate D₀ r') :=
  (h.shift d₁).compLeftRightOfEq D₁.hom _ (D₁.shiftedConjugate_def D₀ r)
    (D₁.shiftedConjugate_def D₀ r')

end Homotopy
