/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Objects of the centre centralizing the lifts of a braided category

For a monoidal category `C`, two objects of its Drinfeld centre centralize each other exactly
when their two half-braidings at one another are inverse.

For a braided category `C`, Mathlib's `CategoryTheory.Center.ofBraided C` lifts `X : C` to the
Drinfeld centre with the half-braiding `β_ X -`. The braiding of the centre between this lift and
an object `Z = (V, b)` of the centre is `β_ X V` in one direction and `b X` in the other, so their
composite is the identity exactly when `b X` is the inverse of `β_ X V`
(`CategoryTheory.Center.braidedCentralizer_ofBraided_obj_iff`). Hence `Z` centralizes every lift
`(ofBraided C).obj X` if and only if its half-braiding is the reverse braiding,
`b U = (β_ U V)⁻¹` for all `U`
(`CategoryTheory.Center.forall_braidedCentralizer_ofBraided_obj_iff`).

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Theorem XIII.4.2, for the braiding of the Drinfeld centre given by its half-braidings.

## Main declarations

* `CategoryTheory.Center.braidedCentralizer_iff_halfBraiding`: the centralizer relation between
  any two objects of the centre is equivalent to inverse half-braidings;
* `CategoryTheory.Center.braidedCentralizer_ofBraided_obj_iff`: `Z` centralizes the lift of `X`
  if and only if its half-braiding at `X` is `(β_ X Z.1)⁻¹`;
* `CategoryTheory.Center.forall_braidedCentralizer_ofBraided_obj_iff`: `Z` centralizes every
  lift if and only if its half-braiding is the reverse braiding.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace CategoryTheory.Center

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Two objects of the centre centralize each other exactly when the half-braiding of `Z` at
`W.1` is inverse to the half-braiding of `W` at `Z.1`. -/
theorem braidedCentralizer_iff_halfBraiding (W Z : Center C) :
    braidedCentralizer W Z ↔ (Z.2.β W.1).hom = (W.2.β Z.1).inv := by
  rw [braidedCentralizer_iff, ← Iso.comp_hom_eq_id (W.2.β Z.1)]
  constructor
  · intro h
    simpa only [comp_f, id_f, braiding_hom_f', tensor_fst] using congrArg Hom.f h
  · intro h
    apply Center.ext
    simpa only [comp_f, id_f, braiding_hom_f', tensor_fst] using h

variable [BraidedCategory C]

/-- An object `Z` of the centre centralizes the lift `(ofBraided C).obj X` if and only if the
half-braiding of `Z` at `X` is the inverse of the braiding `β_ X Z.1`. -/
theorem braidedCentralizer_ofBraided_obj_iff (X : C) (Z : Center C) :
    braidedCentralizer ((ofBraided C).obj X) Z ↔ (Z.2.β X).hom = (β_ X Z.1).inv := by
  rw [ofBraided_obj, braidedCentralizer_iff_halfBraiding]
  simp only [ofBraidedObj_snd_β]
  -- The remaining object projection is definitionally `X` (see `ofBraidedObj_fst`).
  -- It occurs in the source and target of the half-braiding morphism.
  rfl

/-- An object `Z` of the centre centralizes every lift `(ofBraided C).obj X` if and only if its
half-braiding is the reverse braiding: `(Z.2.β U).hom = (β_ U Z.1).inv` for every `U`. -/
theorem forall_braidedCentralizer_ofBraided_obj_iff (Z : Center C) :
    (∀ X, braidedCentralizer ((ofBraided C).obj X) Z) ↔ ∀ U, (Z.2.β U).hom = (β_ U Z.1).inv :=
  forall_congr' fun X ↦ braidedCentralizer_ofBraided_obj_iff X Z

end CategoryTheory.Center
