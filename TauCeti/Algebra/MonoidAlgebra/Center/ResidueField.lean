/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.MonoidAlgebra.Center

/-!
# Reduction of centres of monoid algebras

The maps on centres induced by a local homomorphism commute with reduction to the residue fields.
-/

public section

open IsLocalRing MonoidAlgebra
open scoped MonoidAlgebra

namespace RingHom

variable {O O' G : Type*} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
  [Monoid G] (f : O →+* O') [IsLocalHom f]

/-- Extending the coefficients of a central monoid algebra element and then reducing is the same
as reducing and then extending along the induced homomorphism of residue fields. -/
@[simp]
theorem centerMapRingHom_residue_centerMapRingHom
    (b : Subalgebra.center O O[G]) :
    centerMapRingHom G (residue O') (centerMapRingHom G f b) =
      centerMapRingHom G (ResidueField.map f) (centerMapRingHom G (residue O) b) := by
  apply Subtype.ext
  simp only [coe_centerMapRingHom]
  rw [← RingHom.comp_apply, ← mapRingHom_comp, ← RingHom.comp_apply, ← mapRingHom_comp,
    IsLocalRing.ResidueField.map_comp_residue]

end RingHom
