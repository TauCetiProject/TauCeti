/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Extension
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient

/-!
# Extending isometries of the orthogonal complement of a projected cycle

Write `E` for the isotropic quotient and `R` for the orthogonal complement of the
projected components. If `E` is unimodular, an isometry of `R` extends to `E` fixing
the saturation of the projected cycle pointwise exactly when its action on the
discriminant group is trivial. The extension is unique.
-/

public section

namespace TauCeti.IntegralLattice.SquareZeroCycle

open TauCeti.IntegralLattice.Isometry Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)
local notation "E" => L.isotropicQuotient C.nullClass
local notation "R" => C.isotropicQuotientOrthogonal

/-- Extension fixing the saturation of the projected cycle is equivalent to trivial action
on the discriminant group of the orthogonal complement when the quotient is unimodular. -/
theorem existsUnique_extension_fixing_isotropicQuotientSaturation_iff
    (hE : (E).IsUnimodular) (g : Isometry ((E).restrict R) ((E).restrict R)) :
    (∃! u : Isometry E E,
      (∀ x, u ((E).restrictMap R x) = (E).restrictMap R (g x)) ∧
        ∀ y ∈ C.isotropicQuotientSaturation, u.carrierEquiv y = y) ↔
      g ∈ discriminantKernel ((E).restrict R) := by
  rw [C.isotropicQuotientSaturation_eq_orthogonal_isotropicQuotientOrthogonal]
  exact C.isPrimitiveEmbedding_isotropicQuotientOrthogonal.existsUnique_extension_restrictMap_iff
    hE g

end TauCeti.IntegralLattice.SquareZeroCycle
