/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Tensor powers in the monoidal opposite

The tensor powers of an object `X` of a monoidal category `C` agree with those of `mop X` in the
monoidal opposite `Cᴹᵒᵖ`, up to the bracketing. So statements on tensor powers which involve right
duals have counterparts for left duals.

## Main declarations

* `TauCeti.tensorPowMopIso`: the isomorphism of `(mop X)^{⊗n}` with `mop (X^{⊗n})`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]

-- The recursive step typechecks because `mop X ⊗ mop Y` unfolds to `mop (Y ⊗ X)`.
/-- The `n`-th tensor power of `mop X` in the monoidal opposite is the `n`-th tensor power of `X`.
In the recursive step the new factor `X` stands on the right in `C`, and is moved to the left by
`TauCeti.tensorPowSuccIso`. -/
def tensorPowMopIso (X : C) : (n : ℕ) → (tensorPow (mop X) n ≅ mop (tensorPow X n))
  | 0 => Iso.refl (𝟙_ Cᴹᵒᵖ)
  | n + 1 => whiskerLeftIso (mop X) (tensorPowMopIso X n) ≪≫ (tensorPowSuccIso X n).mop

/-- The comparison for the zeroth power is the identity of the unit. -/
@[simp]
theorem tensorPowMopIso_zero (X : C) : tensorPowMopIso X 0 = Iso.refl (𝟙_ Cᴹᵒᵖ) := (rfl)

/-- Recursive step of `TauCeti.tensorPowMopIso`. -/
theorem tensorPowMopIso_succ (X : C) (n : ℕ) :
    tensorPowMopIso X (n + 1) =
      whiskerLeftIso (mop X) (tensorPowMopIso X n) ≪≫ (tensorPowSuccIso X n).mop := (rfl)

end TauCeti
