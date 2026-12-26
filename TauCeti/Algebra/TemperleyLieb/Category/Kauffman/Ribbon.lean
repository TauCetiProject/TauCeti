/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Kauffman.Balanced
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.SelfDualTwist

/-!
# The Temperley–Lieb category is ribbon

Let `A` be a unit of a commutative ring `R` and `δ = -(A ^ 2 + A⁻¹ ^ 2)`. The Temperley–Lieb
category `TauCeti.TLCat R δ` with the Kauffman braiding and the twist of its pivotal structure
(`Units.kauffmanBalanced`) is a ribbon category (`Units.ribbonCategory_kauffmanBalanced`): the
twist `θ` satisfies `θ_{Xᘁ} = (θ_X)ᘁ` for every object `X`. On one strand `θ` is the scalar
`-A ^ 3`, and the condition passes to tensor products
(`TauCeti.BalancedCategory.hasSelfDualTwist_tensorObj`).

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*, Definition 2.1,
  for the crossing and the value of the twist.
-/

public section

open CategoryTheory MonoidalCategory

namespace Units

open TauCeti TauCeti.TLCat TauCeti.TemperleyLieb BalancedCategory

universe u

variable {R : Type u} [CommRing R] {δ : R} (A : Rˣ) (hA : δ = jonesDelta A)

private theorem hasSelfDualTwist_of_one :
    letI := A.kauffmanBraiding hA
    letI := A.kauffmanBalanced hA
    hasSelfDualTwist (TLCat R δ) (of 1) := by
  let := A.kauffmanBraiding hA
  let := A.kauffmanBalanced hA
  rw [hasSelfDualTwist_iff, kauffmanBalanced_twist_one, rightAdjointMate_smul]
  -- The dual of `of 1` is `of 1` by definition, and the two sides name it differently, so
  -- `rightAdjointMate_id` is applied by unification.
  exact (A.kauffmanBalanced_twist_one hA).trans
    (congrArg ((-(A : R) ^ 3) • ·) (rightAdjointMate_id (X := (of 1 : TLCat R δ))).symm)

private theorem hasSelfDualTwist_of (n : ℕ) :
    letI := A.kauffmanBraiding hA
    letI := A.kauffmanBalanced hA
    hasSelfDualTwist (TLCat R δ) (of n) := by
  let := A.kauffmanBraiding hA
  let := A.kauffmanBalanced hA
  -- `of 0` is the unit object and `of (n + 1)` is `of n ⊗ of 1`, by definition.
  induction n with
  | zero => exact hasSelfDualTwist_tensorUnit
  | succ n ih => exact hasSelfDualTwist_tensorObj ih (A.hasSelfDualTwist_of_one hA)

/-- **The Temperley–Lieb category with the Kauffman braiding is a ribbon category**, for a unit `A`
with `δ = -(A ^ 2 + A⁻¹ ^ 2)` and the twist with value `-A ^ 3` on one strand. -/
theorem ribbonCategory_kauffmanBalanced :
    letI := A.kauffmanBraiding hA
    letI := A.kauffmanBalanced hA
    RibbonCategory (TLCat R δ) := by
  let := A.kauffmanBraiding hA
  let := A.kauffmanBalanced hA
  exact ribbonCategory_iff_forall_hasSelfDualTwist.mpr fun X =>
    of_as X ▸ A.hasSelfDualTwist_of hA X.as

end Units
