/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Monoid homomorphisms from finite monoids into normed rings

Every element of a finite cancellative monoid has finite order, so a monoid homomorphism into
a normed ring with multiplicative norm takes values of norm `1`
(`IsOfFinOrder.norm_eq_one`). This file records this for homomorphisms into the ring and into
its units, as Mathlib does for additive characters (`AddChar.norm_apply`).
-/

public section

variable {G α : Type*} [LeftCancelMonoid G] [Finite G]
  [NormedRing α] [NormMulClass α] [NormOneClass α]

namespace MonoidHom

/-- A homomorphism from a finite left-cancellative monoid into a normed ring takes values of
norm `1`. -/
@[simp]
theorem norm_apply_eq_one_of_finite (φ : G →* α) (g : G) : ‖φ g‖ = 1 :=
  (φ.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one

/-- A homomorphism from a finite left-cancellative monoid into the units of a normed ring takes
values of norm `1`. -/
@[simp]
theorem norm_coe_apply_eq_one_of_finite (χ : G →* αˣ) (g : G) : ‖(χ g : α)‖ = 1 :=
  ((Units.coeHom α).comp χ).norm_apply_eq_one_of_finite g

end MonoidHom
