/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Exact coproducts indexed by finite powers

In an abelian category, exactness of the coproducts indexed by a type `ι` gives exactness of
the coproducts indexed by `κ → ι` for every finite nonempty type `κ`
(`CategoryTheory.Limits.hasExactColimitsOfShape_discrete_pi`). For finite `ι` these are finite
coproducts, which are exact in any abelian category; for infinite `ι` the type `κ → ι` has the
cardinality of `ι`. Coproducts indexed by the tuples of a Čech nerve are of this form.
-/

public section

namespace CategoryTheory.Limits

variable (C : Type*) [Category* C] [Abelian C]

/-- In an abelian category, exactness of the coproducts indexed by `ι` gives exactness of the
coproducts indexed by `κ → ι` for a finite nonempty type `κ`. -/
theorem hasExactColimitsOfShape_discrete_pi {ι : Type*} (κ : Type*) [Finite κ] [Nonempty κ]
    [HasColimitsOfShape (Discrete ι) C] [HasExactColimitsOfShape (Discrete ι) C]
    [HasColimitsOfShape (Discrete (κ → ι)) C] :
    HasExactColimitsOfShape (Discrete (κ → ι)) C := by
  rcases finite_or_infinite ι with hι | hι
  · have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    infer_instance
  · have := Fintype.ofFinite κ
    have hcard : Cardinal.mk (κ → ι) = Cardinal.lift (Cardinal.mk ι) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_fintype κ, Cardinal.lift_natCast]
      exact Cardinal.power_nat_eq (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk ι))
        Fintype.card_pos
    let e : (κ → ι) ≃ ι := (Cardinal.lift_mk_eq'.mp (by rw [hcard, Cardinal.lift_lift])).some
    exact HasExactColimitsOfShape.of_domain_equivalence C (Discrete.equivalence e.symm)

end CategoryTheory.Limits
