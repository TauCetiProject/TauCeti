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

In an abelian category, coproducts indexed by a type `ι` give coproducts indexed by `κ → ι` for
every finite nonempty type `κ` (`CategoryTheory.Limits.hasColimitsOfShape_discrete_pi`), and
exactness of the former gives exactness of the latter
(`CategoryTheory.Limits.hasExactColimitsOfShape_discrete_pi`). For finite `ι` these are finite
coproducts, which exist and are exact in any abelian category; for infinite `ι` the type `κ → ι`
has the cardinality of `ι`. Coproducts indexed by the tuples of a Čech nerve are of this form.
-/

public section

namespace CategoryTheory.Limits

/-- A finite nonempty power of an infinite type is equivalent to the type. -/
private lemma nonempty_pi_equiv_of_infinite (ι κ : Type*) [Infinite ι] [Finite κ] [Nonempty κ] :
    Nonempty ((κ → ι) ≃ ι) := by
  have := Fintype.ofFinite κ
  have hcard : Cardinal.mk (κ → ι) = Cardinal.lift (Cardinal.mk ι) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_fintype κ, Cardinal.lift_natCast]
    exact Cardinal.power_nat_eq (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk ι))
      Fintype.card_pos
  exact Cardinal.lift_mk_eq'.mp (by rw [hcard, Cardinal.lift_lift])

variable (C : Type*) [Category* C] [Abelian C]

/-- In an abelian category, coproducts indexed by `ι` give coproducts indexed by `κ → ι` for a
finite nonempty type `κ`. -/
theorem hasColimitsOfShape_discrete_pi {ι : Type*} (κ : Type*) [Finite κ] [Nonempty κ]
    [HasColimitsOfShape (Discrete ι) C] : HasColimitsOfShape (Discrete (κ → ι)) C := by
  rcases finite_or_infinite ι with hι | hι
  · have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    infer_instance
  · exact hasColimitsOfShape_of_equivalence
      (Discrete.equivalence (nonempty_pi_equiv_of_infinite ι κ).some.symm)

/-- In an abelian category, exactness of the coproducts indexed by `ι` gives exactness of the
coproducts indexed by `κ → ι` for a finite nonempty type `κ`. -/
theorem hasExactColimitsOfShape_discrete_pi {ι : Type*} (κ : Type*) [Finite κ] [Nonempty κ]
    [HasColimitsOfShape (Discrete ι) C] [HasExactColimitsOfShape (Discrete ι) C] :
    haveI := hasColimitsOfShape_discrete_pi C (ι := ι) κ
    HasExactColimitsOfShape (Discrete (κ → ι)) C := by
  rcases finite_or_infinite ι with hι | hι
  · have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    infer_instance
  · exact HasExactColimitsOfShape.of_domain_equivalence C
      (Discrete.equivalence (nonempty_pi_equiv_of_infinite ι κ).some.symm)

end CategoryTheory.Limits
