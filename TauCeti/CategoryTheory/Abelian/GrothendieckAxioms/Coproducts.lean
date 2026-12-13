/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Exact coproducts indexed by finite powers

In a category with finite coproducts, coproducts indexed by a type `ι` give coproducts indexed
by `κ → ι` for every finite nonempty type `κ`
(`CategoryTheory.Limits.hasColimitsOfShape_discrete_pi`).
In a category with zero morphisms and finite biproducts (for instance an abelian category),
exactness of the former gives exactness of the latter
(`CategoryTheory.Limits.hasExactColimitsOfShape_discrete_pi`). For finite `ι` these are finite
coproducts, which exist, and are exact when they are biproducts; for infinite `ι` the type
`κ → ι` is equivalent to `ι` (`TauCeti.nonempty_pi_equiv_of_infinite`). Coproducts indexed by the
tuples of a Čech nerve are of this form.
-/

public section

namespace CategoryTheory.Limits

variable (C : Type*) [Category* C]

/-- In a category with finite coproducts, coproducts indexed by `ι` give coproducts indexed by
`κ → ι` for a finite nonempty type `κ`. -/
theorem hasColimitsOfShape_discrete_pi [HasFiniteCoproducts C] {ι : Type*} (κ : Type*) [Finite κ]
    [Nonempty κ] [HasColimitsOfShape (Discrete ι) C] :
    HasColimitsOfShape (Discrete (κ → ι)) C := by
  rcases finite_or_infinite ι with hι | hι
  · infer_instance
  · exact hasColimitsOfShape_of_equivalence
      (Discrete.equivalence (TauCeti.nonempty_pi_equiv_of_infinite ι κ).some.symm)

/-- In a category with zero morphisms and finite biproducts, exactness of the coproducts indexed
by `ι` gives exactness of the coproducts indexed by `κ → ι` for a finite nonempty type `κ`. -/
theorem hasExactColimitsOfShape_discrete_pi [HasZeroMorphisms C] [HasFiniteBiproducts C]
    {ι : Type*} (κ : Type*) [Finite κ] [Nonempty κ] [HasColimitsOfShape (Discrete ι) C]
    [HasExactColimitsOfShape (Discrete ι) C] :
    haveI := hasColimitsOfShape_discrete_pi C (ι := ι) κ
    HasExactColimitsOfShape (Discrete (κ → ι)) C := by
  rcases finite_or_infinite ι with hι | hι
  · infer_instance
  · exact HasExactColimitsOfShape.of_domain_equivalence C
      (Discrete.equivalence (TauCeti.nonempty_pi_equiv_of_infinite ι κ).some.symm)

end CategoryTheory.Limits
