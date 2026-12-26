/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
import TauCeti.RepresentationTheory.Character.Basic

/-!
# Vanishing of finite coset sums of characters

For an actual character in characteristic zero, a vanishing sum over a finite group acting
through a homomorphism implies vanishing on all translates of that sum. This is the case of the
trivial representation in `Representation.sum_character_mul_smul_eq_zero`.
-/

public section

namespace Representation

variable {k G H V : Type*} [Field k] [CharZero k] [Group G] [Fintype G] [Monoid H]
  [AddCommGroup V] [Module k V]

/-- If the sum of an actual character along a homomorphism from a finite group vanishes,
it also vanishes after right translation by an arbitrary element of the ambient group.
The homomorphism need not be injective. -/
theorem sum_character_comp_mul_eq_zero (ρ : Representation k H V) (f : G →* H)
    (h : ∑ u : G, ρ.character (f u) = 0) (t : H) :
    ∑ u : G, ρ.character (f u * t) = 0 := by
  simpa using LinearMap.congr_fun (sum_character_mul_smul_eq_zero (trivial k G k) ρ f t
    (by simpa using h)) 1

end Representation
