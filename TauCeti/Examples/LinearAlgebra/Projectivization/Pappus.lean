/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.LinearAlgebra.Projectivization.Pappus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LittleWedderburn

/-!
# Checks for Pappus' theorem

* Pappus' theorem holds in every projective space over a finite division ring, since such a ring
  is a field (`TauCeti.Examples.ProjectivizationPappus.isPappian_of_finite`).
* Pappus' theorem holds in the projective plane over `ℚ`
  (`TauCeti.Examples.ProjectivizationPappus.isPappian_rat`).
* Pappus' theorem fails in the projective plane over the rational quaternions, since `i j ≠ j i`
  (`TauCeti.Examples.ProjectivizationPappus.not_isPappian_quaternion`).
-/

open Projectivization
open scoped Quaternion

public section

namespace TauCeti.Examples.ProjectivizationPappus

/-- Pappus' theorem holds in every projective space over a finite division ring. -/
theorem isPappian_of_finite (K V : Type*) [DivisionRing K] [Finite K] [AddCommGroup V]
    [Module K V] : IsPappian K V :=
  isPappian K V

/-- Pappus' theorem holds in the projective plane over `ℚ`. -/
theorem isPappian_rat : IsPappian ℚ (Fin 3 → ℚ) :=
  isPappian ℚ _

/-- Pappus' theorem fails in the projective plane over the rational quaternions. -/
theorem not_isPappian_quaternion : ¬ IsPappian ℍ[ℚ] (Fin 3 → ℍ[ℚ]) := by
  refine not_isPappian_of_mul_ne_mul (a := ⟨0, 1, 0, 0⟩) (b := ⟨0, 0, 1, 0⟩) ?_ ?_
  · intro h
    have := congrArg QuaternionAlgebra.imK h
    norm_num [QuaternionAlgebra.imK_mul] at this
  · rw [rank_fin_fun]
    exact_mod_cast (by norm_num : 2 < 3)

end TauCeti.Examples.ProjectivizationPappus
