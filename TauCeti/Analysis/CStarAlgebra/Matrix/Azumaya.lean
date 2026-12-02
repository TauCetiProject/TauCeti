/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix

/-!
# `CStarMatrix n n R` is Azumaya

Transferring Mathlib's `IsAzumaya.matrix` along `CStarMatrix.ofMatrixRingEquiv`:

* `CStarMatrix.isAzumaya`: for nonempty `n`, `CStarMatrix n n R` is an Azumaya `R`-algebra;
* `CStarMatrix.mulLeftRight_bijective`: `x ⊗ yᵒᵖ ↦ (z ↦ x z y)` is a bijection
  `M_n(R) ⊗ M_n(R)ᵐᵒᵖ → End_R(M_n(R))`, also for empty `n`.
-/

public section

namespace CStarMatrix

variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n]

/-- For nonempty `n`, `CStarMatrix n n R` is an Azumaya `R`-algebra. -/
theorem isAzumaya [Nonempty n] : IsAzumaya R (CStarMatrix n n R) :=
  have := IsAzumaya.matrix R n
  -- `CStarMatrix.instAlgebra` is the `Matrix` algebra structure, so `ofMatrix` commutes with
  -- `algebraMap` by definition.
  .of_AlgEquiv R _ _ (AlgEquiv.ofRingEquiv (f := ofMatrixRingEquiv) fun _ ↦ rfl)

/-- `x ⊗ yᵒᵖ ↦ (z ↦ x z y)` is a bijection `M_n(R) ⊗ M_n(R)ᵐᵒᵖ → End_R(M_n(R))`. -/
theorem mulLeftRight_bijective :
    Function.Bijective (AlgHom.mulLeftRight R (CStarMatrix n n R)) := by
  cases isEmpty_or_nonempty n
  · -- `M_0 = 0`, so this is a map between zero spaces.
    have : Subsingleton (CStarMatrix n n R) := ofMatrix.symm.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have := isAzumaya R n
    exact IsAzumaya.AlgHom.mulLeftRight_bij R _

end CStarMatrix
