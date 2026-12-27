/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Norm bounds for unitary comodule coefficients

Each coefficient of a unitary comodule is mapped to a contraction by any unital star
homomorphism into a C*-algebra.
-/

public section

open TauCeti

namespace StarAlgHom

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Coalgebra ℂ A]

/-- Every unitary coefficient is a contraction under any unital star representation. -/
theorem norm_apply_le_one_of_mem_unitaryCoefficientSet {B : Type*} [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) {a : A} (ha : a ∈ unitaryCoefficientSet A) :
    ‖π a‖ ≤ 1 := by
  obtain ⟨n, ρ, hU, i, j, rfl⟩ := mem_unitaryCoefficientSet_iff.mp ha
  let := ρ
  exact π.norm_apply_matrix_entry_le_one_of_mem_unitary hU i j

end StarAlgHom
