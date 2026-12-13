/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.Algebra.Module.Primitive.Basic

/-!
# Primitivity of vectors of square minus four

In an even integral lattice a vector of square `-4` is primitive: a nontrivial multiple
would have to be twice a vector of odd square `-1`. This applies in particular to the
difference of two orthogonal roots, as occurs for the two lifts of a nodal curve on an
Enriques surface.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- A vector of square `-4` in an even integral lattice is primitive. -/
theorem IsEven.isPrimitive_of_integralNorm_eq_neg_four (hL : L.IsEven) {x : L}
    (hx : L.integralNorm x = -4) : IsPrimitive x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨d, y, hd, hy, rfl⟩ := exists_eq_zsmul_isPrimitive hx0
  rw [integralNorm_zsmul] at hx
  have hd4 : d ∣ (4 : ℤ) := ⟨-(d * L.integralNorm y), by nlinarith [hx]⟩
  have hdle : d ≤ 4 := Int.le_of_dvd (by norm_num) hd4
  obtain ⟨z, hz⟩ := (L.even_integralNorm_iff y).mpr (hL.exists_norm_eq_two_mul y)
  have hd1 : d = 1 := by
    interval_cases d <;> omega
  simpa [hd1] using hy

end TauCeti.IntegralLattice
