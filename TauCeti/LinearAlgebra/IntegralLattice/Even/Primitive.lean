/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.Algebra.Module.Primitive.Basic
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Primitivity of vectors with twice squarefree norm

In an even integral lattice a vector whose norm is twice a squarefree integer is primitive.
This applies in particular to vectors of norm `-4`, including differences of orthogonal roots
arising from the two lifts of a nodal curve on an Enriques surface.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- A vector with norm twice a squarefree integer in an even lattice is primitive. -/
theorem IsEven.isPrimitive_of_integralNorm_eq_two_mul (hL : L.IsEven) {x : L} {m : ℤ}
    (hm : Squarefree m) (hx : L.integralNorm x = 2 * m) : IsPrimitive x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hm.ne_zero
    simpa using hx
  obtain ⟨d, y, hd, hy, rfl⟩ := exists_eq_zsmul_isPrimitive hx0
  rw [integralNorm_zsmul] at hx
  obtain ⟨z, hz⟩ := (L.even_integralNorm_iff y).mpr (hL.exists_norm_eq_two_mul y)
  have hdiv : d * d ∣ m := ⟨z, by rw [hz] at hx; nlinarith [hx]⟩
  have hu : IsUnit d := hm d hdiv
  have hd1 : d = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  simpa [hd1] using hy

end TauCeti.IntegralLattice
