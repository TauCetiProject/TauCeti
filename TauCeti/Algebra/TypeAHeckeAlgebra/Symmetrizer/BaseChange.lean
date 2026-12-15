/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

/-!
# Coefficient change of parabolic Hecke sums

Coefficient change preserves the weighted parabolic sum, with its weight mapped through
`algebraMap`. In particular, the unnormalized row symmetrizer at the parameter `q` maps to
the row symmetrizer at its image. No quantum factorial is inverted.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} {n : ℕ}
variable {W : Type*} [Group W]
variable (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
variable (h : algebraMap R S q = q')

/-- Coefficient change preserves every weighted parabolic sum, without an eigenvalue
condition on its weight. -/
@[simp]
theorem map_parabolicEigenSum (a : R) :
    map n h (parabolicEigenSum (q := q) cs J a) =
      parabolicEigenSum (q := q') cs J (algebraMap R S a) := by
  classical
  let := Fintype.ofFinite (cs.parabolic J)
  simp only [parabolicEigenSum_eq_sum, map_sum, map_smul, map_Tw,
    ← map_pow, algebraMap_smul]

end TauCeti.TypeAHeckeAlgebra
