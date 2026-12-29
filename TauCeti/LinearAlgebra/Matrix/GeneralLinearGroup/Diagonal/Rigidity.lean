/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.RelativeIndex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.Algebra.Ring.Card

/-!
# Rigidity for the split Cartan in GL₂

Over a field with at least four elements, testing the half-Cartan fixing the second
coordinate suffices for rigidity (Serre 1972, §2.2, Proposition 14).
-/

public section

open Matrix TauCeti

namespace Subgroup

variable {F : Type*} [Field F] {C H : Subgroup (GL (Fin 2) F)}
  {b : GL (Fin 2) F}

/-- **Split Cartan rigidity** (Serre, Proposition 14). Over a field with at least four
elements, suppose `C` is self-centralizing and `H ∩ C` has index two in `H`.
If the conjugates by `b` of all `diag(a, 1)` lie in `H`, then the conjugate by `b`
of the full diagonal torus equals `C`. -/
theorem map_conj_diagonalTorus_eq_of_relIndex_eq_two
    (hC : centralizer (C : Set (GL (Fin 2) F)) = C) (hi : C.relIndex H = 2)
    (hF : 4 ≤ ENat.card F)
    (hhalf : ∀ a : Fˣ, MulAut.conj b (GeneralLinearGroup.diagonal ![a, 1]) ∈ H) :
    (diagonalTorus F 2).map (MulAut.conj b : GL (Fin 2) F →* _) = C := by
  obtain ⟨a, ha, ha2⟩ := exists_ne_zero_sq_ne_one_of_four_le_enatCard hF
  obtain ⟨ha1, han⟩ := sq_ne_one_iff.mp ha2
  let t : Fin 2 → Fˣ := ![Units.mk0 a ha, 1]
  have hne : t 0 ≠ t 1 := fun h ↦ ha1 (congrArg Units.val h)
  rw [← centralizer_diagGL hne]
  apply map_conj_centralizer_singleton_eq_of_relIndex_eq_two hC hi
    (hhalf (Units.mk0 a ha)) _ (notMem_range_scalar_diagGL hne)
  rw [trace_diagGL, Fin.sum_univ_two]
  exact mt eq_neg_of_add_eq_zero_left han

end Subgroup
