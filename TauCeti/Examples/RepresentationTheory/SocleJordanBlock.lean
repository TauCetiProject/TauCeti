/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Unipotent.Semisimple

/-!
# Example: `soc(V) ⊕ V/soc(V)` need not be semisimple

A semisimplification cannot be defined in one step through the socle. Let `p` be an odd prime and
`V = 𝔽_p³`, on which a generator of the cyclic group `ℤ/p` acts by the three-dimensional unipotent
Jordan block `1 + N`, `N³ = 0` (the block has order `p` since `p ≥ 3`, so any action of `ℤ_p`
through it factors through `ℤ/p`). Its socle, the sum of its
irreducible subrepresentations, is the invariants `V^G`: every irreducible subrepresentation of a
representation of a `p`-group in characteristic `p` lies in `V^G`
(`Subrepresentation.toSubmodule_le_invariants_of_isPGroup`), and every nonzero
invariant vector lies in one (`Representation.exists_isIrreducible_mem_of_mem_invariants`). The sum
`V^G ⊕ V/V^G` is not semisimple: a semisimple representation of a `p`-group in characteristic `p`
is trivial (`Representation.IsSemisimpleRepresentation.eq_trivial_of_isPGroup`), while the
generator `g` moves the class of `e₃` in `V/V^G`, since `(g - 1)² e₃ = N² e₃ = e₁ ≠ 0`.
-/

public section

open Representation

namespace TauCeti.Examples.SocleJordanBlock

variable (p : ℕ) [Fact p.Prime]

/-- The three-dimensional unipotent Jordan block over `𝔽_p`, `p` odd, as a representation of
`ℤ/p`: `a` acts by `(1 + N)^a = 1 + a N + a (a - 1) / 2 N²`, so a generator acts by `1 + N`. -/
noncomputable def jordanBlock (hp : p ≠ 2) :
    Representation (ZMod p) (Multiplicative (ZMod p)) (Fin 3 → ZMod p) where
  toFun a := Matrix.toLin' !![1, a.toAdd, a.toAdd * (a.toAdd - 1) / 2; 0, 1, a.toAdd; 0, 0, 1]
  map_one' := by
    rw [Module.End.one_eq_id, ← Matrix.mulVecLin_one, ← Matrix.toLin'_apply']
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    have key (x y : ZMod p) :
        (x + y) * (x + y - 1) / 2 = y * (y - 1) / 2 + x * y + x * (x - 1) / 2 := by
      field_simp
      ring
    rw [Module.End.mul_eq_comp, Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.mulVecLin_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, key] <;> ring

/-- The action of `a` on the Jordan block, as a matrix. -/
@[simp]
theorem jordanBlock_apply (hp : p ≠ 2) (a : Multiplicative (ZMod p)) :
    jordanBlock p hp a =
      Matrix.toLin' !![1, a.toAdd, a.toAdd * (a.toAdd - 1) / 2; 0, 1, a.toAdd; 0, 0, 1] :=
  (rfl)

/-- The socle of the Jordan block: its invariants, as a subrepresentation. -/
noncomputable abbrev soc (hp : p ≠ 2) : Subrepresentation (jordanBlock p hp) :=
  (jordanBlock p hp).invariantsSubrepresentation

/-- Every irreducible subrepresentation of the Jordan block lies in the invariants. -/
theorem le_soc (hp : p ≠ 2) (U : Subrepresentation (jordanBlock p hp))
    (hU : U.toRepresentation.IsIrreducible) : U.toSubmodule ≤ (soc p hp).toSubmodule := by
  rw [toSubmodule_invariantsSubrepresentation]
  exact Subrepresentation.toSubmodule_le_invariants_of_isPGroup
    (ZModModule.isPGroup_multiplicative p (ZMod p)) U hU

/-- **`soc(V) ⊕ V/soc(V)` is not semisimple** for the three-dimensional unipotent Jordan block of
`ℤ/p` over `𝔽_p`, `p` odd. -/
theorem not_isSemisimpleRepresentation_soc_prod_quotient (hp : p ≠ 2) :
    ¬ ((soc p hp).toRepresentation.prod (soc p hp).quotient).IsSemisimpleRepresentation := by
  intro h
  have htriv := h.eq_trivial_of_isPGroup (ZModModule.isPGroup_multiplicative p (ZMod p))
  set g : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have h1 := congrArg (fun σ ↦ (σ g (0, ⟦Pi.single 2 1⟧)).2) htriv
  simp only [prod_apply_apply, trivial_apply, Subrepresentation.quotient_apply_mk] at h1
  rw [Quotient.eq, Submodule.quotientRel_def, toSubmodule_invariantsSubrepresentation] at h1
  have h2 := congrFun ((mem_invariants _ _).1 h1 g) 0
  simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2

end TauCeti.Examples.SocleJordanBlock
