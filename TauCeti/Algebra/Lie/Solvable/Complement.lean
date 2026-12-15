/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# A complement modulo the solvable radical

The quotient by the solvable radical has nondegenerate Killing form.
Every ideal in that quotient therefore has a complementary ideal, and
the two ideals commute.
-/

public section

open LieAlgebra

namespace LieIdeal

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- Every element has the same action on a given ideal modulo the radical
as some element of that ideal. -/
theorem exists_sub_lie_mem_radical [CharZero k] (I : LieIdeal k L) (x : L) :
    ∃ y ∈ I, ∀ z ∈ I, ⁅x - y, z⁆ ∈ radical k L := by
  let R := radical k L
  let J := I.map R.mkQ
  have hc := J.isCompl_killingCompl
  obtain ⟨u, hu, v, hv, he⟩ := (LieSubmodule.mem_sup _ _ (R.mkQ x)).mp
    (show R.mkQ x ∈ J ⊔ J.killingCompl from hc.sup_eq_top.ge (LieSubmodule.mem_top _))
  obtain ⟨y, rfl⟩ := LieIdeal.mem_map_of_surjective R.surjective_mkQ hu
  refine ⟨y, y.property, ?_⟩
  intro z hz
  change ⁅x - y.val, z⁆ ∈ R
  rw [← R.mkQ_ker, LieHom.mem_ker, LieHom.map_lie, map_sub, ← he, add_sub_cancel_left]
  have h : ⁅v, R.mkQ z⁆ ∈ J ⊓ J.killingCompl :=
    ⟨J.lie_mem (LieIdeal.mem_map hz), lie_mem_left _ _ _ _ _ hv⟩
  rwa [hc.inf_eq_bot, LieSubmodule.mem_bot] at h

variable {L' : Type*} [LieRing L'] [LieAlgebra k L']

/-- A surjective Lie homomorphism maps the radical into the target radical. -/
theorem map_radical_le_of_surjective {f : L →ₗ⁅k⁆ L'} (hf : Function.Surjective f) :
    (radical k L).map f ≤ radical k L' :=
  le_sSup (LieIdeal.isSolvable_map f (radical k L) hf)

/-- A surjective Lie homomorphism preserves the bracket with the solvable radical. -/
theorem map_lie_radical_le_of_surjective {f : L →ₗ⁅k⁆ L'} (hf : Function.Surjective f) :
    LieIdeal.map f ⁅(⊤ : LieIdeal k L), radical k L⁆ ≤ ⁅(⊤ : LieIdeal k L'), radical k L'⁆ :=
  (LieIdeal.map_bracket_le f).trans
    (LieSubmodule.mono_lie le_top (map_radical_le_of_surjective hf))

end LieIdeal
