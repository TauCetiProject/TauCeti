/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The rank of the dual module

The linear dual of a finite projective module has the same rank at every prime of the base
ring. This is the module-theoretic rank identity underlying preservation of rank by Cartier
duality, including over disconnected and nonreduced bases.

The argument uses the scalar-extension evaluation equivalence from
`TauCeti.LinearAlgebra.Dual.BaseChange` and Mathlib's dimension formula for linear duals.

A free module and its dual have the same `Module.finrank` (`TauCeti.Module.finrank_dual`); if the
module is not finite, both ranks are infinite and both values are `0`.
-/

public section

namespace TauCeti.Module

/-- A finite projective module and its linear dual have the same rank at every prime. -/
@[simp]
theorem rankAtStalk_dual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.rankAtStalk (R := R) (Module.Dual R M) = Module.rankAtStalk M := by
  ext p
  rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq]
  exact (Dual.baseChangeEvaluationEquiv
    (R := R) (A := p.asIdeal.ResidueField) (M := M)).finrank_eq.trans
      Subspace.dual_finrank_eq

/-- A free module and its linear dual have the same `Module.finrank`, which is `0` for both when the
module is not finite. -/
@[simp]
theorem finrank_dual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] :
    Module.finrank R (Module.Dual R M) = Module.finrank R M := by
  nontriviality R
  by_cases h : Module.Finite R M
  · exact Module.finrank_linearMap_self R R M
  classical
  -- The module embeds in its dual, so the rank of the dual is infinite too.
  have hinj := LinearMap.lift_rank_le_of_injective _
    (LinearMap.ker_eq_bot.mp (Module.Free.chooseBasis R M).toDual_ker)
  have hM := not_lt.mp (Module.rank_lt_aleph0_iff.not.mpr h)
  rw [Module.finrank_of_not_finite h, Module.finrank, Cardinal.toNat_eq_zero]
  exact .inr (Cardinal.aleph0_le_lift.mp ((Cardinal.aleph0_le_lift.mpr hM).trans hinj))

end TauCeti.Module
