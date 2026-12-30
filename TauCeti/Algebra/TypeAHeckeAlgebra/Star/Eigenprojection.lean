/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.UnitaryStar
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Basic

/-!
# Star projections in the infinite Hecke algebra

The native projection onto the generator eigenvalue `q` is self-adjoint for both
the real-parameter and the unit-circle involutions whenever `q + q⁻¹` is a unit.
-/

public section

namespace TauCeti.InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] [StarRing R] {q : Rˣ}

section RealParameter

variable [hq : Fact (IsSelfAdjoint (q : R))]

/-- The native eigenprojection is a star projection for the real-parameter involution. -/
theorem isStarProjection_eigenprojection (s : Rˣ) (hs : (s : R) = q + ↑q⁻¹) (i : ℕ) :
    IsStarProjection ((↑s⁻¹ : R) • (T q i + algebraMap R _ (↑q⁻¹ : R))) := by
  have hqi := Units.isSelfAdjoint_coe_inv hq.out
  have hsi := Units.isSelfAdjoint_coe_inv (u := s) (hs.symm ▸ hq.out.add hqi)
  exact ⟨isIdempotentElem_eigenprojection s hs i,
    hsi.smul ((isSelfAdjoint_iff.mpr (star_T (q := q) i)).add (hqi.algebraMap _))⟩

end RealParameter

namespace UnitCircle

variable [hq : Fact ((q : R) ∈ unitary R)]

/-- The native eigenprojection is a star projection for the unit-circle involution. -/
theorem isStarProjection_eigenprojection (s : Rˣ) (hs : (s : R) = q + ↑q⁻¹) (i : ℕ) :
    IsStarProjection ((↑s⁻¹ : R) • (T q i + algebraMap R _ (↑q⁻¹ : R))) := by
  have hs' : IsSelfAdjoint (s : R) := by
    rw [isSelfAdjoint_iff, hs, star_add, Units.mem_unitary_iff_star_eq_inv.mp hq.out,
      Units.star_inv_eq_of_mem_unitary hq.out, add_comm]
  refine ⟨isIdempotentElem_eigenprojection s hs i, (Units.isSelfAdjoint_coe_inv hs').smul ?_⟩
  rw [isSelfAdjoint_iff, star_add, star_T, ← algebraMap_star_comm,
    Units.star_inv_eq_of_mem_unitary hq.out, val_inv_unitT, map_sub]
  abel

end UnitCircle

end TauCeti.InfiniteTypeAHeckeAlgebra
