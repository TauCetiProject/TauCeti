/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Matrix
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Reindexing the special linear Lie algebra

Reindexing the rows and columns of a square matrix along one equivalence `m ≃ n` preserves the
trace, so the isomorphism `Matrix.reindexLieEquiv` of matrix Lie algebras carries `𝔰𝔩(m, R)` onto
`𝔰𝔩(n, R)` (`LieAlgebra.SpecialLinear.map_reindexLieEquiv_sl`).
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

variable {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Reindexing matrices along `e : m ≃ n` carries `𝔰𝔩(m, R)` onto `𝔰𝔩(n, R)`. -/
@[simp]
theorem map_reindexLieEquiv_sl (e : m ≃ n) :
    (sl m R).map (reindexLieEquiv e).toLieHom = sl n R := by
  ext A
  rw [LieSubalgebra.mem_map, mem_sl_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rwa [LieEquiv.coe_coe, reindexLieEquiv_apply, trace_reindex_self, ← mem_sl_iff]
  · intro hA
    refine ⟨reindexLieEquiv e.symm A, ?_, ?_⟩
    · rwa [mem_sl_iff, reindexLieEquiv_apply, trace_reindex_self]
    · rw [LieEquiv.coe_coe, ← reindexLieEquiv_symm, LieEquiv.apply_symm_apply]

end LieAlgebra.SpecialLinear
