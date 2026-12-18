/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic

/-!
# Krull dimension of projective space over a field

If a vector space `M` over `k` has dimension `n + 1`, the projective spectrum of its symmetric
algebra has Krull dimension at most `n`.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.SymmetricAlgebra

/-- If `M` has dimension `n + 1` over `k`, then `Proj (Sym M)` has Krull dimension at most `n`. -/
theorem topologicalKrullDim_proj_le_of_finrank_eq_succ {k M : Type u} [Field k]
    [AddCommMonoid M] [Module k M] {n : ℕ} (h : Module.finrank k M = n + 1) :
    topologicalKrullDim (Proj (homogeneousSubmodule k M)) ≤ (n : ℕ) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ h
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
  simpa only [h, Nat.cast_add, Nat.cast_one]
    using topologicalKrullDim_proj_add_one_le_finrank (M := M) k

end TauCeti.SymmetricAlgebra
