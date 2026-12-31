/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Nontriviality of the coefficient ring from the rank of a module

Over the trivial ring every module has `Module.finrank` equal to `1`
(`Module.finrank_subsingleton`). So a module of any other rank lives over a nontrivial ring
(`Module.nontrivial_of_finrank_ne_one`).
-/

public section

namespace Module

/-- A semiring over which some module has `finrank` different from `1` is nontrivial, since over the
trivial semiring every module has `finrank` equal to `1`. -/
theorem nontrivial_of_finrank_ne_one {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (h : finrank R M ≠ 1) : Nontrivial R :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦ h finrank_subsingleton

end Module
