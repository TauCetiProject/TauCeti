/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Detecting composition factors with projective covers

For a finite-length module `M`, a simple module `S` occurs as a composition factor of `M`
exactly when the source of a projective cover of `S` admits a nonzero map to `M`.
This specializes `TauCeti.IsProjectiveCover.exists_surjective_from_submodule_iff_exists_ne_zero`,
which detects simple subquotients of arbitrary modules.
-/

public section

namespace TauCeti.IsProjectiveCover

variable {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module R P]
  {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S]

/-- A simple module `S` occurs in a composition series of the finite-length module `M` exactly
when there is a nonzero map from its projective cover into `M`. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero {p : P →ₗ[R] S}
    (hp : IsProjectiveCover p) (M : Type*) [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] :
    jordanHolderMultiplicity R M S ≠ 0 ↔ ∃ f : P →ₗ[R] M, f ≠ 0 := by
  rw [jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule,
    hp.exists_surjective_from_submodule_iff_exists_ne_zero]

end TauCeti.IsProjectiveCover
