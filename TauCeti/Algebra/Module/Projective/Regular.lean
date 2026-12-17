/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Regular.SMul

/-!
# Regular scalars on projective modules

A left nonzerodivisor of a semiring acts injectively on every projective left module.
Neither commutativity nor centrality of the scalar is required. This allows cancellation
of regular polynomial scalars on projective modules over noncommutative polynomial rings,
as occurs in cyclotomic induction presentations.
-/

public section

/-- A left nonzerodivisor acts injectively on a projective left module over any semiring. -/
theorem IsLeftRegular.isSMulRegular_of_projective {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Module.Projective R M] {r : R}
    (hr : IsLeftRegular r) : IsSMulRegular M r := by
  obtain ⟨i, hi⟩ := (Module.projective_def (R := R) (P := M)).mp inferInstance
  intro x y hxy
  apply hi.injective
  ext a
  apply hr
  exact congrArg (fun v : M →₀ R => v a)
    ((i.map_smul r x).symm.trans ((congrArg i hxy).trans (i.map_smul r y)))
