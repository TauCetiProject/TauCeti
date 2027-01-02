/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Finite modules killed by an ideal

A finite module `M` over a ring `R` killed by a two-sided ideal `I` is a finite module over
`R ⧸ I`, so it is a quotient of a finite power of `R ⧸ I`
(`Module.IsTorsionBySet.exists_surjective_pi`).
-/

public section

namespace Module.IsTorsionBySet

/-- A finite module killed by a two-sided ideal `I` is a quotient of a finite power of
`R ⧸ I`. -/
theorem exists_surjective_pi {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {I : Ideal R} [I.IsTwoSided] (hI : Module.IsTorsionBySet R M I) :
    ∃ (k : ℕ) (f : (Fin k → R ⧸ I) →ₗ[R] M), Function.Surjective f := by
  let := hI.module
  have : IsScalarTower R (R ⧸ I) M := hI.isScalarTower
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ I) M
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' (R ⧸ I) M
  exact ⟨k, g.restrictScalars R, hg⟩

end Module.IsTorsionBySet
