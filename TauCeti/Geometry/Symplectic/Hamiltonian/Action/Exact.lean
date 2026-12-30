/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

/-!
# The action of an arbitrary loop in an exact manifold

On a manifold with an exact two-form `ω = dα`, such as the completion of a Liouville domain or a
cotangent bundle, a primitive `α` defines the Hamiltonian action

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`

of every loop `γ` (`TauCeti.exactLoopAction`), contractible or not. On the loops with a cap it is
the contractible action of `dα`, by Stokes' theorem (`TauCeti.contractibleLoopAction_mextDeriv`,
whose right-hand side is `exactLoopAction α H γ` by `TauCeti.exactLoopAction_def`), so there it does
not depend on the primitive.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3.
-/

public section

open scoped Manifold

noncomputable section

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- The **Hamiltonian action** `A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt` of a loop `γ` in a manifold
with the exact two-form `ω = dα`, for a time-dependent Hamiltonian `H`. No cap of the loop is
needed. -/
def exactLoopAction (α : RoughForm I M ℝ 1) (H : ℝ → M → ℝ) (γ : ℝ → M) : ℝ :=
  -pathIntegral α γ 0 1 - ∫ t in 0..1, H t (γ t)

theorem exactLoopAction_def (α : RoughForm I M ℝ 1) (H : ℝ → M → ℝ) (γ : ℝ → M) :
    exactLoopAction α H γ = -pathIntegral α γ 0 1 - ∫ t in 0..1, H t (γ t) :=
  (rfl)

end TauCeti
