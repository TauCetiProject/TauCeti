/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Order.Interval.Set.Infinite

/-!
# The action of an arbitrary loop in an exact manifold

On a manifold with an exact two-form `ω = dα`, such as the completion of a Liouville domain or a
cotangent bundle, a primitive `α` defines the Hamiltonian action

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`

of every loop `γ` (`TauCeti.exactLoopAction`), contractible or not. On the loops with a cap it is
the contractible action of `dα`, by Stokes' theorem (`TauCeti.contractibleLoopAction_mextDeriv`),
so there it does not depend on the primitive.

The actions of finitely many loops are separated by finitely many levels that are not themselves
actions of these loops (`Set.Finite.exists_finite_separating_exactLoopAction`). Such levels choose
representatives of Floer trajectories modulo translation in the compactified moduli spaces.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3.
-/

public section

open Set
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

/-- **Separating levels exist.** For a finite set `S` of loops, there is a finite set of levels that
contains no action of a loop of `S` and contains a level between the actions of any two loops of `S`
with different actions. For `S` the one-periodic orbits of `H`, these levels separate the distinct
action values of the orbits. -/
theorem _root_.Set.Finite.exists_finite_separating_exactLoopAction {S : Set (ℝ → M)}
    (hS : S.Finite) (α : RoughForm I M ℝ 1) (H : ℝ → M → ℝ) :
    ∃ C : Set ℝ, C.Finite ∧ (∀ x ∈ S, exactLoopAction α H x ∉ C) ∧
      ∀ x ∈ S, ∀ y ∈ S, exactLoopAction α H x < exactLoopAction α H y →
        (C ∩ Ioo (exactLoopAction α H x) (exactLoopAction α H y)).Nonempty := by
  obtain ⟨C, hC, hdisj, hsep⟩ :=
    (hS.image (exactLoopAction α H)).exists_finite_disjoint_inter_Ioo_nonempty
  exact ⟨C, hC, fun x hx ↦ disjoint_right.1 hdisj (mem_image_of_mem _ hx),
    fun x hx y hy ↦ hsep _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)⟩

end TauCeti
