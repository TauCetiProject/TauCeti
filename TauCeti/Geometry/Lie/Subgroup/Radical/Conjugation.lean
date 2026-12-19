/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Basic

/-!
# Conjugation on the solvable radical

For a closed subgroup of the units of a finite-dimensional real normed algebra,
a commutator condition on the Lie algebra gives a conjugation condition
on the identity component. We apply this to the solvable radical here
and to the successive quotients of its filtration in `Radical.Flag`.

## References

* Dave Witte Morris, *Ratner’s Theorems on Unipotent Flows*,
  [§4.9](https://arxiv.org/pdf/math/0310402#page=159), Corollary 4.9.21, on the adjoint action of
  an exponential. The action on the quotient is trivial because the bracket vanishes there.
-/

public section

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H : Subgroup Aˣ} {x : A} {g : Aˣ}

/-- The identity component acts trivially on the radical modulo its
bracket with the Lie algebra of `H`. -/
theorem conj_sub_mem_linearLieSubalgebraBracketRadical (hH : IsClosed (H : Set Aˣ))
    (hg : g ∈ H.ambientConnectedComponentOfOne) (hx : x ∈ linearLieSubalgebraRadical H) :
    g.val * x * ↑(g⁻¹) - x ∈ linearLieSubalgebraBracketRadical H := by
  exact conj_sub_mem_of_commutator_mem hH hg
    (fun _ ha _ hy ↦ conj_mem_linearLieSubalgebraBracketRadical (Subgroup.le_normalizer ha) hy)
    (fun _ hy ↦ commutator_mem_linearLieSubalgebraBracketRadical hy hx)

end Subgroup
