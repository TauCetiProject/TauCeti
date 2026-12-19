/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Basic
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# Conjugation on the solvable radical

For a closed subgroup of the units of a finite-dimensional real normed algebra,
the identity component fixes the radical modulo its bracket with the Lie algebra.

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
  have hw : ∀ a ∈ H, ∀ y ∈ linearLieSubalgebraBracketRadical H,
      a.val * y * ↑(a⁻¹) ∈ linearLieSubalgebraBracketRadical H :=
    fun _ ha _ hy ↦ conj_mem_linearLieSubalgebraBracketRadical (Subgroup.le_normalizer ha) hy
  have hle : H.ambientConnectedComponentOfOne ≤
      conjugationKernel H (linearLieSubalgebraRadical H)
        (linearLieSubalgebraBracketRadical H) hw := by
    apply Subgroup.le_of_linearLieSubalgebra_le
      (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
      H.isPreconnected_ambientConnectedComponentOfOne
      (isClosed_conjugationKernel hH
        (linearLieSubalgebraBracketRadical H).isClosed_of_finiteDimensional)
    apply le_trans (Subgroup.linearLieSubalgebra_mono H.ambientConnectedComponentOfOne_le)
    exact fun _ hy ↦ (mem_linearLieSubalgebra_conjugationKernel_iff hH).mpr
      ⟨hy, fun _ hz ↦ commutator_mem_linearLieSubalgebraBracketRadical hy hz⟩
  exact (mem_conjugationKernel_iff.mp (hle hg)).2 x hx

end Subgroup
