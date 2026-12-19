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

/-- A commutator condition on a Lie algebra gives the corresponding
conjugation condition on the identity component. -/
theorem conj_sub_mem_of_commutator_mem {W : Submodule ℝ A}
    (hH : IsClosed (H : Set Aˣ)) (hg : g ∈ H.ambientConnectedComponentOfOne)
    (hw : ∀ a ∈ H, ∀ y ∈ W, a.val * y * a.inv ∈ W)
    (hx : ∀ y ∈ H.linearLieSubalgebra, y * x - x * y ∈ W) :
    g.val * x * g.inv - x ∈ W := by
  have hle : H.ambientConnectedComponentOfOne ≤
      conjugationKernel H (Submodule.span ℝ {x}) W hw := by
    apply Subgroup.le_of_linearLieSubalgebra_le
      (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
      H.isPreconnected_ambientConnectedComponentOfOne
      (isClosed_conjugationKernel hH W.isClosed_of_finiteDimensional)
    apply le_trans (Subgroup.linearLieSubalgebra_mono H.ambientConnectedComponentOfOne_le)
    intro y hy
    refine (mem_linearLieSubalgebra_conjugationKernel_iff hH).mpr ⟨hy, ?_⟩
    intro z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact W.smul_mem _ (hx y hy)
  exact (mem_conjugationKernel_iff.mp (hle hg)).2 x (Submodule.subset_span (Set.mem_singleton x))

/-- The identity component acts trivially on the radical modulo its
bracket with the Lie algebra of `H`. -/
theorem conj_sub_mem_linearLieSubalgebraBracketRadical (hH : IsClosed (H : Set Aˣ))
    (hg : g ∈ H.ambientConnectedComponentOfOne) (hx : x ∈ linearLieSubalgebraRadical H) :
    g.val * x * ↑(g⁻¹) - x ∈ linearLieSubalgebraBracketRadical H := by
  exact conj_sub_mem_of_commutator_mem hH hg
    (fun _ ha _ hy ↦ conj_mem_linearLieSubalgebraBracketRadical (Subgroup.le_normalizer ha) hy)
    (fun _ hy ↦ commutator_mem_linearLieSubalgebraBracketRadical hy hx)

end Subgroup
