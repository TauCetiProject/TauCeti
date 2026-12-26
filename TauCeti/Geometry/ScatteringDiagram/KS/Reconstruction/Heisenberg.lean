/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Grading
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Map

/-!
# Heisenberg example for reconstruction under coefficient maps

The three-dimensional Heisenberg Lie algebra graded with `X` and `Y` in degree one and
`Z` in degree two shows that `CompletedDiagram.mapDiagram` preserves equivalence without
reflecting it: over any nontrivial commutative rational algebra, the reconstructed diagrams of
`exp X * exp Y` and `exp Y * exp X` are inequivalent
(`TauCeti.not_equivalent_reconstruct_heisenberg`), whereas quotienting by the center (truncation
to order one) sends them to the same completed diagram
(`TauCeti.mapDiagram_truncation_reconstruct_heisenberg`).

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/{Basic,Map,Heisenberg}.lean` and
  `Mei/Algebra/Lie/BCH/Sign/Map.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original authors: Claude, Codex.
-/

public section

noncomputable section

open TauCeti.CompletedGroup (projection)

namespace TauCeti

section Heisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

open PositiveDegrees

variable (R : Type*) [CommRing R] [Algebra ℚ R]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (ℤ →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- The reconstructed diagrams of `exp X * exp Y` and `exp Y * exp X` in the completed Heisenberg
BCH group are inequivalent over a nontrivial commutative rational algebra. -/
theorem not_equivalent_reconstruct_heisenberg [Nontrivial R] :
    ¬ (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R))).Equivalent
      (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R))) := by
  intro hE
  have heq :=
    ((nonnegIntegers.isConsistent_reconstruct s (heisenbergGrading R)
        _).equivalent_iff_transport_degreePoint_eq
      (nonnegIntegers.isConsistent_reconstruct s (heisenbergGrading R) _)).mp hE
  rw [nonnegIntegers.transport_reconstruct, nonnegIntegers.transport_reconstruct] at heq
  have h2 := congrArg (projection 2) heq
  rw [map_mul, map_mul, projection_expToCompletion, projection_expToCompletion] at h2
  have hlie : ⁅(nonnegIntegers.degreeIdeal (heisenbergGrading R) 2).mkQ (heisenbergX R),
      (nonnegIntegers.degreeIdeal (heisenbergGrading R) 2).mkQ (heisenbergY R)⁆ = 0 := by
    simpa only [BCHGroup.log_exp] using BCHGroup.commute_iff_lie_log_eq_zero.mp h2
  rw [← LieHom.map_lie, lie_heisenbergX_heisenbergY, LieIdeal.mkQ_eq_zero,
    degreeIdeal_heisenbergGrading_eq_bot R le_rfl, LieSubmodule.mem_bot] at hlie
  exact heisenbergZ_ne_zero hlie

/-- After quotienting the Heisenberg Lie algebra by its center (truncation to order one), the
reconstructed diagrams of `exp X * exp Y` and `exp Y * exp X` coincide. Together with
`not_equivalent_reconstruct_heisenberg`, this shows that `CompletedDiagram.mapDiagram` does not
reflect equivalence. -/
theorem mapDiagram_truncation_reconstruct_heisenberg :
    (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R))).mapDiagram
        (GradedLieHom.truncation nonnegIntegers (heisenbergGrading R) 1) =
      (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R))).mapDiagram
        (GradedLieHom.truncation nonnegIntegers (heisenbergGrading R) 1) := by
  rw [nonnegIntegers.mapDiagram_reconstruct, nonnegIntegers.mapDiagram_reconstruct,
    map_mul, map_mul, GradedLieHom.completedMap_expToCompletion,
    GradedLieHom.completedMap_expToCompletion]
  congr 1
  apply CompletedGroup.ext
  intro k
  rw [map_mul, map_mul, projection_expToCompletion, projection_expToCompletion]
  apply (BCHGroup.commute_exp_of_lie_eq_zero _).eq
  have hzero : (nonnegIntegers.degreeIdeal (heisenbergGrading R) 1).mkQ
      ⁅heisenbergX R, heisenbergY R⁆ = 0 := by
    rw [LieIdeal.mkQ_eq_zero, degreeIdeal_heisenbergGrading_one]
    exact lie_mem_center_heisenberg (heisenbergX R) (heisenbergY R)
  rw [← LieHom.map_lie, GradedLieHom.truncation_apply, GradedLieHom.truncation_apply,
    ← LieHom.map_lie, hzero, map_zero]

end Heisenberg

end TauCeti
