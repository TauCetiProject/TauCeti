/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Grading
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.RankOne
import TauCeti.Geometry.ScatteringDiagram.KS.Transport

/-!
# Noncommuting rank-one reconstructions in the Heisenberg algebra

The central exponential first has a nontrivial label at order two.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§3.2–3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Heisenberg.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open Set SignType
open TauCeti.CompletedGroup (projection)

namespace TauCeti

/-! ### Nonabelian rank-one check: the graded Heisenberg Lie algebra -/

section Heisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] [Algebra ℚ R]

open PositiveDegrees

local notation "ℋ" => heisenbergGrading R
local notation "expH" => nonnegIntegers.expToCompletion (heisenbergGrading R)

/-- In the completed BCH group of the graded Heisenberg Lie algebra over a nontrivial
`ℚ`-algebra, `exp X` and `exp Y` do not commute. -/
theorem expToCompletion_heisenbergX_mul_expToCompletion_heisenbergY_ne [Nontrivial R] :
    expH (heisenbergX R) * expH (heisenbergY R) ≠
      expH (heisenbergY R) * expH (heisenbergX R) := by
  intro he
  have h2 := congrArg (projection 2) he
  simp only [map_mul, projection_expToCompletion] at h2
  let q := (nonnegIntegers.degreeIdeal ℋ 2).mkQ
  have hx : ⁅q (heisenbergX R), ⁅q (heisenbergX R), q (heisenbergY R)⁆⁆ = 0 := by
    rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_heisenberg_eq_zero', map_zero]
  have hy : ⁅q (heisenbergY R), ⁅q (heisenbergX R), q (heisenbergY R)⁆⁆ = 0 := by
    rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_heisenberg_eq_zero', map_zero]
  have hcomm : BCHGroup.exp ⁅q (heisenbergX R), q (heisenbergY R)⁆ = 1 := by
    rw [← BCHGroup.commutatorElement_exp_exp hx hy, commutatorElement_eq_one_iff_commute]
    exact h2
  rw [← LieHom.map_lie, lie_heisenbergX_heisenbergY, ← BCHGroup.exp_zero, Equiv.apply_eq_iff_eq,
    LieIdeal.mkQ_eq_zero, degreeIdeal_heisenbergGrading_eq_bot R le_rfl,
    LieSubmodule.mem_bot] at hcomm
  exact heisenbergZ_ne_zero hcomm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (ℤ →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- The reconstructed single-wall diagrams of `exp X * exp Y` and `exp Y * exp X` in the completed
graded Heisenberg group are inequivalent over any nontrivial `ℚ`-algebra. -/
theorem not_equivalent_reconstruct_heisenberg [Nontrivial R] :
    ¬ (nonnegIntegers.reconstruct s ℋ (expH (heisenbergX R) * expH (heisenbergY R))).Equivalent
      (nonnegIntegers.reconstruct s ℋ (expH (heisenbergY R) * expH (heisenbergX R))) := by
  intro he
  let g₁ := expH (heisenbergX R) * expH (heisenbergY R)
  let g₂ := expH (heisenbergY R) * expH (heisenbergX R)
  have hEq := (nonnegIntegers.isConsistent_reconstruct s ℋ g₁)
    |>.equivalent_iff_transport_degreePoint_eq (nonnegIntegers.isConsistent_reconstruct s ℋ g₂)
  exact expToCompletion_heisenbergX_mul_expToCompletion_heisenbergY_ne R <| by
    simpa only [nonnegIntegers.transport_reconstruct] using hEq.mp he

/-- The central exponential has a nontrivial wall precisely at orders at least two.
See `PositiveDegrees.reconstruct_nonnegIntegers_walls_and_label` for the wall at order one. -/
theorem exists_reconstruct_expToCompletion_heisenbergZ_label_ne_one_iff [Nontrivial R] (k : ℕ) :
    (∃ P : ((nonnegIntegers.reconstruct s ℋ (expH (heisenbergZ R))).complex k).walls,
        ((nonnegIntegers.reconstruct s ℋ (expH (heisenbergZ R))).level k).label P ≠ 1) ↔
      2 ≤ k := by
  rw [nonnegIntegers.exists_reconstruct_label_ne_one_iff_of_finrank_eq_one s ℋ
    (h.finrank_eq_one_intDual), ne_eq,
    nonnegIntegers.projection_expToCompletion_eq_one_iff ℋ
      (heisenbergZ_mem_grading R) heisenbergZ_ne_zero]
  simp only [nonnegIntegers_degree]; omega

end Heisenberg

end TauCeti
