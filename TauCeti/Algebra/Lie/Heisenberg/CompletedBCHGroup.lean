/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Grading
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup

/-!
# Noncommuting exponentials in the completed Heisenberg group

The degree-two projection detects the commutator of the two degree-one generators.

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

open TauCeti.CompletedGroup (projection)

namespace TauCeti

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

end TauCeti
