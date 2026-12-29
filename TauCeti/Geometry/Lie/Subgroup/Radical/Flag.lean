/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.GeneralLinear
public import TauCeti.Geometry.Lie.Subgroup.Radical.Filtration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Commutation on the quotients of the upper central series

If the adjoint action of a matrix is trivial on the Lie algebra modulo
`[𝔥, rad 𝔥]`, then the matrix commutes with the identity component
on each successive quotient of the upper central series.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Proposition 8.2(c),
  pp. 377–378. The commutation criterion is used to detect a split symmetry
  modulo a normal subgroup in the real case.
-/

public section

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (GeneralLinearGroup ι ℝ)} {s u : GeneralLinearGroup ι ℝ}

/-- A symmetry whose adjoint action is trivial modulo `[𝔥, rad 𝔥]`
commutes with the identity component on each successive quotient
of the upper central series. The symmetry can lie outside `H`. -/
theorem commutator_mulVec_mem_ucsLinearLieSubalgebraBracketRadical
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hu : u ∈ H.ambientConnectedComponentOfOne)
    (hc : ∀ x ∈ H.linearLieSubalgebra,
      s.val * x * (↑(s⁻¹) : Matrix ι ι ℝ) - x ∈ linearLieSubalgebraBracketRadical H)
    (i : ℕ) (v : ι → ℝ) (hv : v ∈ ucsLinearLieSubalgebraBracketRadical H (i + 1)) :
    s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ ucsLinearLieSubalgebraBracketRadical H i := by
  have hs (x : Matrix ι ι ℝ) (hx : x ∈ linearLieSubalgebraBracketRadical H) :
      s.val * x * (↑(s⁻¹) : Matrix ι ι ℝ) ∈ linearLieSubalgebraBracketRadical H := by
    have hx' := linearLieSubalgebraRadical_le H (linearLieSubalgebraBracketRadical_le H hx)
    exact (Submodule.sub_mem_iff_left _ hx).mp (hc x hx')
  refine commutator_mulVec_mem_of_commutator_mem (s := s.val)
    (V := ucsLinearLieSubalgebraBracketRadical H (i + 1))
    (W := ucsLinearLieSubalgebraBracketRadical H i) hH hu
    (fun _ hg _ h ↦ mulVec_mem_ucsLinearLieSubalgebraBracketRadical hg h)
    (fun _ hg _ h ↦ mulVec_mem_ucsLinearLieSubalgebraBracketRadical hg h) ?_ v hv
  intro x hx w hw
  have hm := (ucsLinearLieSubalgebraBracketRadical H i).neg_mem
    (mem_ucsLinearLieSubalgebraBracketRadical_succ.mp
      (mulVec_mem_ucsLinearLieSubalgebraBracketRadical_of_conj hs hw) _ (hc x hx))
  rw [GeneralLinearGroup.conj_sub_mulVec_mulVec, neg_sub] at hm
  simpa only [sub_mulVec, mulVec_mulVec] using hm

end Subgroup
