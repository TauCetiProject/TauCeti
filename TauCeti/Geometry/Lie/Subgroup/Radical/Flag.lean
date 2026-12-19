/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Conjugation
public import TauCeti.Geometry.Lie.Subgroup.Radical.Filtration

/-!
# Commutation on the quotients of the radical filtration

If the adjoint action of a matrix is trivial on the Lie algebra modulo
`[𝔥, rad 𝔥]`, then the matrix commutes with the identity component
on each successive quotient of the radical filtration.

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
  {V W : Submodule ℝ (ι → ℝ)}

/-- A matrix commutes with each element of the identity component
modulo `W` on `V` if it commutes with each Lie algebra element there. -/
theorem commutator_mulVec_mem_of_lie (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hu : u ∈ H.ambientConnectedComponentOfOne)
    (hv : ∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V)
    (hw : ∀ g ∈ H, ∀ v ∈ W, g.val *ᵥ v ∈ W)
    (hc : ∀ x ∈ H.linearLieSubalgebra, ∀ v ∈ V, (x * s.val - s.val * x) *ᵥ v ∈ W)
    (v : ι → ℝ) (hv' : v ∈ V) :
    s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ W := by
  let P : Submodule ℝ (Matrix ι ι ℝ) := (V.compatibleMaps W).comap (Matrix.mulVecBilin ℝ ℝ)
  have hp (g : GeneralLinearGroup ι ℝ) (hg : g ∈ H) (x : Matrix ι ι ℝ) (hx : x ∈ P) :
      g.val * x * g.inv ∈ P := by
    change V ≤ W.comap x.mulVecLin at hx
    change V ≤ W.comap (g.val * x * g.inv).mulVecLin
    intro w hm
    rw [Submodule.mem_comap, mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hw _ hg _ (hx (hv _ (H.inv_mem hg) _ hm))
  have hx (x : Matrix ι ι ℝ) (hx : x ∈ H.linearLieSubalgebra) : x * s.val - s.val * x ∈ P := by
    change V ≤ W.comap (x * s.val - s.val * x).mulVecLin
    intro w hw'
    exact hc x hx w hw'
  have h := conj_sub_mem_of_commutator_mem hH hu hp hx
  change V ≤ W.comap (u.val * s.val * u.inv - s.val).mulVecLin at h
  have hm := W.neg_mem (Submodule.mem_comap.mp (h (hv _ (H.ambientConnectedComponentOfOne_le hu)
    _ hv')))
  rw [mulVecLin_apply, mulVec_mulVec, sub_mul, mul_assoc, Units.inv_val, mul_one, ← neg_mulVec,
    neg_sub, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hm
  exact hm

/-- A symmetry whose adjoint action is trivial modulo `[𝔥, rad 𝔥]`
commutes with the identity component on each successive quotient
of the radical filtration. The symmetry can lie outside `H`. -/
theorem commutator_mulVec_mem_radicalFiltration
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hu : u ∈ H.ambientConnectedComponentOfOne)
    (hc : ∀ x ∈ H.linearLieSubalgebra, s.val * x * s.inv - x ∈ linearLieSubalgebraBracketRadical H)
    (i : ℕ) (v : ι → ℝ) (hv : v ∈ radicalFiltration H (i + 1)) :
    s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ radicalFiltration H i := by
  have hs (x : Matrix ι ι ℝ) (hx : x ∈ linearLieSubalgebraBracketRadical H) :
      s.val * x * s.inv ∈ linearLieSubalgebraBracketRadical H := by
    have hx' := linearLieSubalgebraRadical_le H (linearLieSubalgebraBracketRadical_le H hx)
    exact (Submodule.sub_mem_iff_left _ hx).mp (hc x hx')
  refine commutator_mulVec_mem_of_lie (s := s) (V := radicalFiltration H (i + 1))
    (W := radicalFiltration H i) hH hu
    (fun _ hg _ h ↦ mulVec_mem_radicalFiltration hg h)
    (fun _ hg _ h ↦ mulVec_mem_radicalFiltration hg h) ?_ v hv
  intro x hx w hw
  have hm := (radicalFiltration H i).neg_mem (mem_radicalFiltration_succ.mp
    (mulVec_mem_radicalFiltration_of_conj hs hw) _ (hc x hx))
  rw [mulVec_mulVec, sub_mul, mul_assoc, Units.inv_val, mul_one, ← neg_mulVec, neg_sub] at hm
  exact hm

end Subgroup
