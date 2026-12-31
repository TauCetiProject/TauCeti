/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
public import TauCeti.Order.Orthomodular.Basic

/-!
# Orthomodularity of the projection lattice of a von Neumann algebra

For any concrete von Neumann algebra `M` acting on a complex Hilbert space `H`, the complete
ortholattice `M.Projection` of orthogonal projections in `M` satisfies the orthomodular law
`p ⊔ (q ⊓ pᶜ) = q` for `p ≤ q`, and therefore carries a canonical
`TauCeti.SigmaOrthomodularPoset` instance.

## References

* G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1983.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002.
-/

public section

namespace VonNeumannAlgebra.Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- If `p ≤ q` in `M.Projection` and `q ⊓ pᶜ = ⊥`, then `p = q`. -/
theorem _root_.LE.le.projection_eq_of_inf_compl_eq_bot {p q : M.Projection} (hpq : p ≤ q)
    (h : q ⊓ pᶜ = ⊥) : p = q := by
  have hinf : (p : H →L[ℂ] H).rangeᗮ ⊓ (q : H →L[ℂ] H).range = ⊥ := by
    have h' := congrArg (fun r : M.Projection ↦ r.closedRange.toSubmodule) h
    simp only [closedRange_inf, closedRange_compl, closedRange_bot,
      ClosedSubmodule.toSubmodule_inf, ClosedSubmodule.toSubmodule_bot,
      ClosedSubmodule.toSubmodule_orthogonal_eq, toSubmodule_closedRange] at h'
    rwa [inf_comm] at h'
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (le_iff_range_le.mp hpq)
  rw [hinf, sup_bot_eq, ← toSubmodule_closedRange p, ← toSubmodule_closedRange q] at hsup
  exact closedRange_injective (ClosedSubmodule.toSubmodule_injective hsup)

/-- The projection lattice `M.Projection` of a concrete von Neumann algebra is a
σ-orthomodular poset. -/
noncomputable instance instSigmaOrthomodularPoset :
    TauCeti.SigmaOrthomodularPoset M.Projection where
  compl_compl := compl_compl
  compl_anti := fun h ↦ compl_le_compl_iff.2 h
  isLUB_pair_compl p := by
    simpa only [sup_compl_eq_top] using (isLUB_pair (a := p) (b := pᶜ))
  exists_isLUB_pair_of_isOrtho {p q} _ := ⟨p ⊔ q, isLUB_pair⟩
  eq_of_le_of_isGLB_compl_bot {p q} hpq hbot :=
    hpq.projection_eq_of_inf_compl_eq_bot (isGLB_pair.unique hbot)
  exists_isLUB_range_of_pairwise_isOrtho q _ := ⟨⨆ n, q n, isLUB_iSup⟩

/-- **Orthomodular law** for projections in a concrete von Neumann algebra. -/
theorem _root_.LE.le.projection_orthomodular {p q : M.Projection} (hpq : p ≤ q) :
    p ⊔ (q ⊓ pᶜ) = q :=
  isLUB_pair.unique (hpq.isLUB_of_le_of_isGLB_compl isGLB_pair)

end VonNeumannAlgebra.Projection
