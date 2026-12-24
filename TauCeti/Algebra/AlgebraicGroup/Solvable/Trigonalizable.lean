/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Weight vectors of representations with commuting points

Let `H` be a reduced finite-type commutative Hopf algebra over an algebraically closed field `k`.
If the points of `H` act on a finite-dimensional comodule by pairwise-commuting operators, that
comodule has a nonzero weight vector: a joint eigenvector of the commuting operators spans a
point-stable line, and point separation promotes that line to a subcomodule, whose weight is
automatically a character.

This is the base case of the Lie--Kolchin induction, which reduces a connected solvable group to
its commutative quotient by the derived subgroup. The induction step, which is where connectedness
enters, is not proved here.

For a commutative group the hypothesis holds for every comodule at once. In that case the weight
vector exists without the reducedness and finite-type hypotheses, and every finite-dimensional
representation is trigonalizable: see `TauCeti.Comodule.hasNonzeroWeightVector_of_isCocomm` and
`TauCeti.Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_isCocomm` in
`TauCeti.Algebra.Coalgebra.Comodule.Weight.Cocommutative`.

## Main declarations

* `TauCeti.Comodule.hasNonzeroWeightVector_of_pairwise_commute`: commuting point actions produce a
  weight vector.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, Theorem 6.3.1.
* A. Borel, *Linear Algebraic Groups*, §10.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

open WithConv

universe u v w

noncomputable section

variable {k : Type u} {H : Type v} {M : Type w}
variable [Field k] [CommRing H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [Comodule k H M]

/-- If the base-valued points of a reduced finite-type commutative Hopf algebra over an
algebraically closed field act on a nonzero finite-dimensional comodule by pairwise-commuting
operators, then that comodule has a nonzero weight vector. -/
theorem hasNonzeroWeightVector_of_pairwise_commute
    [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    [FiniteDimensional k M] [Nontrivial M]
    (hcomm : Pairwise fun g h : WithConv (H →ₐ[k] k) ↦
      Commute (basePointsRepresentation (R := k) (H := H) M g)
        (basePointsRepresentation (R := k) (H := H) M h)) :
    HasNonzeroWeightVector k H M := by
  obtain ⟨chi, p, hrank, hact⟩ :=
    TauCeti.exists_unitHom_submodule_finrank_eq_one_of_pairwise_commute_of_isAlgClosed
      (basePointsRepresentation (R := k) (H := H) M) hcomm
  have hbot : p ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hrank
    exact absurd hrank (by norm_num)
  obtain ⟨v, hvp, hv⟩ := p.ne_bot_iff.mp hbot
  have hspan : (k ∙ v) = p :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v p).mpr hvp)
      ((finrank_span_singleton hv).trans hrank.symm)
  apply hasNonzeroWeightVector_of_basePointsRepresentation_stable p v hv hspan.symm
  intro g m hm
  exact hact g m hm ▸ p.smul_mem _ hm

end

end TauCeti.Comodule
