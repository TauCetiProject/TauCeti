/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Collapse as a homotopy equivalence

If `K` collapses to `L` by a finite sequence of elementary collapses of arbitrary dimension, the
inclusion of the polyhedron of `L` into the polyhedron of `K` is a homotopy equivalence
(`PreAbstractSimplicialComplex.CollapsesTo.homotopyEquiv`), with homotopy inverse the strong
deformation retraction of
`PreAbstractSimplicialComplex.CollapsesTo.exists_strong_deformation_retraction`.
In particular, deleting a vertex whose link is collapsible does not change the homotopy type of
the polyhedron.

The polyhedra are support-defined subsets of an ambient weak realization `A`, as in
`Collapse/Sequence.lean`; no finiteness is assumed. A collapse need not preserve the dimension,
and nothing is claimed about PL homeomorphism.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Proposition 6.14 (a sequence
  of collapses yields a strong deformation retraction, in particular a homotopy equivalence).
-/

public section

open AbstractSimplicialComplex

noncomputable section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {A : AbstractSimplicialComplex ι}

/-- **A collapse is a homotopy equivalence.** If `K` collapses to `L`, the inclusion of the
polyhedron of `L` into the polyhedron of `K`, both inside the realization of `A ≥ K`, is a homotopy
equivalence; its homotopy inverse is the strong deformation retraction of the collapse. -/
def CollapsesTo.homotopyEquiv (h : CollapsesTo K L) (hK : K ≤ A.toPreAbstractSimplicialComplex) :
    ContinuousMap.HomotopyEquiv {x : Realization A | x.val.support ∈ L}
      {x : Realization A | x.val.support ∈ K} :=
  have hex := h.exists_strong_deformation_retraction hK
  ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (ContinuousMap.inclusion fun _ hx => h.le hx) hex.choose hex.choose_spec.1
    hex.choose_spec.2.homotopic.symm

/-- The homotopy equivalence of a collapse is the inclusion of polyhedra. -/
@[simp]
theorem CollapsesTo.homotopyEquiv_toFun (h : CollapsesTo K L)
    (hK : K ≤ A.toPreAbstractSimplicialComplex) :
    (h.homotopyEquiv hK).toFun =
      ContinuousMap.inclusion (s := {x : Realization A | x.val.support ∈ L})
        (t := {x : Realization A | x.val.support ∈ K}) fun _ hx => h.le hx := by
  unfold CollapsesTo.homotopyEquiv
  exact ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun _ _ _ _

/-- Deleting a vertex whose link is collapsible does not change the homotopy type: the inclusion
of the polyhedron of `deletion K {v}` into the polyhedron of `K` is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_deletion_singleton_of_collapsible_link [DecidableEq ι] {v : ι}
    (h : Collapsible (link K {v})) (hK : K ≤ A.toPreAbstractSimplicialComplex) :
    Nonempty (ContinuousMap.HomotopyEquiv {x : Realization A | x.val.support ∈ deletion K {v}}
      {x : Realization A | x.val.support ∈ K}) :=
  ⟨(collapsesTo_deletion_vertex_of_collapsible_link h).homotopyEquiv hK⟩

end PreAbstractSimplicialComplex
