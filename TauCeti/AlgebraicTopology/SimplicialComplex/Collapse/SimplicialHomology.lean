/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Collapse preserves simplicial homology

Let `K` and `L` be abstract simplicial complexes on the same linearly ordered vertex type, so that
every vertex is kept, and suppose `K` collapses to `L` by a finite sequence of elementary
collapses of any dimension. Then the realizations of `L` and `K` are homotopy equivalent
(`PreAbstractSimplicialComplex.CollapsesTo.realizationHomotopyEquiv`): the inclusion of `|L|` into
`|K|` has the strong deformation retraction of the collapse as homotopy inverse. Comparing with
singular homology (`TauCeti.orderedSimplicialHomologyIsoSingularHomology`), the ordered simplicial
homology of `L` and of `K` agree in every degree and over every coefficient ring
(`PreAbstractSimplicialComplex.CollapsesTo.orderedSimplicialHomologyIso`).

Nothing is claimed about PL homeomorphism or dimension; a collapse changes both in general.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Proposition 6.14 (a sequence
  of collapses yields a strong deformation retraction, in particular a homotopy equivalence).
-/

public section

open CategoryTheory AbstractSimplicialComplex

noncomputable section

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} {K L : AbstractSimplicialComplex ι}

/-- **A collapse is a homotopy equivalence of realizations.** If the abstract complex `K`
collapses to the abstract complex `L`, the realization of `L` is homotopy equivalent to that of
`K`, through the inclusion of `|L|` into `|K|`. -/
def CollapsesTo.realizationHomotopyEquiv
    (h : CollapsesTo K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    ContinuousMap.HomotopyEquiv (Realization L) (Realization K) :=
  have hLK : L ≤ K := h.le
  have hex := h.exists_strong_deformation_retraction le_rfl
  let eL : Realization L ≃ₜ
      {x : Realization K | x.val.support ∈ L.toPreAbstractSimplicialComplex} :=
    (isClosedEmbedding_realizationMap hLK).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Set.ext fun x => mem_range_realizationMap hLK x))
  let eK : {x : Realization K | x.val.support ∈ K.toPreAbstractSimplicialComplex} ≃ₜ
      Realization K :=
    (Homeomorph.setCongr (Set.eq_univ_of_forall fun x => support_mem K x)).trans
      (Homeomorph.Set.univ _)
  eL.toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.ofDeformationRetraction
      (ContinuousMap.inclusion
        (s := {x : Realization K | x.val.support ∈ L.toPreAbstractSimplicialComplex})
        (t := {x : Realization K | x.val.support ∈ K.toPreAbstractSimplicialComplex})
        fun _ hx => h.le hx) hex.choose hex.choose_spec.1
      hex.choose_spec.2.homotopic.symm).trans eK.toHomotopyEquiv)

variable [LinearOrder ι]

/-- **A collapse preserves ordered simplicial homology.** If the abstract complex `K` collapses to
the abstract complex `L`, their ordered simplicial homology modules agree in every degree, over
any coefficient ring: both are the singular homology of homotopy equivalent realizations. -/
def CollapsesTo.orderedSimplicialHomologyIso
    (h : CollapsesTo K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (R : Type u) [Ring R] (n : ℕ) :
    (TauCeti.orderedSimplicialChainComplex L R).homology n ≅
      (TauCeti.orderedSimplicialChainComplex K R).homology n :=
  TauCeti.orderedSimplicialHomologyIsoSingularHomology L R n ≪≫
    h.realizationHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) n ≪≫
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R n).symm

end PreAbstractSimplicialComplex
