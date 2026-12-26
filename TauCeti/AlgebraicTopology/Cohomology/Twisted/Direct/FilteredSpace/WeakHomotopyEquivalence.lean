/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FilteredSpace.SpectralSequence
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences of filtered spaces and cochains with local coefficients

Let `g : Y ⟶ Y'` carry each member `X q` of a family of subsets of `Y`, `q : ℤ`, into `X' q ⊆ Y'`,
and let `L` be a local coefficient system on `Y'`, `K` one on `Y` and `η : g*L ⟶ K`. The filtrations
of `C*(Y'; L)` and `C*(Y; K)` by the cochains vanishing on `X' q` and `X q` are compared by `g` and
`η`. The stages use a global isomorphism `η`. For quotients and the spectral sequence only the
restrictions to the relevant stages need be isomorphisms. On a quotient the comparison is a
quasi-isomorphism when the
restrictions `X a ⟶ X' a` and `X b ⟶ X' b` of `g` are weak homotopy equivalences
(`TauCeti.LocalCoefficientSystem.quasiIso_cochainFiltrationCokernelMap`); nothing is assumed about
`g` itself. So if all restrictions are weak homotopy equivalences, the morphism of spectral
sequences is an isomorphism from the first page on. If `g` is a weak homotopy equivalence as well,
the comparison is a quasi-isomorphism on the stages
(`TauCeti.LocalCoefficientSystem.quasiIso_cochainFiltrationMap`).

This applies to a filtered CW approximation of a filtered space, with the pulled back local system.
The quotients and stages are cochain complexes of pairs, so the results follow from the invariance
`TopPair.quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence` of relative cochains with
local coefficients under weak equivalences of pairs. The fibres of the local systems lie in the
universe of the spaces, as they do there.

## Main results

* `TauCeti.LocalCoefficientSystem.quasiIso_cochainFiltrationCokernelMap`: the quotients.
* `TauCeti.LocalCoefficientSystem.quasiIso_cochainFiltrationMap`: the stages.
* `isIso_cochainFiltrationSpectralSequenceMap_hom_f_of_isWeakHomotopyEquivalence`:
  the spectral sequences.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.21 and
  Section 3.H.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Chapter 5.
-/

public section

open CategoryTheory HomologicalComplex

universe u v

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y Y' : TopCat.{v}} {X : ℤ → Set Y} {X' : ℤ → Set Y'}
  (g : Y ⟶ Y') {K : LocalCoefficientSystem.{u, v, v} R Y}
  {L : LocalCoefficientSystem.{u, v, v} R Y'} (η : (pullback g.hom).obj L ⟶ K)

/-- **The stages.** If `g : Y ⟶ Y'` and its restriction `X q ⟶ X' q` are weak homotopy equivalences
and `η` is an isomorphism, the map from the stage at `q` of the filtration of `C*(Y'; L)` to that of
`C*(Y; K)` is a quasi-isomorphism. -/
theorem quasiIso_cochainFiltrationMap [IsIso η] (hgw : g.hom.IsWeakHomotopyEquivalence) {q : ℤ}
    (hg : Set.MapsTo g (X q) (X' q))
    (hq : (⟨hg.restrict, g.hom.continuous.restrict hg⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) :
    QuasiIso (cochainFiltrationMap q g hg η) := by
  have := TopPair.quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence
    (TopPair.ofSubsetMap g hg) L (by rwa [TopPair.ofSubsetMap_fst])
    ((congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (TopPair.ofSubsetMap_snd_apply g hg x))).mpr hq)
  rw [(Iso.eq_comp_inv _).2 (cochainFiltrationMap_comp_cochainFiltrationIso_hom q g hg η)]
  infer_instance

/-- **The quotients.** For `X a ⊆ X b` and `X' a ⊆ X' b`, if the two restrictions of `g` are
weak homotopy equivalences and `η` restricts to an isomorphism on `X b`, the map from the quotient
of stage `a` by the stage at `b` of the filtration of `C*(Y'; L)` to that of `C*(Y; K)` is a
quasi-isomorphism.
The map `g` itself need not be a weak homotopy equivalence. -/
theorem quasiIso_cochainFiltrationCokernelMap {a b : ℤ}
    (hga : Set.MapsTo g (X a) (X' a)) (hgb : Set.MapsTo g (X b) (X' b))
    (hX : X a ⊆ X b) (hX' : X' a ⊆ X' b)
    [IsIso (pullbackSquareMap
      (TopPair.ofInclusionRestrictMap_fst_comp_ofSubset_map hX hX' g hga hgb) η)]
    (ha : (⟨hga.restrict, g.hom.continuous.restrict hga⟩ :
      C(X a, X' a)).IsWeakHomotopyEquivalence)
    (hb : (⟨hgb.restrict, g.hom.continuous.restrict hgb⟩ :
      C(X b, X' b)).IsWeakHomotopyEquivalence) :
    QuasiIso (cochainFiltrationCokernelMap g hga hgb η hX hX') := by
  have := TopPair.quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence
    (TopPair.ofInclusionRestrictMap hX hX' g hga hgb) ((TopPair.ofSubset (X' b)).subspaceSystem L)
    ((congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (TopPair.ofInclusionRestrictMap_fst_apply hX hX' g hga hgb x))).mpr hb)
    ((congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (TopPair.ofInclusionRestrictMap_snd_apply hX hX' g hga hgb x))).mpr ha)
  rw [(Iso.eq_comp_inv _).2
    (cochainFiltrationCokernelMap_comp_cochainFiltrationCokernelIso_hom g hga hgb η hX hX')]
  infer_instance

variable (hg : ∀ q, Set.MapsTo g (X q) (X' q)) (hX : Monotone X) (hX' : Monotone X')

/-- **Stagewise weak homotopy equivalences and the spectral sequence.** If every restriction
`X q ⟶ X' q` of `g` is a weak homotopy equivalence and `η` restricts to an isomorphism on each
`X q`, the morphism of
spectral sequences over `g` and `η` is an isomorphism on every object of every page `r ≥ 1`. -/
theorem isIso_cochainFiltrationSpectralSequenceMap_hom_f_of_isWeakHomotopyEquivalence
    [∀ p : ℤ, IsIso (pullbackSquareMap
      (TopPair.ofInclusionRestrictMap_fst_comp_ofSubset_map (hX (show p - 1 ≤ p by lia))
        (hX' (by lia)) g (hg _) (hg _)) η)]
    (h : ∀ q, (⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((cochainFiltrationSpectralSequenceMap g hg η hX hX').hom r hr).f pq) :=
  -- The stage restrictions agree definitionally with the ambient maps of the nested pairs.
  isIso_cochainFiltrationSpectralSequenceMap_hom_f g hg η hX hX'
    (fun p ↦ quasiIso_cochainFiltrationCokernelMap g η (hg (p - 1)) (hg p)
      (hX (by lia)) (hX' (by lia)) (h _) (h p)) r hr pq

end TauCeti.LocalCoefficientSystem
