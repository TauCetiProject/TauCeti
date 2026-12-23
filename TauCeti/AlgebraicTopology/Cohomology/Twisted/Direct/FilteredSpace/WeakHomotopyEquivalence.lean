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
and let `L` be a local coefficient system on `Y'`, `K` one on `Y` and `η : g*L ≅ K`. The filtrations
of `C*(Y'; L)` and `C*(Y; K)` by the cochains vanishing on `X' q` and `X q` are compared by `g` and
`η`. On the quotient of the stages at `a ≤ b` this comparison is a quasi-isomorphism as soon as the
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
* `TauCeti.LocalCoefficientSystem.quasiIso_extendMap_cochainComplexPullbackMap`: all cochains.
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
  (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q)) {K : LocalCoefficientSystem.{u, v, v} R Y}
  {L : LocalCoefficientSystem.{u, v, v} R Y'} (η : (pullback g.hom).obj L ⟶ K) [IsIso η]

/-- **The total complexes.** A weak homotopy equivalence `g : Y ⟶ Y'` and an isomorphism `g*L ≅ K`
induce a quasi-isomorphism `C*(Y'; L) ⟶ C*(Y; K)` of the filtered complexes, whose cochains are
reindexed along `ℕ ⊆ ℤ`. -/
theorem quasiIso_extendMap_cochainComplexPullbackMap (hgw : g.hom.IsWeakHomotopyEquivalence) :
    QuasiIso (extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat) := by
  have := hgw.quasiIso_cochainComplexPullback L
  infer_instance

/-- **The stages.** If `g : Y ⟶ Y'` and its restriction `X q ⟶ X' q` are weak homotopy equivalences
and `η` is an isomorphism, the map from the stage at `q` of the filtration of `C*(Y'; L)` to that of
`C*(Y; K)` is a quasi-isomorphism. -/
theorem quasiIso_cochainFiltrationMap (hgw : g.hom.IsWeakHomotopyEquivalence) {q : ℤ}
    (hq : (⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) :
    QuasiIso (cochainFiltrationMap g hg η q) := by
  have := TopPair.quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence
    (TopPair.ofSubsetMap g (hg q)) L (by rwa [TopPair.ofSubsetMap_fst])
    ((congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (TopPair.ofSubsetMap_snd_apply g (hg q) x))).mpr hq)
  rw [(Iso.eq_comp_inv _).2 (cochainFiltrationMap_comp_cochainFiltrationIso_hom g hg η q)]
  infer_instance

variable (hX : Monotone X) (hX' : Monotone X')

/-- **The quotients.** For `a ≤ b`, if the restrictions `X a ⟶ X' a` and `X b ⟶ X' b` of `g` are
weak homotopy equivalences and `η` is an isomorphism, the map from the quotient of the stage at `a`
by the stage at `b` of the filtration of `C*(Y'; L)` to that of `C*(Y; K)` is a quasi-isomorphism.
The map `g` itself need not be a weak homotopy equivalence. -/
theorem quasiIso_cochainFiltrationCokernelMap {a b : ℤ} (hab : a ≤ b)
    (ha : (⟨(hg a).restrict, g.hom.continuous.restrict (hg a)⟩ :
      C(X a, X' a)).IsWeakHomotopyEquivalence)
    (hb : (⟨(hg b).restrict, g.hom.continuous.restrict (hg b)⟩ :
      C(X b, X' b)).IsWeakHomotopyEquivalence) :
    QuasiIso (cochainFiltrationCokernelMap g hg η hX hX' hab) := by
  have := TopPair.quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence
    (filteredSpaceStepMap hX hX' g hg hab) ((TopPair.ofSubset (X' b)).subspaceSystem L)
    ((congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (filteredSpaceStepMap_fst_apply hX hX' g hg hab x))).mpr hb)
    ((congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
      Subtype.ext (filteredSpaceStepMap_snd_apply hX hX' g hg hab x))).mpr ha)
  rw [(Iso.eq_comp_inv _).2
    (cochainFiltrationCokernelMap_comp_cochainFiltrationCokernelIso_hom g hg η hX hX' hab)]
  infer_instance

/-- **Stagewise weak homotopy equivalences and the spectral sequence.** If every restriction
`X q ⟶ X' q` of `g` is a weak homotopy equivalence and `η` is an isomorphism, the morphism of
spectral sequences over `g` and `η` is an isomorphism on every object of every page `r ≥ 1`. -/
theorem isIso_cochainFiltrationSpectralSequenceMap_hom_f_of_isWeakHomotopyEquivalence
    (h : ∀ q, (⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((cochainFiltrationSpectralSequenceMap g hg η hX hX').hom r hr).f pq) :=
  isIso_cochainFiltrationSpectralSequenceMap_hom_f g hg η hX hX'
    (fun p ↦ quasiIso_cochainFiltrationCokernelMap g hg η hX hX' (by lia) (h _) (h p)) r hr pq

end TauCeti.LocalCoefficientSystem
