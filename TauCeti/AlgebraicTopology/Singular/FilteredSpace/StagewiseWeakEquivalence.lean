/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence

/-!
# Maps of filtered spaces which are weak homotopy equivalences on every stage

Let `Y` and `Y'` be spaces with increasing families `X q` and `X' q` of subspaces, `q : ℤ`, and let
`g : Y ⟶ Y'` be a map which carries `X q` into `X' q` by a weak homotopy equivalence for every `q`.
For `a ≤ b` the map of pairs `(X b, X a) ⟶ (X' b, X' a)` is then a weak homotopy equivalence on both
components, so it induces isomorphisms on relative homology and cohomology, with constant
coefficients and, for cohomology, with coefficients in a local system. Hence `g` induces an
isomorphism of the cohomology spectral sequences of the filtered spaces from the first page on.

For example, `g` can be the map of a filtered CW approximation (`TauCeti.FilteredCWApproximation`),
which has this property by `TauCeti.FilteredCWApproximation.isWeakHomotopyEquivalence_restrict`.
Then the relative cohomology and the spectral sequence of any increasing family of subspaces which
is constant below some index are those of a CW complex filtered by subcomplexes.

## Main results

* `TauCeti.isWeakHomotopyEquivalence_fst_filteredSpaceStepMap` and
  `TauCeti.isWeakHomotopyEquivalence_snd_filteredSpaceStepMap`: the two components of the map of
  pairs `(X b, X a) ⟶ (X' b, X' a)`.
* `TauCeti.isIso_singularHomologyMap_filteredSpaceStepMap`,
  `TauCeti.isIso_singularCohomologyMap_filteredSpaceStepMap` and
  `TauCeti.isIso_directCohomologyMap_filteredSpaceStepMap`: the isomorphisms on relative homology,
  on relative cohomology, and on relative cohomology with local coefficients.
* `TauCeti.isIso_filteredSpaceCohomologySpectralSequenceMap_hom_f_of_isWeakHomotopyEquivalence`: the
  isomorphism of cohomology spectral sequences.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.21.
-/

public section

open CategoryTheory Set

universe u v

namespace TauCeti

variable {Y Y' : TopCat.{u}} {X : ℤ → Set Y} {X' : ℤ → Set Y'} (hX : Monotone X)
  (hX' : Monotone X') (g : Y ⟶ Y') (hg : ∀ q, MapsTo g (X q) (X' q))

/-- If `g` restricts to a weak homotopy equivalence `X b → X' b`, the map of pairs
`(X b, X a) ⟶ (X' b, X' a)` is a weak homotopy equivalence on the ambient spaces. -/
theorem isWeakHomotopyEquivalence_fst_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (h : (⟨(hg b).restrict, g.hom.continuous.restrict (hg b)⟩ :
      C(X b, X' b)).IsWeakHomotopyEquivalence) :
    (TopPair.Hom.fst (filteredSpaceStepMap hX hX' g hg hab)).hom.IsWeakHomotopyEquivalence :=
  (congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
    Subtype.ext (filteredSpaceStepMap_fst_apply _ hX' _ hg hab x))).mpr h

/-- If `g` restricts to a weak homotopy equivalence `X a → X' a`, the map of pairs
`(X b, X a) ⟶ (X' b, X' a)` is a weak homotopy equivalence on the subspaces. -/
theorem isWeakHomotopyEquivalence_snd_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (h : (⟨(hg a).restrict, g.hom.continuous.restrict (hg a)⟩ :
      C(X a, X' a)).IsWeakHomotopyEquivalence) :
    (TopPair.Hom.snd (filteredSpaceStepMap hX hX' g hg hab)).hom.IsWeakHomotopyEquivalence :=
  (congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
    Subtype.ext (filteredSpaceStepMap_snd_apply _ hX' _ hg hab x))).mpr h

variable (h : ∀ q, (⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :
    C(X q, X' q)).IsWeakHomotopyEquivalence)
variable {S : Type v} [Ring S] (R : ModuleCat.{u} S)
include h

/-- A map which is a weak homotopy equivalence on every stage induces isomorphisms
`Hₙ(X b, X a) ≅ Hₙ(X' b, X' a)`, with coefficients in any module. -/
theorem isIso_singularHomologyMap_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (filteredSpaceStepMap hX hX' g hg hab) R n) :=
  TopPair.isIso_singularHomologyMap_of_isWeakHomotopyEquivalence _
    (isWeakHomotopyEquivalence_fst_filteredSpaceStepMap hX hX' g hg hab (h b))
    (isWeakHomotopyEquivalence_snd_filteredSpaceStepMap hX hX' g hg hab (h a)) R n

variable (k : Type*) [Ring k] [Linear k (ModuleCat.{u} S)] (M : ModuleCat.{u} S)

/-- A map which is a weak homotopy equivalence on every stage induces isomorphisms
`Hⁿ(X' b, X' a) ≅ Hⁿ(X b, X a)`, for any chain coefficients `R` and values in any module `M`. -/
theorem isIso_singularCohomologyMap_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (filteredSpaceStepMap hX hX' g hg hab) n) :=
  TopPair.isIso_singularCohomologyMap_of_forall_isIso _
    ((isWeakHomotopyEquivalence_fst_filteredSpaceStepMap hX hX' g hg hab
      (h b)).isIso_singularCohomologyMap R k M)
    ((isWeakHomotopyEquivalence_snd_filteredSpaceStepMap hX hX' g hg hab
      (h a)).isIso_singularCohomologyMap R k M) n

/-- **A stagewise weak homotopy equivalence induces an isomorphism of cohomology spectral
sequences**, on every object of every page `r ≥ 1`. -/
theorem isIso_filteredSpaceCohomologySpectralSequenceMap_hom_f_of_isWeakHomotopyEquivalence
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((filteredSpaceCohomologySpectralSequenceMap R k M g hg hX hX').hom r hr).f pq) :=
  isIso_filteredSpaceCohomologySpectralSequenceMap_hom_f R k M _ hg _ hX'
    (fun _ n ↦ isIso_singularCohomologyMap_filteredSpaceStepMap hX hX' g hg h R k M _ n) r hr pq

/-- A map which is a weak homotopy equivalence on every stage induces isomorphisms
`Hⁿ(X' b, X' a; L) ≅ Hⁿ(X b, X a; g⁎L)` on relative cohomology with coefficients in a local system
`L` of modules on `X' b`. -/
theorem isIso_directCohomologyMap_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (L : LocalCoefficientSystem.{v, u, u} S (TopPair.ofInclusion (hX' hab)).fst)
    (n : ℕ) :
    IsIso (TopPair.directCohomologyMap (filteredSpaceStepMap hX hX' g hg hab) L n) :=
  TopPair.isIso_directCohomologyMap_of_isWeakHomotopyEquivalence _ L
    (isWeakHomotopyEquivalence_fst_filteredSpaceStepMap hX hX' g hg hab (h b))
    (isWeakHomotopyEquivalence_snd_filteredSpaceStepMap hX hX' g hg hab (h a)) n

end TauCeti
