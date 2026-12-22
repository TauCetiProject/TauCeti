/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
import TauCeti.AlgebraicTopology.Homotopy.CellularWhitehead
import TauCeti.AlgebraicTopology.Singular.Fibration.PullbackHomotopic
import TauCeti.Topology.Category.TopCat.Pullback

/-!
# Comparison of Serre spectral sequences over different bases

Let `B` and `B'` be CW complexes, `p : E ⟶ B` and `p' : E' ⟶ B'` Serre fibrations and `f : E ⟶ E'` a
map over a cellular map `g : B ⟶ B'`. This file proves that if `g` is a weak homotopy equivalence
and `f` induces isomorphisms on the homology of the fibres over the centres of the cells of `B`,
then the morphism of Serre spectral sequences `TauCeti.TopCat.serreSpectralSequenceMap` induced by
`f` is an isomorphism on every page from the classical second page on
(`TauCeti.TopCat.isIso_serreSpectralSequenceMap_hom_of_isWeakHomotopyEquivalence`). In the numbering
of the library, in which the first page is page `2`, these are the pages `r ≥ 3`. One cannot expect
more: the first page depends on the cells of the base, so it is not invariant under homotopy
equivalences.

The map `f` factors through the pullback `B ×_{B'} E'`. The first factor is a map over `B`, to which
the comparison theorem over a fixed base `TauCeti.TopCat.isIso_serreSpectralSequenceMapOver`
applies. The second is the base change of `p'` along `g`
(`TauCeti.TopCat.isIso_serreSpectralSequenceMap_hom_of_isPullback`). By Whitehead's theorem and
cellular approximation `g` has a cellular homotopy inverse, with homotopies which raise the skeletal
filtrations by one, so the base change theorem for filtered homotopy equivalences
`TauCeti.TopCat.isIso_filteredSpaceSpectralSequenceMap_hom_of_isPullback` gives the isomorphism.

No identification of the second page with the homology of the base with coefficients in the homology
of the fibres is used. The spaces may lie in any universe, and the coefficients are a
ring in the universe of the spaces.

## Main results

* `TauCeti.TopCat.isIso_serreSpectralSequenceMap_hom_of_isPullback`: base change along a cellular
  weak homotopy equivalence induces isomorphisms from the classical second page on.
* `TauCeti.TopCat.isIso_serreSpectralSequenceMap_hom_of_isWeakHomotopyEquivalence`: so does every
  map of Serre fibrations over such a map which is a homology isomorphism on fibres.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2 and Section 5.1 (the Leray–Serre spectral sequence and its naturality).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

open CategoryTheory Set Topology Topology.RelCWComplex AlgebraicTopology

universe u

namespace TauCeti.TopCat

variable {E E' B B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] [CWComplex (univ : Set B)]
  [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}

/-- A homotopy carrying `skeletonLT univ n` into `skeletonLT univ (n + 1)` for every `n` raises the
filtration by the skeleta, indexed as in `TauCeti.preimageSkeleton`, by one. -/
private lemma mem_skeletonLT_toNat_add_one {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {H : unitInterval × X → X}
    (hH : ∀ (n : ℕ) t x, x ∈ skeletonLT (univ : Set X) n →
      H (t, x) ∈ skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞))
    (q : ℤ) (t : unitInterval) (x : X)
    (hx : x ∈ (skeletonLT (univ : Set X) ((q + 1).toNat : ℕ∞) : Set X)) :
    H (t, x) ∈ (skeletonLT (univ : Set X) ((q + 1 + 1).toNat : ℕ∞) : Set X) := by
  obtain hq | hq := lt_or_ge (q + 1) 0
  · -- Below degree zero the filtration is empty.
    rw [Int.toNat_of_nonpos hq.le, Nat.cast_zero, skeletonLT_zero_eq_base] at hx
    exact hx.elim
  · rw [show (q + 1 + 1).toNat = (q + 1).toNat + 1 by lia]
    exact hH _ t x hx

/-- **Base change along a cellular weak homotopy equivalence.** Let `E` be the pullback of a Serre
fibration `p' : E' ⟶ B'` along a cellular map `g : B ⟶ B'` of CW complexes which is a weak homotopy
equivalence. Then the morphism of Serre spectral sequences induced by `f : E ⟶ E'` is an isomorphism
on every page `r ≥ 3`, that is from the classical second page on. -/
theorem isIso_serreSpectralSequenceMap_hom_of_isPullback (hp' : serreFibrations p')
    (sq : IsPullback f p p' g) (hgw : g.hom.IsWeakHomotopyEquivalence)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT (univ : Set B) n) (skeletonLT (univ : Set B') n))
    (R : Type u) [Ring R] (r : ℤ) (hr : 3 ≤ r) :
    IsIso ((serreSpectralSequenceMap (univ : Set B) (univ : Set B') R sq.w hg).hom r
      (by lia)) := by
  obtain ⟨k, H, K, hk, hH, hK⟩ := hgw.exists_homotopyInverse_mapsTo_skeletonLT hg
  -- Pass to the filtrations written as preimages of the skeleta, indexed by the integers.
  exact isIso_filteredSpaceSpectralSequenceMap_hom_congr
    (funext fun q ↦ (preimageSkeleton_def p q).symm)
    (funext fun q ↦ (preimageSkeleton_def p' q).symm) r _ <|
    isIso_filteredSpaceSpectralSequenceMap_hom_of_isPullback (ModuleCat.of R R)
      (monotone_skeletonLT_toNat (univ : Set B))
      (monotone_skeletonLT_toNat (univ : Set B')) hp' sq
      (fun q ↦ hg _) (k := _root_.TopCat.ofHom k) (fun q ↦ hk _) H K 1
      (mem_skeletonLT_toNat_add_one hH) (mem_skeletonLT_toNat_add_one hK) r (by lia) (by lia)

/-- **The comparison theorem for Serre spectral sequences over different bases.** Let `p : E ⟶ B`
and `p' : E' ⟶ B'` be Serre fibrations over CW complexes and `f : E ⟶ E'` a map over a cellular map
`g : B ⟶ B'`. If `g` is a weak homotopy equivalence, and `f` induces isomorphisms on the homology
`Hq(-; R)` of the fibres over the centres of the cells of `B`, then the morphism of Serre spectral
sequences induced by `f` is an isomorphism on every page `r ≥ 3`, that is from the classical second
page on. -/
theorem isIso_serreSpectralSequenceMap_hom_of_isWeakHomotopyEquivalence (hp : serreFibrations p)
    (hp' : serreFibrations p') (sq : CommSq f p p' g) (hgw : g.hom.IsWeakHomotopyEquivalence)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT (univ : Set B) n) (skeletonLT (univ : Set B') n))
    (R : Type u) [Ring R]
    (hfib : ∀ k (j : cell (univ : Set B) k) (q : ℕ), IsIso (((singularHomologyFunctor
      (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map (sq.fiberMap (map k j 0))))
    (r : ℤ) (hr : 3 ≤ r) :
    IsIso ((serreSpectralSequenceMap (univ : Set B) (univ : Set B') R sq.w hg).hom r
      (by lia)) := by
  -- Factor `f` through the pullback of `p'` along `g`.
  let l : E ⟶ _root_.TopCat.of {x : B × E' // g x.1 = p' x.2} :=
    _root_.TopCat.ofHom ⟨fun e ↦ ⟨(p e, f e), (ConcreteCategory.congr_hom sq.w e).symm⟩,
      by fun_prop⟩
  have hl : l ≫ _root_.TopCat.pullbackFst g p' = p := by ext; rfl
  have hlf : l ≫ _root_.TopCat.pullbackSnd g p' = f := by ext; rfl
  have h₁ : IsIso (serreSpectralSequenceMapOver (univ : Set B) R hl) := by
    refine isIso_serreSpectralSequenceMapOver hp (mem_serreFibrations_pullbackFst hp' g) R hl
      fun k j q ↦ ?_
    have e : l.preimageMap hl {map k j 0} =
        sq.fiberMap (map k j 0) ≫ (p'.fiberPullbackFstIso g (map k j 0)).inv := by
      rw [Iso.eq_comp_inv]
      ext x
      exact (TopCat.Hom.fiberPullbackFstIso_hom_apply_coe p' g _ _).trans
        ((congrArg (fun y : _root_.TopCat.of {x : B × E' // g x.1 = p' x.2} ↦ y.val.2)
          (l.coe_preimageMap_apply hl _ x)).trans (sq.fiberMap_apply_coe _ x).symm)
    have := hfib k j q
    rw [e, Functor.map_comp]
    infer_instance
  have h₂ := isIso_serreSpectralSequenceMap_hom_of_isPullback hp'
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p') hgw hg R r hr
  have e : serreSpectralSequenceMap (univ : Set B) (univ : Set B') R sq.w hg =
      serreSpectralSequenceMapOver (univ : Set B) R hl ≫
        serreSpectralSequenceMap (univ : Set B) (univ : Set B') R
          (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p').w hg := by
    simp only [serreSpectralSequenceMapOver, serreSpectralSequenceMap]
    rw [← filteredSpaceSpectralSequenceMap_comp]
    · simp only [hlf]
    · exact mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
        (by rw [hlf, ← _root_.TopCat.coe_comp, sq.w, _root_.TopCat.coe_comp]) hg
  rw [e, SpectralSequence.comp_hom]
  infer_instance

end TauCeti.TopCat
