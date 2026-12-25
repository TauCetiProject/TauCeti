/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Stagewise
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Fibrewise weak homotopy equivalences and spectral sequences

Let `f` be a map over `B` between Serre fibrations `p : E ⟶ B` and `p' : E' ⟶ B`, and `S ⊆ B` a
subset. Then `f` is a weak homotopy equivalence from `p⁻¹(S)` to `p'⁻¹(S)` if and only if it is one
on the fibres over the points of `S` (`TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_iff`),
since the restrictions of `p` and `p'` over `S` are Serre fibrations. Applied to the skeleta of a
relative CW complex `C ⊆ B`, this shows that `f` induces an isomorphism of the spectral sequences of
the filtrations of singular chains by the preimages of the skeleta, with coefficients in any module
(`TauCeti.TopCat.isIso_filteredSpaceSpectralSequenceMap_preimageSkeleton`).

For coefficients in the ground ring, the comparison theorem
`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver` has a weaker hypothesis, isomorphisms on the
homology of the fibres over the centres of the cells.

## Main results

* `TauCeti.TopCat.isIso_filteredSpaceSpectralSequenceMap_preimageSkeleton`: a fibrewise weak
  homotopy equivalence of Serre fibrations induces an isomorphism of Serre spectral sequences with
  coefficients in any module.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.2 and
  Proposition 4.21.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 3.5.
-/

public section

open CategoryTheory AlgebraicTopology Set Topology Topology.RelCWComplex

universe u v

namespace TauCeti

namespace TopCat
/-- Let `f` be a map over `B` between Serre fibrations `p` and `p'`, with increasing filtrations
`X q = p⁻¹(S q)` and `X' q = p'⁻¹(S q)`. If `f` is a weak homotopy equivalence on the fibre over
every point of every `S q`, it induces an isomorphism of the spectral sequences of the filtered
singular chains with coefficients in any module `N`. -/
theorem isIso_filteredSpaceSpectralSequenceMap_preimage {E E' B : _root_.TopCat.{u}}
    {p : E ⟶ B} {p' : E' ⟶ B} (hp : serreFibrations p) (hp' : serreFibrations p')
    {f : E ⟶ E'} (hf : f ≫ p' = p) {S : ℤ → Set B}
    {X : ℤ → Set E} {X' : ℤ → Set E'} (hX : Monotone X) (hX' : Monotone X')
    (hg : ∀ q, MapsTo f (X q) (X' q)) (e : ∀ q, X q = p ⁻¹' S q)
    (e' : ∀ q, X' q = p' ⁻¹' S q)
    (hfib : ∀ q, ∀ b ∈ S q, (f.preimageMap hf {b}).hom.IsWeakHomotopyEquivalence)
    {R : Type v} [Ring R] (N : ModuleCat.{u} R) :
    IsIso (filteredSpaceSpectralSequenceMap N hX hX' f hg) := by
  refine isIso_filteredSpaceSpectralSequenceMap_of_isWeakHomotopyEquivalence _ _ f _ (fun q ↦ ?_) N
  have key {U : Set E} {V : Set E'} (hU : U = p ⁻¹' S q) (hV : V = p' ⁻¹' S q)
      (h : MapsTo f U V) :
      (⟨h.restrict, f.hom.continuous.restrict h⟩ : C(U, V)).IsWeakHomotopyEquivalence := by
    subst hU hV
    convert (isWeakHomotopyEquivalence_preimageMap_iff hp hp' hf).2 (hfib q) using 1
    exact ContinuousMap.ext fun x ↦ Subtype.ext (f.coe_preimageMap_apply hf (S q) x).symm
  exact key (e q) (e' q) _

/-- **A fibrewise weak homotopy equivalence of Serre fibrations induces an isomorphism of Serre
spectral sequences, with coefficients in any module.** Let `C ⊆ B` be a relative CW complex and `f`
a map over `B` between Serre fibrations `p` and `p'` which is a weak homotopy equivalence on the
fibres over the points of `C`. Then `f` induces an isomorphism of the spectral sequences of the
singular chains of `E` and `E'` with coefficients in `N`, filtered by the preimages of the skeleta
of `C`. -/
theorem isIso_filteredSpaceSpectralSequenceMap_preimageSkeleton {E E' B : _root_.TopCat.{u}}
    [T2Space B] {C D : Set B} [RelCWComplex C D]
    {p : E ⟶ B} {p' : E' ⟶ B} (hp : serreFibrations p)
    (hp' : serreFibrations p') {f : E ⟶ E'} (hf : f ≫ p' = p)
    (hfib : ∀ b ∈ C, (f.preimageMap hf {b}).hom.IsWeakHomotopyEquivalence) {R : Type v} [Ring R]
    (N : ModuleCat.{u} R) :
    IsIso (filteredSpaceSpectralSequenceMap N (monotone_preimageSkeleton (C := C) p)
      (monotone_preimageSkeleton (C := C) p') f
      (mapsTo_preimageSkeleton f fun x ↦ ConcreteCategory.congr_hom hf x)) := by
  exact isIso_filteredSpaceSpectralSequenceMap_preimage hp hp' hf
    (S := fun q ↦ skeletonLT C (q + 1).toNat)
    (monotone_preimageSkeleton (C := C) p) (monotone_preimageSkeleton (C := C) p')
    (mapsTo_preimageSkeleton f fun x ↦ ConcreteCategory.congr_hom hf x)
    (preimageSkeleton_def p) (preimageSkeleton_def p')
    (fun _ b hb ↦ hfib b (Subcomplex.subset_complex _ hb)) N

end TopCat

end TauCeti
