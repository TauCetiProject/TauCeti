/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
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

* `TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_iff`: a map of Serre fibrations is a weak
  homotopy equivalence over a subset of the base if and only if it is one on the fibres over its
  points.
* `TauCeti.isIso_filteredSpaceSpectralSequenceMap_of_isWeakHomotopyEquivalence`: a map of filtered
  spaces which is a weak homotopy equivalence on every stage induces an isomorphism of spectral
  sequences.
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

/-- **A stagewise weak homotopy equivalence induces an isomorphism of spectral sequences.** Let `g`
be a map which carries each stage `X q` of a filtered space into the stage `X' q` of another one. If
all its restrictions `X q → X' q` are weak homotopy equivalences, then `g` induces an isomorphism
of the spectral sequences of the filtrations of the singular chains with coefficients in any
module. -/
theorem isIso_filteredSpaceSpectralSequenceMap_of_isWeakHomotopyEquivalence {Y Y' : TopCat.{u}}
    {X : ℤ → Set Y} {X' : ℤ → Set Y'} (hX : Monotone X) (hX' : Monotone X') (g : Y ⟶ Y')
    (hg : ∀ q, MapsTo g (X q) (X' q))
    (h : ∀ q, (⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) {R : Type v} [Ring R] (N : ModuleCat.{u} R) :
    IsIso (filteredSpaceSpectralSequenceMap N hX hX' g hg) := by
  refine isIso_filteredSpaceSpectralSequenceMap N hX hX' g hg fun q n ↦ ?_
  -- Both components of the map of pairs `(X (q + 1), X q) ⟶ (X' (q + 1), X' q)` are restrictions
  -- of `g`, so the five lemma applies.
  have hfst : TopPair.Hom.fst (filteredSpaceStepMap hX hX' g hg (Int.le_add_one le_rfl)) =
      _root_.TopCat.ofHom ⟨(hg (q + 1)).restrict, g.hom.continuous.restrict (hg (q + 1))⟩ :=
    _root_.TopCat.ext fun x ↦ Subtype.ext (filteredSpaceStepMap_fst_apply hX hX' g hg _ x)
  have hsnd : TopPair.Hom.snd (filteredSpaceStepMap hX hX' g hg (Int.le_add_one le_rfl)) =
      _root_.TopCat.ofHom ⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :=
    _root_.TopCat.ext fun x ↦ Subtype.ext (filteredSpaceStepMap_snd_apply hX hX' g hg _ x)
  have h₁ (m : ℕ) := (h (q + 1)).isIso_singularHomologyMap N m
  have h₂ (m : ℕ) := (h q).isIso_singularHomologyMap N m
  rw [← hfst] at h₁
  rw [← hsnd] at h₂
  exact TopPair.isIso_singularHomologyMap_of_isIso N _ n (h₁ n) (h₂ n) (fun m _ ↦ h₁ m)
    fun m _ ↦ h₂ m

namespace TopCat

/-- **Weak homotopy equivalences over a subset of the base are detected on the fibres.** For a map
`f` over `B` between Serre fibrations `p : E ⟶ B` and `p' : E' ⟶ B` and a subset `S ⊆ B`, the map
`p⁻¹(S) ⟶ p'⁻¹(S)` induced by `f` is a weak homotopy equivalence if and only if `f` is one on the
fibre over every point of `S`. -/
theorem isWeakHomotopyEquivalence_preimageMap_iff {E E' B : _root_.TopCat.{u}} {p : E ⟶ B}
    {p' : E' ⟶ B} (hp : serreFibrations p) (hp' : serreFibrations p') {f : E ⟶ E'}
    (hf : f ≫ p' = p) {S : Set B} :
    (f.preimageMap hf S).hom.IsWeakHomotopyEquivalence ↔
      ∀ b ∈ S, (f.preimageMap hf {b}).hom.IsWeakHomotopyEquivalence := by
  let sq : CommSq (f.preimageMap hf S) (_root_.TopCat.ofHom (p.hom.restrictPreimage S))
      (_root_.TopCat.ofHom (p'.hom.restrictPreimage S)) (𝟙 (_root_.TopCat.of S)) :=
    ⟨_root_.TopCat.ext fun e ↦ Subtype.ext <|
      (congrArg p' (f.coe_preimageMap_apply hf S e)).trans (ConcreteCategory.congr_hom hf e.val)⟩
  rw [isWeakHomotopyEquivalence_iff_forall_fiberMap (mem_serreFibrations_restrictPreimage hp S)
    (mem_serreFibrations_restrictPreimage hp' S) sq .id, Subtype.forall]
  refine forall₂_congr fun b hb ↦ ?_
  -- The fibres of the restrictions over `b` are those of `p` and `p'`.
  refine Iff.trans (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff
    (p.hom.preimageSingletonHomeomorphFiber hb)
    (p'.hom.preimageSingletonHomeomorphFiber hb).symm (sq.fiberMap ⟨b, hb⟩).hom).symm
      (iff_of_eq (congrArg _ ?_))
  refine ContinuousMap.ext fun e ↦ Subtype.ext ?_
  refine (p'.hom.coe_preimageSingletonHomeomorphFiber_symm_apply hb _).trans ?_
  refine (congrArg Subtype.val (sq.fiberMap_apply_coe ⟨b, hb⟩ _)).trans ?_
  rw [_root_.TopCat.Hom.coe_preimageMap_apply]
  refine Eq.trans (congrArg f ?_) (f.coe_preimageMap_apply hf {b} e).symm
  exact p.hom.coe_coe_preimageSingletonHomeomorphFiber_apply hb e

/-- **A fibrewise weak homotopy equivalence of Serre fibrations induces an isomorphism of Serre
spectral sequences, with coefficients in any module.** Let `C ⊆ B` be a relative CW complex and `f`
a map over `B` between Serre fibrations `p` and `p'` which is a weak homotopy equivalence on the
fibres over the points of `C`. Then `f` induces an isomorphism of the spectral sequences of the
singular chains of `E` and `E'` with coefficients in `N`, filtered by the preimages of the skeleta
of `C`. -/
theorem isIso_filteredSpaceSpectralSequenceMap_preimageSkeleton {E E' B : _root_.TopCat.{u}}
    [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B} {p' : E' ⟶ B} (hp : serreFibrations p)
    (hp' : serreFibrations p') {f : E ⟶ E'} (hf : f ≫ p' = p)
    (hfib : ∀ b ∈ C, (f.preimageMap hf {b}).hom.IsWeakHomotopyEquivalence) {R : Type v} [Ring R]
    (N : ModuleCat.{u} R) :
    IsIso (filteredSpaceSpectralSequenceMap N (monotone_preimageSkeleton (C := C) p)
      (monotone_preimageSkeleton (C := C) p') f
      (mapsTo_preimageSkeleton f fun x ↦ ConcreteCategory.congr_hom hf x)) := by
  refine isIso_filteredSpaceSpectralSequenceMap_of_isWeakHomotopyEquivalence _ _ f _ (fun q ↦ ?_) N
  -- The stage `q` is the preimage of a skeleton of `C`.
  have key {S : Set B} (hS : S ⊆ C) {X : Set E} {X' : Set E'} (hX : X = p ⁻¹' S)
      (hX' : X' = p' ⁻¹' S) (hfX : MapsTo f X X') :
      (⟨hfX.restrict, f.hom.continuous.restrict hfX⟩ :
        C(X, X')).IsWeakHomotopyEquivalence := by
    subst hX hX'
    convert (isWeakHomotopyEquivalence_preimageMap_iff hp hp' hf).2 fun b hb ↦ hfib b (hS hb)
      using 1
    exact ContinuousMap.ext fun e ↦ Subtype.ext (f.coe_preimageMap_apply hf S e).symm
  exact key (Subcomplex.subset_complex _) (preimageSkeleton_def p q) (preimageSkeleton_def p' q) _

end TopCat

end TauCeti
