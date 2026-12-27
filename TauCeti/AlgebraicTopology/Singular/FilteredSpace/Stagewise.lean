/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Stagewise weak equivalences of filtered spaces

A weak equivalence on each stage gives an isomorphism on the relative homology of consecutive
stages and hence on the spectral sequence.
-/

public section

open CategoryTheory AlgebraicTopology Set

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
  -- of `g`, so we can use weak equivalence invariance for pairs.
  have hfst : TopPair.Hom.fst (filteredSpaceStepMap hX hX' g hg (Int.le_add_one le_rfl)) =
      _root_.TopCat.ofHom ⟨(hg (q + 1)).restrict, g.hom.continuous.restrict (hg (q + 1))⟩ :=
    _root_.TopCat.ext fun x ↦ Subtype.ext (filteredSpaceStepMap_fst_apply hX hX' g hg _ x)
  have hsnd : TopPair.Hom.snd (filteredSpaceStepMap hX hX' g hg (Int.le_add_one le_rfl)) =
      _root_.TopCat.ofHom ⟨(hg q).restrict, g.hom.continuous.restrict (hg q)⟩ :=
    _root_.TopCat.ext fun x ↦ Subtype.ext (filteredSpaceStepMap_snd_apply hX hX' g hg _ x)
  exact TopPair.isIso_singularHomologyMap_of_isWeakHomotopyEquivalence _
    (by rw [hfst]; exact h (q + 1)) (by rw [hsnd]; exact h q) N n

end TauCeti
