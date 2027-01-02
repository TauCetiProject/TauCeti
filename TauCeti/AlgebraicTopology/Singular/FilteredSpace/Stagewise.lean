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

Weak equivalences at the two endpoints of a filtration interval give an isomorphism on
relative homology. Applying this to consecutive stages gives an isomorphism of spectral
sequences for a stagewise weak equivalence.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.21.
-/

public section

open CategoryTheory AlgebraicTopology Set

universe u v

namespace TauCeti

section

variable {Y Y' : TopCat.{u}} {X : ℤ → Set Y} {X' : ℤ → Set Y'} (hX : Monotone X)
  (hX' : Monotone X') (g : Y ⟶ Y') (hg : ∀ q, MapsTo g (X q) (X' q))

/-- If `g` restricts to a weak homotopy equivalence `X b → X' b`, the map of pairs
`(X b, X a) ⟶ (X' b, X' a)` is a weak homotopy equivalence on the ambient spaces. -/
theorem isWeakHomotopyEquivalence_fst_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (h : (⟨(hg b).restrict, g.hom.continuous.restrict (hg b)⟩ :
      C(X b, X' b)).IsWeakHomotopyEquivalence) :
    (TopPair.Hom.fst (filteredSpaceStepMap hX hX' g hg hab)).hom.IsWeakHomotopyEquivalence :=
  -- The ambient component of the inclusion pair map is the restriction of `g` to `X b`.
  (congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
    Subtype.ext (filteredSpaceStepMap_fst_apply _ hX' _ hg hab x))).mpr h

/-- If `g` restricts to a weak homotopy equivalence `X a → X' a`, the map of pairs
`(X b, X a) ⟶ (X' b, X' a)` is a weak homotopy equivalence on the subspaces. -/
theorem isWeakHomotopyEquivalence_snd_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (h : (⟨(hg a).restrict, g.hom.continuous.restrict (hg a)⟩ :
      C(X a, X' a)).IsWeakHomotopyEquivalence) :
    (TopPair.Hom.snd (filteredSpaceStepMap hX hX' g hg hab)).hom.IsWeakHomotopyEquivalence :=
  -- The subspace component of the inclusion pair map is the restriction of `g` to `X a`.
  (congrArg ContinuousMap.IsWeakHomotopyEquivalence (ContinuousMap.ext fun x ↦
    Subtype.ext (filteredSpaceStepMap_snd_apply _ hX' _ hg hab x))).mpr h

variable {S : Type v} [Ring S] (R : ModuleCat.{u} S)

/-- A map which is a weak homotopy equivalence at stages `a` and `b` induces isomorphisms
`Hₙ(X b, X a) ≅ Hₙ(X' b, X' a)`, with coefficients in any module. -/
theorem isIso_singularHomologyMap_filteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (hb : (⟨(hg b).restrict, g.hom.continuous.restrict (hg b)⟩ :
      C(X b, X' b)).IsWeakHomotopyEquivalence)
    (ha : (⟨(hg a).restrict, g.hom.continuous.restrict (hg a)⟩ :
      C(X a, X' a)).IsWeakHomotopyEquivalence)
    (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (filteredSpaceStepMap hX hX' g hg hab) R n) :=
  TopPair.isIso_singularHomologyMap_of_isWeakHomotopyEquivalence _
    (isWeakHomotopyEquivalence_fst_filteredSpaceStepMap hX hX' g hg hab hb)
    (isWeakHomotopyEquivalence_snd_filteredSpaceStepMap hX hX' g hg hab ha) R n

end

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
    IsIso (filteredSpaceSpectralSequenceMap N hX hX' g hg) :=
  isIso_filteredSpaceSpectralSequenceMap N hX hX' g hg fun q n ↦
    isIso_singularHomologyMap_filteredSpaceStepMap hX hX' g hg N
      (Int.le_add_one le_rfl) (h (q + 1)) (h q) n

end TauCeti
