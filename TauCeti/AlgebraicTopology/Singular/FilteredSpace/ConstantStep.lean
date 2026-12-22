/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic

/-!
# Constant steps of a filtered space and filtrations of the empty space

Let `X : ℤ → Set Y` be an increasing family of subsets of a space `Y`. The object at `(a, b)` of
the first page of the spectral sequence `TauCeti.filteredSpaceSpectralSequence` is the relative
homology of the step `X b ⊆ X (b + 1)`. If the filtration does not grow at that step, that is
`X (b + 1) = X b`, the object at `(a, b)` of every page vanishes. Every step of a filtration of the
empty space is constant, so its spectral sequence vanishes identically, and so does its abutment,
the homology of the empty space.

## Main results

* `TauCeti.isZero_filteredSpaceSpectralSequence_page_X_of_eq`: a constant step gives a zero object
  on every page.
* `TauCeti.isZero_filteredSpaceSpectralSequence_page_X_of_isEmpty`: the pages of the spectral
  sequence of a filtration of the empty space vanish.
* `TauCeti.isZero_filteredSpaceSpectralObject_abutment_of_isEmpty`: its abutment vanishes.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] {Y : TopCat.{w}} [HasCoproducts.{w} A] (R : A)
  {X : ℤ → Set Y} (hX : Monotone X)

/-- **A constant step contributes nothing to the spectral sequence of a filtered space.** If
`X (b + 1) = X b`, the object at `(a, b)` of every page of the spectral sequence of the filtration
`X` vanishes. -/
theorem isZero_filteredSpaceSpectralSequence_page_X_of_eq (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h : X (pq.2 + 1) = X pq.2) :
    IsZero (((filteredSpaceSpectralSequence R hX).page r).X pq) :=
  CochainComplex.isZero_spectralSequence_page_X_of_eq _ _ r hr pq
    ((chainFiltration_mono _ h.subset).antisymm (chainFiltration_mono _ h.superset))

/-- **The spectral sequence of a filtration of the empty space vanishes**: every object of every
page is zero. -/
theorem isZero_filteredSpaceSpectralSequence_page_X_of_isEmpty [IsEmpty Y] (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) : IsZero (((filteredSpaceSpectralSequence R hX).page r).X pq) :=
  isZero_filteredSpaceSpectralSequence_page_X_of_eq R hX r hr pq (Subsingleton.elim _ _)

/-- The abutment of the spectral sequence of a filtration of the empty space vanishes: in degree
`-n` it is `Hₙ(∅; R)`. -/
theorem isZero_filteredSpaceSpectralObject_abutment_of_isEmpty [IsEmpty Y] (n : ℕ) :
    IsZero ((filteredSpaceSpectralObject R hX).abutment (-n)) :=
  (isZero_singularHomology_of_isEmpty R Y n).of_iso
    (chainFiltrationAbutmentIso ((AlgebraicTopology.singularChainComplexFunctor A).obj R) hX n)

end TauCeti
