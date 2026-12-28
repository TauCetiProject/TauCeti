/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.AlgebraicTopology.Singular.DiscretePair

/-!
# Filtrations of a totally disconnected space

Let `X : ℤ → Set Y` be an increasing family of subsets of a totally disconnected space `Y`. The
object at `(a, b)` of the first page of the spectral sequence
`TauCeti.filteredSpaceSpectralSequence` is the relative homology of the step `X b ⊆ X (b + 1)` in
degree `-(a + b)`. Totally disconnected pairs have relative homology only in degree `0`
(`TopPair.isZero_singularHomology_of_totallyDisconnectedSpace`), so every page is concentrated in
total degree `a + b = 0`.

## Main results

* `TauCeti.isZero_filteredSpaceSpectralSequence_page_X_of_totallyDisconnectedSpace`: the pages of
  the spectral sequence of a filtration of a totally disconnected space vanish at `(a, b)` for
  `a + b ≠ 0`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A] (R : A) {Y : TopCat.{w}}
  {X : ℤ → Set Y} (hX : Monotone X)

/-- **The spectral sequence of a filtration of a totally disconnected space is concentrated in total
degree `0`**: the object at `(a, b)` of every page vanishes for `a + b ≠ 0`. -/
theorem isZero_filteredSpaceSpectralSequence_page_X_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace Y] (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 ≠ 0) :
    IsZero (((filteredSpaceSpectralSequence R hX).page r).X pq) := by
  refine (filteredSpaceSpectralSequence R hX).isZero_page_X_of_le le_rfl ?_ r hr
  rcases hpq.lt_or_gt with h | h
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
    have : TotallyDisconnectedSpace
        (TopPair.ofInclusion (hX (Int.le_add_one (le_refl pq.2)))).fst :=
      inferInstanceAs (TotallyDisconnectedSpace (X (pq.2 + 1)))
    exact (TopPair.isZero_singularHomology_of_totallyDisconnectedSpace _ R (by lia : n ≠ 0)).of_iso
      (filteredSpaceSpectralSequenceFirstPageXIso R hX pq _ _ rfl rfl _ rfl n hn)
  · exact isZero_filteredSpaceSpectralSequence_page_two_X R hX pq h

end TauCeti
