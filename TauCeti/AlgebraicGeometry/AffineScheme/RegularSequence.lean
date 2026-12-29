/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Regular.Localization.Basic

/-!
# Spreading weakly regular sequences from stalks

Suppose the germs of a finite list of functions at a point of a Noetherian affine
open form a weakly regular sequence. Their restrictions to some principal
neighbourhood of the point are weakly regular.

Apply `RingTheory.Sequence.IsWeaklyRegular.exists_mem_of_isLocalization` to the
stalk to find a denominator outside the prime of the point. Inverting it gives the
ring of sections on the required neighbourhood. Compare
[Stacks, Tag 061L](https://stacks.math.columbia.edu/tag/061L) for regular sequences.
-/

public section

open RingTheory.Sequence

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {U : X.Opens}

/-- A sequence whose germs are weakly regular at a point of a Noetherian affine open
remains weakly regular on a principal neighbourhood of that point. -/
theorem IsAffineOpen.exists_basicOpen_isWeaklyRegular (hU : IsAffineOpen U)
    [IsNoetherianRing Γ(X, U)] (x : U) {rs : List Γ(X, U)}
    (h : IsWeaklyRegular (X.presheaf.stalk x)
      (rs.map (X.presheaf.germ U x x.property))) :
    ∃ g : Γ(X, U), (x : X) ∈ X.basicOpen g ∧ IsWeaklyRegular Γ(X, X.basicOpen g)
      (rs.map (algebraMap Γ(X, U) Γ(X, X.basicOpen g))) := by
  have := hU.isLocalization_stalk x
  have hstalk : IsWeaklyRegular (X.presheaf.stalk x)
      (rs.map (algebraMap Γ(X, U) (X.presheaf.stalk x))) := by
    rw [TopCat.Presheaf.stalk_open_algebraMap]
    exact h
  obtain ⟨g, hg, hspread⟩ :=
    hstalk.exists_mem_of_isLocalization (hU.primeIdealOf x).asIdeal.primeCompl
  have := hU.isLocalization_basicOpen g
  exact ⟨g, (hU.mem_basicOpen_iff_notMem_primeIdealOf x g).mpr (Ideal.mem_primeCompl_iff.mp hg),
    hspread (Submonoid.powers g) Γ(X, X.basicOpen g) (IsLocalization.Away.algebraMap_isUnit g)⟩

end AlgebraicGeometry
