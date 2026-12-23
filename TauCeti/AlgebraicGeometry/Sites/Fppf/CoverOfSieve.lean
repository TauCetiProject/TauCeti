/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering

/-!
# Fppf covers from fppf covering sieves

A covering sieve for the fppf topology contains the members of an fppf cover, that is, of a jointly
surjective family of flat morphisms locally of finite presentation, indexed in the universe of the
schemes. This turns a statement holding on a covering sieve into one about a cover, to which the
descent of properties of morphisms applies.

## Main results

* `AlgebraicGeometry.Scheme.exists_fppfCover_of_mem_fppfTopology`: every fppf covering sieve
  contains the members of an fppf cover.

## References

* [Stacks Project, Section 34.7](https://stacks.math.columbia.edu/tag/021L), the fppf topology.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The families of the fppf precoverage are jointly surjective. Instance search does not see
`fppfPrecoverage` as `precoverage _`. -/
instance jointlySurjective_fppfPrecoverage : JointlySurjective fppfPrecoverage.{u} :=
  inferInstanceAs (JointlySurjective (precoverage _))

/-- Every covering sieve for the fppf topology contains the members of an fppf cover. -/
theorem exists_fppfCover_of_mem_fppfTopology {T : Scheme.{u}} {R : Sieve T}
    (hR : R ∈ fppfTopology T) :
    ∃ 𝒰 : Scheme.Cover.{u} fppfPrecoverage T, ∀ i, R (𝒰.f i) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨Q, ⟨hsurj, hprop⟩, hQR⟩ := hR
  have key (t : T) : ∃ (Y : Scheme.{u}) (g : Y ⟶ T), Q g ∧ t ∈ Set.range g := by
    obtain ⟨_, _, hg, ht⟩ := hsurj t
    cases hg with
    | @of Y g hg => exact ⟨Y, g, hg, ht⟩
  choose Y g hg ht using key
  exact ⟨Cover.mkOfCovers T Y g (fun t ↦ ⟨t, ht t⟩) fun t ↦ hprop (hg t),
    fun t ↦ hQR _ _ (hg t)⟩

end AlgebraicGeometry.Scheme
