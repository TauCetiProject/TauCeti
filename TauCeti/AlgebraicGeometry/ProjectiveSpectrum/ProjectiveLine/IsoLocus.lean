/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The iso locus of a morphism with a projective line as a fibre

A morphism of schemes `f : X ⟶ Y` whose fibre along `Spec K ⟶ Y` is the projective line `ℙ¹_K` is
not an isomorphism over any neighbourhood of a point in the image of `Spec K`: it contracts the
projective lines over the points of `Spec K`. For instance, the points of the base over which a
blowup has projective lines as fibres lie in the centre of the blowup morphism.

## Main results

* `TauCeti.AlgebraicGeometry.notMem_isoLocus_of_isPullback_projectiveLine`: a morphism is not an
  isomorphism near a point over which its fibre is a projective line.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **A morphism with a projective line as a fibre is not an isomorphism there.** If the fibre of
`f : X ⟶ Y` along `b : Spec K ⟶ Y` is `ℙ¹_K`, then `f` is not an isomorphism over any neighbourhood
of a point in the image of `b`. -/
theorem notMem_isoLocus_of_isPullback_projectiveLine {X Y : Scheme.{u}} {f : X ⟶ Y} {K : Type u}
    [CommRing K] {g : projectiveLine K ⟶ X} {b : Spec (.of K) ⟶ Y}
    (H : IsPullback g (projectiveLine K ↘ Spec (.of K)) f b) (x : Spec (.of K)) :
    b x ∉ f.isoLocus := by
  intro hx
  -- A point of `Spec` is by definition a point of the prime spectrum; `p` and `o` only change the
  -- type of a point, and `p` provides the instance that its ideal is prime.
  let p : PrimeSpectrum K := x
  let κ := p.asIdeal.ResidueField
  let o : Spec (.of κ) := IsLocalRing.closedPoint κ
  have hp : Spec.map (CommRingCat.ofHom (algebraMap K κ)) o = x :=
    Spec.map_algebraMap_residueField_closedPoint p
  rw [← hp, ← Scheme.Hom.comp_apply] at hx
  -- Otherwise `ℙ¹_κ ⟶ Spec κ` is injective, for the residue field `κ` of `x`.
  have hsub := Scheme.Hom.subsingleton_preimage_singleton_of_mem_isoLocus _
    (f.preimage_isoLocus_le_of_isPullback
      ((projectiveLine.isPullback_baseChangeProjection K κ).paste_horiz H).flip hx)
  obtain ⟨y, z, hyz⟩ := exists_pair_ne (projectiveLine κ)
  exact hyz (hsub (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end TauCeti.AlgebraicGeometry
