/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Elementary

/-!
# Restricting an endomorphism to the elementary subgroup of a Chevalley datum

Let `ι : E(A) →* P` be an injective homomorphism from the elementary subgroup of a Chevalley datum
to a group `P`, and let `φ` be an endomorphism of `P` that maps the image of `ι` into itself. Then
`φ` restricts to an endomorphism of `E(A)`. The condition on `φ` only has to be checked on the
signed simple root subgroups, since they generate `E(A)`. This is how the exceptional isogenies of
types `F₄` and `G₂` are obtained from endomorphisms of explicit matrix groups.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.elementaryRestrict`: the restriction of `φ` to `E(A)`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.map_mem_range_of_rootSubgroupPoints_mem`: `φ` preserves the
  image of `ι` as soon as it maps the images of the signed simple root elements into it.
* `TauCeti.DynkinType.ChevalleyDatum.apply_elementaryRestrict`: `ι` intertwines the restriction
  with `φ`.
* `TauCeti.DynkinType.ChevalleyDatum.elementaryRestrict_eq_iff`: the value of the restriction at
  `g` is the element whose image is `φ (ι g)`.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {A : Type v} [CommRing A]
variable {P : Type*} [Group P] {ι : D.elementarySubgroup A →* P} {φ : P →* P}

/-- An endomorphism of `P` preserves the image of `E(A)` if it maps the images of the signed simple
root elements into it. -/
theorem map_mem_range_of_rootSubgroupPoints_mem
    (hpos : ∀ i u, φ (ι ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
      D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩) ∈ ι.range)
    (hneg : ∀ i u, φ (ι ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
        D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩) ∈ ι.range)
    (g : D.elementarySubgroup A) : φ (ι g) ∈ ι.range := by
  have h : ι.range.comap (φ.comp ι) = ⊤ := D.eq_top_of_rootSubgroupPoints_mem A hpos hneg
  exact Subgroup.mem_comap.mp (h.ge (Subgroup.mem_top g))

/-- The restriction to `E(A)`, embedded in `P` by `ι`, of an endomorphism `φ` of `P` that preserves
the image of `E(A)`. -/
noncomputable def elementaryRestrict (hι : Function.Injective ι) (h : ∀ g, φ (ι g) ∈ ι.range) :
    D.elementarySubgroup A →* D.elementarySubgroup A :=
  (MonoidHom.ofInjective hι).symm.toMonoidHom.comp ((φ.comp ι).codRestrict _ h)

/-- The embedding intertwines the restricted endomorphism with the given one. -/
@[simp]
theorem apply_elementaryRestrict (hι : Function.Injective ι) (h : ∀ g, φ (ι g) ∈ ι.range)
    (g : D.elementarySubgroup A) : ι (elementaryRestrict hι h g) = φ (ι g) :=
  MonoidHom.apply_ofInjective_symm hι _

/-- The restricted endomorphism sends `g` to the element with image `φ (ι g)`. -/
theorem elementaryRestrict_eq_iff (hι : Function.Injective ι) (h : ∀ g, φ (ι g) ∈ ι.range)
    {g g' : D.elementarySubgroup A} : elementaryRestrict hι h g = g' ↔ φ (ι g) = ι g' := by
  rw [← hι.eq_iff, apply_elementaryRestrict]

end TauCeti.DynkinType.ChevalleyDatum
