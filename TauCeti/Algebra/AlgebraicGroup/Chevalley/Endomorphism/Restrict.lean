/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Elementary

/-!
# Endomorphisms preserving the elementary subgroup of a Chevalley datum

Let `ι : E(A) →* P` be an injective homomorphism from the elementary subgroup of a Chevalley datum
to a group `P`, and let `φ` be an endomorphism of `P` that maps the image of `ι` into itself. Then
`φ` restricts to an endomorphism of `E(A)`, the lift `MonoidHom.codLift` of `φ ∘ ι` through `ι`.
The condition on `φ` only has to be checked on the signed simple root subgroups, since they generate
`E(A)`. This is how the exceptional isogenies of types `F₄` and `G₂` are obtained from endomorphisms
of explicit matrix groups.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.map_mem_range_of_rootSubgroupPoints_mem`: `φ` preserves the
  image of `ι` as soon as it maps the images of the signed simple root elements into it.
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

end TauCeti.DynkinType.ChevalleyDatum
