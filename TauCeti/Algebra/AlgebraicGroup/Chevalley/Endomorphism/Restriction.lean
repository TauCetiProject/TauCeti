/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Elementary

/-!
# Restricting an endomorphism to the elementary subgroup

Let `D` be a Chevalley datum, `A` a commutative ring and `φ : E(A) →* G` an injective homomorphism
from the elementary subgroup into a group `G`. An endomorphism `θ` of `G` that sends the image of
every signed simple root element into the image of `φ` preserves the whole image of `φ`, because
the signed simple root subgroups generate `E(A)`. It therefore restricts to an endomorphism of
`E(A)` intertwined with `θ` by `φ`.

This is how the exceptional isogenies of types `F₄` and `G₂` are obtained from the exceptional
endomorphisms of their short-root carriers (`TauCeti.DynkinType.f4ChevalleySpecialIsogeny` and
`TauCeti.DynkinType.g2ChevalleySpecialIsogeny`).

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.restrictEndomorphism`: the restriction of `θ` to `E(A)`
  through `φ`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.range_le_of_rootSubgroupPoints_mem`: a homomorphism out of
  `E(A)` takes values in a subgroup once the images of the signed simple root elements lie in it.
* `TauCeti.DynkinType.ChevalleyDatum.apply_restrictEndomorphism` and
  `TauCeti.DynkinType.ChevalleyDatum.restrictEndomorphism_apply_eq_iff`: `φ` intertwines the
  restriction with `θ`, which determines the restriction.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
  {G : Type w} [Group G]

/-- A homomorphism out of the elementary subgroup takes values in a subgroup as soon as the images
of the positive and negative simple root elements lie in it. -/
theorem range_le_of_rootSubgroupPoints_mem {f : D.elementarySubgroup A →* G} {S : Subgroup G}
    (hpos : ∀ i u, f ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
      D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩ ∈ S)
    (hneg : ∀ i u, f ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
        D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩ ∈ S) :
    f.range ≤ S := by
  have hS : S.comap f = ⊤ := D.eq_top_of_rootSubgroupPoints_mem A hpos hneg
  rintro _ ⟨x, rfl⟩
  exact (hS ▸ Subgroup.mem_top x : x ∈ S.comap f)

variable {D} {φ : D.elementarySubgroup A →* G}

/-- **The restriction of an endomorphism to the elementary subgroup.** For an injective
homomorphism `φ : E(A) →* G` and an endomorphism `θ` of `G` sending the image of each positive and
negative simple root element into the image of `φ`, this is the endomorphism of `E(A)` with
`φ ∘ restrictEndomorphism = θ ∘ φ`
(`TauCeti.DynkinType.ChevalleyDatum.apply_restrictEndomorphism`). -/
noncomputable def restrictEndomorphism (hφ : Function.Injective φ) (θ : G →* G)
    (hpos : ∀ i u, θ (φ ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
      D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩) ∈ φ.range)
    (hneg : ∀ i u, θ (φ ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
        D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩) ∈ φ.range) :
    D.elementarySubgroup A →* D.elementarySubgroup A :=
  (MonoidHom.ofInjective hφ).symm.toMonoidHom.comp ((θ.comp φ).codRestrict _ fun g ↦
    D.range_le_of_rootSubgroupPoints_mem (f := θ.comp φ) hpos hneg ⟨g, rfl⟩)

section restrictEndomorphism

variable (hφ : Function.Injective φ) (θ : G →* G)
  (hpos : ∀ i u, θ (φ ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
    D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩) ∈ φ.range)
  (hneg : ∀ i u, θ (φ ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
    (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
      D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩) ∈ φ.range)

/-- **`φ` intertwines the restriction with `θ`**: the image of `restrictEndomorphism … g` is the
image under `θ` of the image of `g`. -/
@[simp]
theorem apply_restrictEndomorphism (g : D.elementarySubgroup A) :
    φ (restrictEndomorphism hφ θ hpos hneg g) = θ (φ g) :=
  MonoidHom.apply_ofInjective_symm hφ _

/-- **The restriction is determined by `θ`**: it sends `g` to `g'` exactly when `θ` sends the
image of `g` to the image of `g'`. -/
theorem restrictEndomorphism_apply_eq_iff {g g' : D.elementarySubgroup A} :
    restrictEndomorphism hφ θ hpos hneg g = g' ↔ θ (φ g) = φ g' := by
  rw [← hφ.eq_iff, apply_restrictEndomorphism]

end restrictEndomorphism

end TauCeti.DynkinType.ChevalleyDatum
