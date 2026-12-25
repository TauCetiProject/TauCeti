/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Coinvariants

/-!
# Coinvariants and restriction of the acting monoid

Let `ρ` be a representation of a monoid `G` on `V` and `ψ : G' →* G` a homomorphism. Fewer elements
are killed in the coinvariants of the restricted representation `ρ.comp ψ` than in those of `ρ`, so
the identity of `V` induces a surjection `V_{G'} → V_G`. This is corestriction in degree zero of
group homology. It compares invariants of `V` which take values in coinvariants, such as the
integral Hodge invariant of a cocharacter, when the acting group changes.

The map `Representation.Coinvariants.compMap` takes a proof that `ρ'` is the restriction of `ρ`,
rather than having `Coinvariants (ρ.comp ψ)` as its source. It therefore applies to a representation
which is a restriction by a theorem and not by definition, and its identity and composition laws are
equalities between maps with the same source.

For a normal subgroup `S` of a group `G`, the group `G` acts on `V_S`, and `V_S → V_G` identifies
`V_G` with the coinvariants of this action. The action is Mathlib's `Representation.toCoinvariants`;
`Representation.Coinvariants.ofNormal` is the same action for a representation of `S` which is the
restriction of `ρ` by a theorem.

## Main definitions

* `Representation.Coinvariants.compMap ρ ψ h`: the map `V_{G'} → V_G` for `h : ρ' = ρ.comp ψ`.
* `Representation.Coinvariants.ofNormal ρ S h`: the action of `G` on `V_S`, for a normal subgroup
  `S` and `h : ρ' = ρ.comp S.subtype`.

## Main results

* `Representation.Coinvariants.ker_compMap_subtype`: the kernel of `V_S → V_G` is the coinvariant
  kernel of the action of `G` on `V_S`.
* `Representation.IntertwiningMap.coinvariantsMap_res_comp_toCoinvariants`: the map `V_S → W_S`
  induced by an intertwining map commutes with the action of `G`.
-/

public section

namespace Representation.Coinvariants

variable {k G G' G'' V : Type*} [CommRing k] [Monoid G] [Monoid G'] [Monoid G''] [AddCommGroup V]
  [Module k V] (ρ : Representation k G V) {ρ' : Representation k G' V} (ψ : G' →* G)
  (h : ρ' = ρ.comp ψ)

/-- **Restriction of the acting monoid on coinvariants**: if `ρ'` is the restriction of `ρ` along
`ψ : G' →* G`, the map from the coinvariants of `ρ'` to those of `ρ` induced by the identity. -/
def compMap : Coinvariants ρ' →ₗ[k] Coinvariants ρ :=
  lift ρ' (mk ρ) fun g ↦ LinearMap.ext fun v ↦ by
    rw [h, LinearMap.comp_apply, MonoidHom.comp_apply, mk_self_apply]

/-- The map from the coinvariants of a restriction sends the class of `v` to the class of `v`. -/
@[simp]
theorem compMap_mk (v : V) : compMap ρ ψ h (mk ρ' v) = mk ρ v := by
  rw [compMap, lift_mk]

/-- The map from the coinvariants of a restriction is induced by the identity. -/
@[simp]
theorem compMap_comp_mk : compMap ρ ψ h ∘ₗ mk ρ' = mk ρ :=
  LinearMap.ext (compMap_mk ρ ψ h)

/-- The map from the coinvariants of a restriction is surjective. -/
theorem compMap_surjective : Function.Surjective (compMap ρ ψ h) :=
  .of_comp (g := mk ρ') <| by simpa [Function.comp_def] using mk_surjective ρ

/-- Restriction along the identity induces the identity on coinvariants. -/
@[simp]
theorem compMap_id :
    compMap ρ (MonoidHom.id G) (MonoidHom.comp_id ρ).symm = LinearMap.id :=
  hom_ext <| by rw [compMap_comp_mk, LinearMap.id_comp]

/-- Restricting in two steps induces the composite map on coinvariants. -/
@[simp]
theorem compMap_comp {ρ'' : Representation k G'' V} (φ : G'' →* G') (h' : ρ'' = ρ'.comp φ) :
    compMap ρ ψ h ∘ₗ compMap ρ' φ h' =
      compMap ρ (ψ.comp φ) (by rw [h', h, MonoidHom.comp_assoc]) :=
  hom_ext <| by simp only [LinearMap.comp_assoc, compMap_comp_mk]

/-- The kernel of `V_{G'} → V_G` is the image of the coinvariant kernel of `ρ`. -/
theorem ker_compMap : LinearMap.ker (compMap ρ ψ h) = (ker ρ).map (mk ρ') := by
  have hker : LinearMap.ker (mk ρ) = ker ρ := Submodule.ext fun _ ↦ mk_eq_zero ρ
  rw [← Submodule.map_comap_eq_of_surjective (mk_surjective ρ') (LinearMap.ker (compMap ρ ψ h)),
    ← LinearMap.ker_comp, compMap_comp_mk, hker]

section Normal

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (S : Subgroup G) [S.Normal] {ρ' : Representation k S V}
  (h : ρ' = ρ.comp S.subtype)

/-- **The action of `G` on the coinvariants of a normal subgroup `S`**, for a representation `ρ'` of
`S` which is the restriction of `ρ`. It is Mathlib's `Representation.toCoinvariants` when `ρ'` is
the restriction by definition (`Representation.Coinvariants.ofNormal_rfl`). -/
noncomputable def ofNormal : Representation k G (Coinvariants ρ') :=
  h ▸ ρ.toCoinvariants S

/-- For the restriction itself, the action is Mathlib's `Representation.toCoinvariants`. -/
@[simp]
theorem ofNormal_rfl : ofNormal ρ S rfl = ρ.toCoinvariants S :=
  (rfl)

/-- An element of `G` acts on a coinvariant class through any representative. -/
@[simp]
theorem ofNormal_mk (g : G) (v : V) : ofNormal ρ S h g (mk ρ' v) = mk ρ' (ρ g v) := by
  subst h
  rw [ofNormal_rfl, toCoinvariants_mk]

/-- The map `V_S → V_G` is invariant under the action of `G` on `V_S`. -/
@[simp]
theorem compMap_ofNormal (g : G) (c : Coinvariants ρ') :
    compMap ρ S.subtype h (ofNormal ρ S h g c) = compMap ρ S.subtype h c := by
  obtain ⟨v, rfl⟩ := mk_surjective ρ' c
  rw [ofNormal_mk, compMap_mk, compMap_mk, mk_self_apply]

/-- **Coinvariants in stages**: for a normal subgroup `S`, the kernel of `V_S → V_G` is the
coinvariant kernel of the action of `G` on `V_S`. -/
theorem ker_compMap_subtype :
    LinearMap.ker (compMap ρ S.subtype h) = ker (ofNormal ρ S h) := by
  subst h
  rw [ker_compMap, ofNormal_rfl,
    ← (ρ.toCoinvariantsMkQ S).map_coinvariantsKer_of_surjective (mk_surjective _)]

end Normal

end Representation.Coinvariants

namespace Representation.IntertwiningMap

/-- The map on the coinvariants of a normal subgroup commutes with the action of the group. -/
theorem coinvariantsMap_res_comp_toCoinvariants {k G V W : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) (S : Subgroup G) [S.Normal] (g : G) :
    Coinvariants.map _ _ (f.res S.subtype) ∘ₗ ρ.toCoinvariants S g =
      σ.toCoinvariants S g ∘ₗ Coinvariants.map _ _ (f.res S.subtype) :=
  Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by simp [f.isIntertwining]

end Representation.IntertwiningMap
