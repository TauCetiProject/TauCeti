/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants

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

## Main definitions

* `Representation.Coinvariants.compMap ρ ψ h`: the map `V_{G'} → V_G` for `h : ρ' = ρ.comp ψ`.

## Main results

* `Representation.Coinvariants.compMap_bijective`: this map is bijective if `ρ'` and `ρ` have the
  same operators, for instance if `ψ` is surjective.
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

/-- If every operator `ρ g` is one of the operators `ρ' g'`, the map from the coinvariants of the
restriction is bijective. This holds in particular if `ψ` is surjective. -/
theorem compMap_bijective (hψ : ∀ g, ∃ g', ρ' g' = ρ g) :
    Function.Bijective (compMap ρ ψ h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x ↦ ?_, compMap_surjective ρ ψ h⟩
  induction x using induction_on with | _ v => ?_
  rw [compMap_mk, mk_eq_zero, mk_eq_zero]
  refine fun hv ↦ Submodule.span_le.2 ?_ hv
  rintro _ ⟨⟨g, w⟩, rfl⟩
  obtain ⟨g', hg'⟩ := hψ g
  exact mem_ker_of_eq g' w _ (by rw [hg'])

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

end Representation.Coinvariants
