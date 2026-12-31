/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Artin

/-!
# Braid relations under injective homomorphisms, inversion and scaling

A family `f : B → H` in a monoid satisfies the braid relations of a Coxeter matrix `M` if
`TauCeti.ArtinGroup.IsLiftable M f` holds. This file shows that the braid relations hold for a
family if and only if they hold for its image under an injective homomorphism, and, in a group, if
and only if they hold for the family of inverses. A common scalar acting compatibly with
multiplication on both sides also preserves the braid relations.

## Main results

* `TauCeti.prod_map_monoidHom_comp_eq_iff`: two words in the elements `φ (f i)`, for an injective
  homomorphism `φ`, have the same product if and only if the same words in the `f i` do.
* `TauCeti.ArtinGroup.isLiftable_monoidHom_comp_iff`: the braid relations for the `φ (f i)`.
* `TauCeti.ArtinGroup.isLiftable_inv_iff`: the braid relations for the `(f i)⁻¹`.
* `TauCeti.ArtinGroup.IsLiftable.smul`: common scaling preserves the braid relations.
-/

public section

namespace TauCeti

variable {B H H' : Type*}

/-- For an injective homomorphism `φ` of monoids, two words in the elements `φ (f i)` have the same
product if and only if the same words in the elements `f i` do. -/
theorem prod_map_monoidHom_comp_eq_iff [Monoid H] [Monoid H'] {φ : H →* H'}
    (hφ : Function.Injective φ) (f : B → H) (ω ω' : List B) :
    (ω.map fun i ↦ φ (f i)).prod = (ω'.map fun i ↦ φ (f i)).prod ↔
      (ω.map f).prod = (ω'.map f).prod := by
  have h (ω : List B) : (ω.map fun i ↦ φ (f i)).prod = φ (ω.map f).prod := by
    rw [map_list_prod, List.map_map, Function.comp_def]
  rw [h, h, hφ.eq_iff]

/-- For an injective homomorphism `φ` of monoids, the elements `φ (f i)` satisfy the braid
relations of a Coxeter matrix if and only if the elements `f i` do. -/
theorem ArtinGroup.isLiftable_monoidHom_comp_iff [Monoid H] [Monoid H'] {M : CoxeterMatrix B}
    {φ : H →* H'} (hφ : Function.Injective φ) (f : B → H) :
    ArtinGroup.IsLiftable M (fun i ↦ φ (f i)) ↔ ArtinGroup.IsLiftable M f := by
  simp only [ArtinGroup.isLiftable_iff, prod_map_monoidHom_comp_eq_iff hφ]

/-- In a group, the elements `(f i)⁻¹` satisfy the braid relations of a Coxeter matrix if and only
if the elements `f i` do. -/
@[simp]
theorem ArtinGroup.isLiftable_inv_iff [Group H] {M : CoxeterMatrix B} {f : B → H} :
    ArtinGroup.IsLiftable M (fun i ↦ (f i)⁻¹) ↔ ArtinGroup.IsLiftable M f := by
  have h {g : B → H} (hg : ArtinGroup.IsLiftable M g) :
      ArtinGroup.IsLiftable M (fun i ↦ (g i)⁻¹) := by
    have hinv (ω : List B) : (ω.map fun i ↦ (g i)⁻¹).prod = ((ω.reverse.map g).prod)⁻¹ := by
      rw [List.map_reverse, List.prod_reverse_noncomm, List.map_map, inv_inv, Function.comp_def]
    rw [ArtinGroup.isLiftable_iff]
    exact fun i j ↦ by rw [hinv, hinv, hg.prod_map_reverse_braidWord M i j]
  exact ⟨fun hf ↦ by simpa only [inv_inv] using h hf, h⟩

/-- If a monoid acts compatibly with multiplication on both sides, scaling a family
satisfying the braid relations by a common scalar preserves the braid relations. -/
theorem ArtinGroup.IsLiftable.smul {S : Type*} [Monoid S] [Monoid H] [MulAction S H]
    [IsScalarTower S H H] [SMulCommClass S H H] {M : CoxeterMatrix B} {f : B → H}
    (hf : ArtinGroup.IsLiftable M f) (s : S) :
    ArtinGroup.IsLiftable M (fun i ↦ s • f i) := by
  have hw (ω : List B) : (ω.map fun i ↦ s • f i).prod = s ^ ω.length • (ω.map f).prod := by
    simpa only [List.length_map, List.map_map, Function.comp_def] using
      (List.smul_prod (ω.map f) s).symm
  rw [ArtinGroup.isLiftable_iff]
  intro i j
  rw [hw, hw, (ArtinGroup.isLiftable_iff M f).mp hf i j]
  simp only [CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord, M.symmetric i j]

end TauCeti
