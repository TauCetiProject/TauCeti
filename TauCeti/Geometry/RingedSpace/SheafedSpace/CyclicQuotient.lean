/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Geometry.RingedSpace.SheafedSpace.Pushforward

import TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient

/-!
# Functions on the translates of a wandering open

Let `φ` be an endomorphism of a ringed space `X`, given on points by a homeomorphism `e`, and let
`q : X ⟶ Z` be a morphism with `q ∘ φ = q`. Let `V` be a wandering open of `X` and `U` an open of
`Z` whose preimage in `X` is the union of the translates of `V` by the integer powers of `e`, for
instance the image of `V` if `q` is the quotient by `φ` on points. This file states the results of
`TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient` on extending and gluing sections for
the functions on `q⁻¹ U`, that is, for the sections of `q_* 𝒪_X` over `U`.

## Main results

* `existsUnique_pushforwardSheafEnd_eq_apply_and_restrict_eq_of_isWanderingOpen`: if `φ` is an
  automorphism, an equivariant family of functions on `q⁻¹ U` is determined by its restriction to
  `V`, which can be arbitrary. For a single function this is
  `existsUnique_pushforwardSheafEnd_eq_and_restrict_eq_of_isWanderingOpen`.
* `existsUnique_pushforwardSheafRestrict_eq_of_isWanderingOpen`: functions on `q⁻¹ U`, one for each
  translate of `V`, glue uniquely.
* `pushforwardSheafEnd_eq_of_forall_restrict_eq`: the pullback along `φ` of glued functions.

All are in the namespace `AlgebraicGeometry.SheafedSpace`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open TauCeti

namespace AlgebraicGeometry.SheafedSpace

universe v

variable {X Z : SheafedSpace.{_, _, v} CommRingCat.{v}} {φ : X ⟶ X} {q : X ⟶ Z}
  {w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom} {e : X ≃ₜ X} {V : Opens X} {U : Opens Z}

variable (w) in
/-- **Equivariant families of functions on the translates of a wandering open.** Let `φ` be an
automorphism of `X`. A family of functions on a wandering open `V`, indexed by a type `N` with a
permutation `G`, extends uniquely to an equivariant family of functions on the union `q⁻¹ U` of the
translates of `V`. -/
theorem existsUnique_pushforwardSheafEnd_eq_apply_and_restrict_eq_of_isWanderingOpen [IsIso φ]
    (he : ⇑φ.hom.base = e) (hV : IsWanderingOpen e V) (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) {N : Type*} (G : N ≃ N)
    (g : N → X.presheaf.obj (op V)) :
    ∃! s : N → (pushforwardSheaf q).obj.obj (op U),
      (∀ n, (pushforwardSheafEnd w).hom.app (op U) (s n) = s (G n)) ∧
        ∀ n, pushforwardSheafRestrict q hVU (s n) = g n := by
  simp only [pushforwardSheafEnd_hom_app, pushforwardSheafRestrict_apply]
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  exact PresheafedSpace.existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen
    (CategoryTheory.forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' _ _).mp X.IsSheaf) he hV hU hVU _ G g

variable (w) in
/-- **Invariant functions on the translates of a wandering open.** If `φ` is an automorphism of `X`,
every function on a wandering open `V` extends uniquely to a `φ`-invariant function on the union
`q⁻¹ U` of the translates of `V`. -/
theorem existsUnique_pushforwardSheafEnd_eq_and_restrict_eq_of_isWanderingOpen [IsIso φ]
    (he : ⇑φ.hom.base = e) (hV : IsWanderingOpen e V) (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (r : X.presheaf.obj (op V)) :
    ∃! s : (pushforwardSheaf q).obj.obj (op U),
      (pushforwardSheafEnd w).hom.app (op U) s = s ∧ pushforwardSheafRestrict q hVU s = r := by
  simp only [pushforwardSheafEnd_hom_app, pushforwardSheafRestrict_apply]
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  exact PresheafedSpace.existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen
    (CategoryTheory.forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' _ _).mp X.IsSheaf) he hV hU hVU _ r

/-- **Gluing functions along the translates of a wandering open.** Let `f k` be a function on the
union `q⁻¹ U` of the translates of a wandering open `V`, for every integer `k`. Then there is a
unique function on `q⁻¹ U` that agrees with `f k` on the opens contained in `e⁻ᵏ V`, for every
`k`. -/
theorem existsUnique_pushforwardSheafRestrict_eq_of_isWanderingOpen (hV : IsWanderingOpen e V)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (f : ℤ → (pushforwardSheaf q).obj.obj (op U)) :
    ∃! s : (pushforwardSheaf q).obj.obj (op U), ∀ (k : ℤ) ⦃V' : Opens X⦄
      (hV' : V' ≤ (Opens.map q.hom.base).obj U), (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
        pushforwardSheafRestrict q hV' s = pushforwardSheafRestrict q hV' (f k) := by
  simp only [pushforwardSheafRestrict_apply]
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  exact PresheafedSpace.existsUnique_map_eq_of_isWanderingOpen
    (CategoryTheory.forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' _ _).mp X.IsSheaf) hV hU f

/-- **Pullback of functions glued along the translates of an open.** Let `s` and `t` be functions on
the union `q⁻¹ U` of the translates of `V` that agree with `f k` and with `g k` on the opens
contained in `e⁻ᵏ V`. If the pullback of `f k` along `φ` is `g (k + 1)` for every `k`, then the
pullback of `s` is `t`. -/
theorem pushforwardSheafEnd_eq_of_forall_restrict_eq (he : ⇑φ.hom.base = e)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    {f g : ℤ → (pushforwardSheaf q).obj.obj (op U)} {s t : (pushforwardSheaf q).obj.obj (op U)}
    (hs : ∀ (k : ℤ) ⦃V' : Opens X⦄ (hV' : V' ≤ (Opens.map q.hom.base).obj U),
      (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
        pushforwardSheafRestrict q hV' s = pushforwardSheafRestrict q hV' (f k))
    (ht : ∀ (k : ℤ) ⦃V' : Opens X⦄ (hV' : V' ≤ (Opens.map q.hom.base).obj U),
      (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
        pushforwardSheafRestrict q hV' t = pushforwardSheafRestrict q hV' (g k))
    (hfg : ∀ k, (pushforwardSheafEnd w).hom.app (op U) (f k) = g (k + 1)) :
    (pushforwardSheafEnd w).hom.app (op U) s = t := by
  simp only [pushforwardSheafRestrict_apply] at hs ht
  simp only [pushforwardSheafEnd_hom_app] at hfg ⊢
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  exact PresheafedSpace.appLE_eq_of_forall_map_eq (CategoryTheory.forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' _ _).mp X.IsSheaf) he hU _ hs ht hfg

end AlgebraicGeometry.SheafedSpace
