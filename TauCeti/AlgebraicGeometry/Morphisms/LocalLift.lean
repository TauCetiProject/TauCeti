/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.RingTheory.RingHom.Pure

/-!
# Flatness and reducedness from lifts of the local schemes

Let `x` be a point of a scheme `X`. If the canonical morphism `Spec 𝒪_{X, x} ⟶ X` lifts along a
morphism `p : T ⟶ X`, then the lift sends the closed point to a point `t` over `x`, and the map
`𝒪_{X, x} → 𝒪_{T, t}` has a retraction. It is therefore pure and injective, so flatness and
reducedness pass from `T` to `X` at `x`.

This applies when the points of `X` with values in local rings are easier to describe than an
open cover: it is enough that every such point factors through one of a family of morphisms
`p : T ⟶ X` from schemes that are flat, or reduced. The morphisms `p` need not be open immersions
or flat, and they need not be of finite presentation.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_stalkMap_comp_eq_id`: a lift of `Spec 𝒪_{X, x} ⟶ X` along `p`
  gives a point `t` over `x` and a retraction of the map of stalks at `t`.
* `AlgebraicGeometry.Flat.of_forall_exists_fromSpecStalk_lift`: a morphism `f : X ⟶ Y` is flat if
  each `Spec 𝒪_{X, x} ⟶ X` lifts along some `p` with `p ≫ f` flat.
* `AlgebraicGeometry.isReduced_of_forall_exists_fromSpecStalk_lift`: a scheme `X` is reduced if
  each `Spec 𝒪_{X, x} ⟶ X` lifts along some `p : T ⟶ X` with `T` reduced.
-/

public section

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

variable {T X Y : Scheme.{u}}

/-- If `Spec 𝒪_{X, x} ⟶ X` lifts along `p : T ⟶ X`, then the map of stalks of `p` at some point
over `x` has a retraction. -/
theorem Scheme.Hom.exists_stalkMap_comp_eq_id (p : T ⟶ X) {x : X}
    (s : Spec (X.presheaf.stalk x) ⟶ T) (hs : s ≫ p = X.fromSpecStalk x) :
    ∃ t : T, p t = x ∧ ∃ ρ : T.presheaf.stalk t ⟶ X.presheaf.stalk (p t),
      p.stalkMap t ≫ ρ = 𝟙 _ := by
  obtain ⟨c, hc⟩ : ∃ c : ↥(Spec (X.presheaf.stalk x)), X.fromSpecStalk x c = x :=
    ⟨closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
  have hinv {g : Spec (X.presheaf.stalk x) ⟶ X} (hg : g = X.fromSpecStalk x) :
      ∃ ρ, g.stalkMap c ≫ ρ = 𝟙 _ := by
    subst hg
    have := Scheme.isIso_stalkMap_fromSpecStalk X x c
    exact ⟨inv _, IsIso.hom_inv_id _⟩
  obtain ⟨ρ, hρ⟩ := hinv hs
  rw [Scheme.Hom.stalkMap_comp] at hρ
  exact ⟨s c, congr($hs c).trans hc, s.stalkMap c ≫ ρ, (Category.assoc _ _ _).symm.trans hρ⟩

/-- **Flatness from local lifts.** A morphism `f : X ⟶ Y` is flat if, for every point `x` of `X`,
the morphism `Spec 𝒪_{X, x} ⟶ X` lifts along some `p : T ⟶ X` such that `p ≫ f` is flat. -/
theorem Flat.of_forall_exists_fromSpecStalk_lift (f : X ⟶ Y)
    (H : ∀ x : X, ∃ (T : Scheme.{u}) (p : T ⟶ X) (s : Spec (X.presheaf.stalk x) ⟶ T),
      s ≫ p = X.fromSpecStalk x ∧ Flat (p ≫ f)) : Flat f := by
  refine Flat.of_stalkMap f fun x ↦ ?_
  obtain ⟨T, p, s, hs, hflat⟩ := H x
  obtain ⟨t, rfl, ρ, hρ⟩ := p.exists_stalkMap_comp_eq_id s hs
  have h := Flat.stalkMap (p ≫ f) t
  rw [Scheme.Hom.stalkMap_comp] at h
  refine h.of_comp_of_isPure (.of_comp (g := ρ.hom) ?_)
  have hρ' : ρ.hom.comp (p.stalkMap t).hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, hρ, CommRingCat.hom_id]
  exact hρ' ▸ RingHom.IsPure.id _

/-- **Reducedness from local lifts.** A scheme `X` is reduced if, for every point `x` of `X`, the
morphism `Spec 𝒪_{X, x} ⟶ X` lifts along some `p : T ⟶ X` with `T` reduced. -/
theorem isReduced_of_forall_exists_fromSpecStalk_lift
    (H : ∀ x : X, ∃ (T : Scheme.{u}) (p : T ⟶ X) (s : Spec (X.presheaf.stalk x) ⟶ T),
      s ≫ p = X.fromSpecStalk x ∧ IsReduced T) : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨T, p, s, hs, hred⟩ := H x
    obtain ⟨t, rfl, ρ, hρ⟩ := p.exists_stalkMap_comp_eq_id s hs
    refine isReduced_of_injective (p.stalkMap t).hom
      (Function.LeftInverse.injective (g := ρ.hom) fun a ↦ ?_)
    rw [← CommRingCat.comp_apply, hρ, CommRingCat.id_apply]
  exact isReduced_of_isReduced_stalk X

end AlgebraicGeometry
