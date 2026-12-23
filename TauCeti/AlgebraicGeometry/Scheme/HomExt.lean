/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Extensionality of scheme morphisms

Mathlib's `AlgebraicGeometry.Scheme.Hom.ext` compares two morphisms of schemes with the same
underlying map through their maps `app` on sections, up to an `eqToHom` restriction. This file
states the same criterion through the maps `appLE`, which avoids that restriction. It also compares
two morphisms through their restrictions to the spectra of the local rings of the source.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ext_of_appLE`: two morphisms with the same underlying map agree
  if `φ.appLE V (ψ ⁻¹ᵁ V)` agrees with `ψ.app V` for every open `V`.
* `AlgebraicGeometry.Scheme.Hom.ext_of_appLE_eq_appLE`: two morphisms with the same underlying
  map agree if their maps `appLE` agree.
* `AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq`: composing maps `appLE` of `b` and `a`
  gives the map `appLE` of any `c` equal to `a ≫ b`.
* `AlgebraicGeometry.Scheme.Hom.appLE_appLE_eq_app`: composing maps `appLE` of `g` and `f` gives
  the map `app` of `f ≫ g`, the form in which the hypothesis of `ext_of_appLE` arises for a
  composite.
* `AlgebraicGeometry.Scheme.Hom.ext_of_forall_fromSpecStalk`: two morphisms agree if they
  agree on the spectrum of every local ring of the source.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y Z : Scheme.{u}} {φ ψ : Y ⟶ Z}

/-- Two morphisms of schemes with the same underlying map agree if their maps on sections agree. -/
theorem ext_of_appLE (hbase : φ.base = ψ.base)
    (h : ∀ V e (x : Γ(Z, V)), φ.appLE V (ψ ⁻¹ᵁ V) e x = ψ.app V x) : φ = ψ := by
  refine Scheme.Hom.ext hbase fun V ↦ ?_
  rw [app_eq_appLE φ, appLE_map]
  ext x
  exact h V _ x

/-- Two morphisms of schemes with the same underlying map agree if their maps on sections agree. -/
theorem ext_of_appLE_eq_appLE (hbase : φ.base = ψ.base)
    (h : ∀ V U e e' (x : Γ(Z, V)), φ.appLE V U e x = ψ.appLE V U e' x) : φ = ψ :=
  ext_of_appLE hbase fun V e x ↦ (h V _ e le_rfl x).trans (by rw [appLE_eq_app])

/-- Pulling a function back along `b` and then along `a` is pulling it back along any `c` equal
to `a ≫ b`. -/
theorem appLE_appLE_of_comp_eq {T : Scheme.{u}} {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {V : Y.Opens} {W : T.Opens} (e₁ : V ≤ b ⁻¹ᵁ U)
    (e₂ : W ≤ a ⁻¹ᵁ V) (e₃ : W ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appLE V W e₂ (b.appLE U V e₁ r) = c.appLE U W e₃ r := by
  subst h
  rw [← CommRingCat.comp_apply, appLE_comp_appLE]

/-- Applying `g.appLE U V` and then `f.appLE V ((f ≫ g) ⁻¹ᵁ U)` to a section is applying
`(f ≫ g).app U`. -/
theorem appLE_appLE_eq_app {X : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : (f ≫ g) ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) (x : Γ(Z, U)) :
    f.appLE V ((f ≫ g) ⁻¹ᵁ U) e₂ (g.appLE U V e₁ x) = (f ≫ g).app U x :=
  (appLE_appLE_of_comp_eq rfl e₁ e₂ le_rfl x).trans (by rw [appLE_eq_app])

/-- Two morphisms `f`, `g : X ⟶ Y` of schemes are equal if they agree on the spectrum of every
local ring of `X`. -/
theorem ext_of_forall_fromSpecStalk {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ x, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have hbase (x : X) : f x = g x := by
    let c : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
    have hc : X.fromSpecStalk x c = x := fromSpecStalk_closedPoint
    rw [← hc, ← comp_apply, h x, comp_apply]
  have hstalk (x : X) : f.stalkMap x =
      Y.presheaf.stalkSpecializes (Inseparable.of_eq (hbase x).symm).specializes ≫
        g.stalkMap x := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk _)]
    simpa [SpecMap_stalkSpecializes_fromSpecStalk] using h x
  have hb : f.base = g.base := by ext x; exact hbase x
  exact Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' (congrArg InducedCategory.Hom.hom
    (SheafedSpace.hom_stalk_ext f.toLRSHom.toShHom g.toLRSHom.toShHom hb hstalk)))

end AlgebraicGeometry.Scheme.Hom
