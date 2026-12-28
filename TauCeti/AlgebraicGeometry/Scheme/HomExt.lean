/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Extensionality of scheme morphisms

Mathlib's `AlgebraicGeometry.Scheme.Hom.ext` compares two morphisms of schemes with the same
underlying map through their maps `app` on sections, up to an `eqToHom` restriction. This file
states the same criterion through the maps `appLE`, which avoids that restriction. It also compares
two morphisms through their restrictions to the spectra of the local rings of the source, and
records how `app` and `appLE` behave for a composite that is given up to equality.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ext_of_appLE`: two morphisms with the same underlying map agree
  if `φ.appLE V (ψ ⁻¹ᵁ V)` agrees with `ψ.app V` for every open `V`.
* `AlgebraicGeometry.Scheme.Hom.ext_of_appLE_eq_appLE`: two morphisms with the same underlying
  map agree if their maps `appLE` agree.
* `AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq`: composing maps `appLE` of `b` and `a`
  gives the map `appLE` of any `c` equal to `a ≫ b`;
  `AlgebraicGeometry.Scheme.Hom.appLE_app_of_comp_eq` is the case of the full preimage under `b`.
* `AlgebraicGeometry.Scheme.Hom.app_mem_ker_app_of_comp_eq` and
  `AlgebraicGeometry.Scheme.Hom.map_mem_ker_app`: functions that pull back to zero are stable under
  pullback and under restriction.
* `AlgebraicGeometry.Scheme.Hom.appLE_appLE_eq_app`: composing maps `appLE` of `g` and `f` gives
  the map `app` of `f ≫ g`, the form in which the hypothesis of `ext_of_appLE` arises for a
  composite.
* `AlgebraicGeometry.Scheme.Hom.ext_of_forall_fromSpecStalk`: two morphisms agree if they
  agree on the spectrum of every local ring of the source.
* `AlgebraicGeometry.Scheme.Hom.ext_of_fromSpecAlgebraicClosure_eq` tests equality on a reduced
  source using the algebraic closures of its residue fields.
-/

public section

open CategoryTheory CategoryTheory.Limits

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

/-- Pulling a function back along `b` to all of `Y` and then along `a` is pulling it back along any
`c` equal to `a ≫ b`. -/
theorem appTop_appLE_of_comp_eq {T : Scheme.{u}} {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} (e₁ : ⊤ ≤ b ⁻¹ᵁ U) (e₂ : ⊤ ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appTop (b.appLE U ⊤ e₁ r) = c.appLE U ⊤ e₂ r :=
  -- `appTop` is `app ⊤`, and the preimage of `⊤` is `⊤` by definition
  (ConcreteCategory.congr_hom (appLE_eq_app a (U := ⊤)).symm _).trans
    (appLE_appLE_of_comp_eq h _ _ _ r)

/-- Applying `g.appLE U V` and then `f.appLE V ((f ≫ g) ⁻¹ᵁ U)` to a section is applying
`(f ≫ g).app U`. -/
theorem appLE_appLE_eq_app {X : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : (f ≫ g) ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) (x : Γ(Z, U)) :
    f.appLE V ((f ≫ g) ⁻¹ᵁ U) e₂ (g.appLE U V e₁ x) = (f ≫ g).app U x :=
  (appLE_appLE_of_comp_eq rfl e₁ e₂ le_rfl x).trans (by rw [appLE_eq_app])

/-- If `a ≫ b = c`, an open that `c` maps into `U` is mapped into `b⁻¹ U` by `a`. -/
theorem le_preimage_preimage_of_comp_eq {T : Scheme.{u}} {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {W : T.Opens} (e : W ≤ c ⁻¹ᵁ U) : W ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U) := by
  rwa [← comp_preimage, h]

/-- Pulling a function back along `b` and then along `a` is pulling it back along any `c` equal to
`a ≫ b`, over every open that `c` maps into the domain of the function. -/
theorem appLE_app_of_comp_eq {T : Scheme.{u}} {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {W : T.Opens} (e : W ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appLE (b ⁻¹ᵁ U) W (le_preimage_preimage_of_comp_eq h e) (b.app U r) = c.appLE U W e r := by
  rw [app_eq_appLE]
  exact appLE_appLE_of_comp_eq h le_rfl _ e r

/-- If `a ≫ b = c`, the pullback along `b` of a function that `c` pulls back to zero is pulled back
to zero by `a`. -/
theorem app_mem_ker_app_of_comp_eq {T : Scheme.{u}} {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {r : Γ(Z, U)} (hr : r ∈ RingHom.ker (c.app U).hom) :
    b.app U r ∈ RingHom.ker (a.app (b ⁻¹ᵁ U)).hom := by
  subst h
  exact (ConcreteCategory.congr_hom (comp_app a b U) r).symm.trans hr

/-- The restriction to a smaller open of a function that `φ` pulls back to zero is pulled back to
zero by `φ`. -/
theorem map_mem_ker_app (φ : Y ⟶ Z) {U U' : Z.Opens} (k : U' ⟶ U) {r : Γ(Z, U)}
    (hr : r ∈ RingHom.ker (φ.app U).hom) :
    Z.presheaf.map k.op r ∈ RingHom.ker (φ.app U').hom := by
  rw [RingHom.mem_ker] at hr ⊢
  exact (ConcreteCategory.congr_hom (φ.naturality k.op) r).trans
    ((congrArg (Y.presheaf.map _) hr).trans (map_zero (Y.presheaf.map _).hom))

/-- For an open `V` equal to `φ⁻¹ U`, the maps `φ.appLE U V` and `φ.app U` have the same kernel. -/
theorem ker_appLE_of_eq (φ : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} (hV : V = φ ⁻¹ᵁ U) :
    RingHom.ker (φ.appLE U V hV.le).hom = RingHom.ker (φ.app U).hom := by
  subst hV
  rw [app_eq_appLE]

/-- Two morphisms `f`, `g : X ⟶ Y` of schemes are equal if they agree on the spectrum of every
local ring of `X`. -/
theorem ext_of_forall_fromSpecStalk {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ x, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have : Surjective (Sigma.desc X.fromSpecStalk) :=
    Surjective.sigmaDesc_of_union_range_eq_univ <| Set.eq_univ_of_forall fun x ↦
      Set.mem_iUnion.2 ⟨x, _, fromSpecStalk_closedPoint⟩
  have := Flat.epi_of_flat_of_surjective (Sigma.desc X.fromSpecStalk)
  exact (cancel_epi (Sigma.desc X.fromSpecStalk)).1 (Sigma.hom_ext _ _ fun x ↦ by simpa using h x)

/-- Geometric points above the points of a reduced scheme detect equality of morphisms. -/
theorem ext_of_fromSpecAlgebraicClosure_eq {X Y : Scheme.{u}} [IsReduced X] {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecAlgebraicClosure x ≫ f = X.fromSpecAlgebraicClosure x ≫ g) :
    f = g := by
  apply ext_of_forall_fromSpecResidueField_eq
  intro x
  let v := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (AlgebraicClosure (X.residueField x))))
  have := epi_of_codomain_Spec_field v
  apply (cancel_epi v).mp
  simpa only [Scheme.fromSpecAlgebraicClosure_def, Category.assoc] using h x

end AlgebraicGeometry.Scheme.Hom
