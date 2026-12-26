/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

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
* `AlgebraicGeometry.Scheme.Hom.ext_of_fromSpecResidueField_eq` and
  `AlgebraicGeometry.Scheme.Hom.ext_of_fromSpecAlgebraicClosure_eq` test equality on a reduced
  source using residue fields or their algebraic closures. They remove the separatedness
  assumption on the target in Mathlib's criterion, allowing arbitrary scheme-valued invariants.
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
  have : Surjective (Sigma.desc X.fromSpecStalk) :=
    Surjective.sigmaDesc_of_union_range_eq_univ <| Set.eq_univ_of_forall fun x ↦
      Set.mem_iUnion.2 ⟨x, _, fromSpecStalk_closedPoint⟩
  have := Flat.epi_of_flat_of_surjective (Sigma.desc X.fromSpecStalk)
  exact (cancel_epi (Sigma.desc X.fromSpecStalk)).1 (Sigma.hom_ext _ _ fun x ↦ by simpa using h x)


/-- Morphisms from a reduced scheme to an arbitrary scheme are determined by their composites
with the spectra of all its residue fields. -/
theorem ext_of_fromSpecResidueField_eq {X Y : Scheme.{u}} [IsReduced X] {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecResidueField x ≫ f = X.fromSpecResidueField x ≫ g) : f = g := by
  have hfg (x : X) : f x = g x := by
    have hx := congrArg (fun m : Spec (X.residueField x) ⟶ Y ↦ m default) (h x)
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hx
  apply Scheme.Cover.hom_ext (Y.affineCover.pullback₁ f)
  intro i
  let j := Y.affineCover.f i
  have : IsOpenImmersion j := Y.affineCover.map_prop i
  let p := pullback.fst f j
  let q := pullback.snd f j
  -- The map of the pulled-back affine cover is the first projection.
  change p ≫ f = p ≫ g
  have hp : p ≫ f = q ≫ j := pullback.condition
  let g' := IsOpenImmersion.lift j (p ≫ g) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨q a, (congrArg (fun m : pullback f j ⟶ Y ↦ m a) hp.symm).trans (hfg (p a))⟩)
  have hg : g' ≫ j = p ≫ g := IsOpenImmersion.lift_fac j (p ≫ g) _
  rw [hp, ← hg]
  apply congrArg (· ≫ j)
  have : IsReduced (pullback f j) := isReduced_of_isOpenImmersion p
  have : IsAffine (Y.affineCover.X i) := Scheme.isAffine_affineCover Y i
  apply AlgebraicGeometry.ext_of_fromSpecResidueField_eq q g' (terminal.from _)
    Set.univ dense_univ _
    (terminal.hom_ext _ _)
  intro z _
  apply (cancel_mono j).mp
  have hz : (fromSpecResidueField _ z ≫ p) ≫ f = (fromSpecResidueField _ z ≫ p) ≫ g := by
    rw [← SpecMap_residueFieldMap_fromSpecResidueField p, Category.assoc, Category.assoc, h]
  simpa only [Category.assoc, ← hp, hg] using hz

/-- Geometric points above the points of a reduced scheme detect equality of morphisms. -/
theorem ext_of_fromSpecAlgebraicClosure_eq {X Y : Scheme.{u}} [IsReduced X] {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecAlgebraicClosure x ≫ f = X.fromSpecAlgebraicClosure x ≫ g) :
    f = g := by
  apply ext_of_fromSpecResidueField_eq
  intro x
  let v := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (AlgebraicClosure (X.residueField x))))
  have := epi_of_codomain_Spec_field v
  apply (cancel_epi v).mp
  simpa only [Scheme.fromSpecAlgebraicClosure_def, Category.assoc] using h x

end AlgebraicGeometry.Scheme.Hom
