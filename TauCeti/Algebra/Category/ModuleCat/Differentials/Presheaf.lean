/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import TauCeti.RingTheory.Derivation.Basic

/-!
# The universal property of a universal derivation of presheaves

Mathlib's `PresheafOfModulesOfCommRing.Derivation.Universal` records that a derivation
`d : M.Derivation φ`, relative to a morphism of presheaves of commutative rings
`φ : S ⟶ F.op ⋙ R`, is universal: every derivation `d'` into a presheaf of `R`-modules `N`
factors as `d.postcomp f` for a unique morphism `f : M ⟶ N`. This file packages that universal
property as a bijection `(M ⟶ N) ≃ N.Derivation φ`, natural in `N`, which is the form in which it
is transported along adjunctions, for instance to sheaves of modules through sheafification.

## Main declarations

* `PresheafOfModulesOfCommRing.Derivation.toPresheafHom`: the underlying additive map of
  presheaves of a relative derivation, characterized by `toPresheafHom_def` and compatible with
  postcomposition by `postcomp_toPresheafHom`;
* `PresheafOfModulesOfCommRing.Derivation.postcomp_comp`: postcomposing a derivation is
  functorial;
* `PresheafOfModulesOfCommRing.Derivation.Universal.homEquiv`: for a universal derivation
  `d : M.Derivation φ`, the bijection `(M ⟶ N) ≃ N.Derivation φ` sending `f` to `d.postcomp f`;
* `PresheafOfModulesOfCommRing.Derivation.d_pow_eq_zero_of_natCast_eq_zero`: a derivation kills the
  `n`-th powers of the sections over an object where `n` vanishes.
-/

public section

open CategoryTheory

namespace PresheafOfModulesOfCommRing.Derivation

universe v u v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {S : Cᵒᵖ ⥤ CommRingCat.{u}} {F : C ⥤ D} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  {φ : S ⟶ F.op ⋙ R} {M N P : PresheafOfModulesOfCommRing.{v} R}

section

variable {M : PresheafOfModulesOfCommRing.{u} R} (d : M.Derivation φ)

/-- A relative derivation as an additive map of presheaves from the unit module. -/
noncomputable def toPresheafHom :
    (PresheafOfModulesOfCommRing.unit R).presheaf ⟶ M.presheaf where
  app U := AddCommGrpCat.ofHom (d.d (X := U))
  naturality _ _ i := by
    ext a
    exact d.d_map i a

-- Not `simp`: `simp` rewrites the underlying presheaf on the left-hand side first.
/-- On sections the additive map acts by the given derivation. -/
lemma toPresheafHom_app (U : Dᵒᵖ) (a : R.obj U) :
    d.toPresheafHom.app U a = d.d a :=
  (rfl)

/-- The action on sections uniquely determines the underlying additive map. -/
lemma toPresheafHom_def (g : (PresheafOfModulesOfCommRing.unit R).presheaf ⟶ M.presheaf) :
    d.toPresheafHom = g ↔ ∀ (U : Dᵒᵖ) (a : R.obj U), g.app U a = d.d a := by
  constructor
  · rintro rfl
    exact d.toPresheafHom_app
  · intro h
    ext U a
    exact (d.toPresheafHom_app U a).trans (h U a).symm

/-- Postcomposition of derivations induces composition of additive presheaf maps. -/
@[simp]
lemma postcomp_toPresheafHom {N : PresheafOfModulesOfCommRing.{u} R} (f : M ⟶ N) :
    (d.postcomp f).toPresheafHom =
      d.toPresheafHom ≫ (PresheafOfModules.toPresheaf _).map f := by
  ext U a
  exact d.postcomp_d_apply f a

end

/-- Postcomposing a derivation with a composite of morphisms of presheaves of modules is
postcomposing with each in turn. -/
@[simp]
lemma postcomp_comp (d : M.Derivation φ)
    (f : M ⟶ N) (g : N ⟶ P) :
    d.postcomp (f ≫ g) = (d.postcomp f).postcomp g :=
  (rfl)

/-- If the integer `n` vanishes in the sections of `R` over `X`, a derivation kills the `n`-th
powers of these sections. -/
theorem d_pow_eq_zero_of_natCast_eq_zero (d : M.Derivation φ) {X : Dᵒᵖ} {n : ℕ}
    (hn : (n : R.obj X) = 0) (a : R.obj X) : d.d (a ^ n) = 0 := by
  let δ : _root_.Derivation ℤ (R.obj X) (M.obj X) :=
    .mk' (d.d (X := X)).toIntLinearMap fun a b ↦ d.d_mul a b
  have hδ (b : R.obj X) : δ b = d.d b := congr_fun (_root_.Derivation.coe_mk' _ _) b
  rw [← hδ]
  exact δ.map_pow_eq_zero_of_natCast_eq_zero hn a

/-- The universal property of a universal derivation `d : M.Derivation φ`: morphisms `M ⟶ N` of
presheaves of modules correspond to derivations into `N`, by postcomposition with `d`. -/
noncomputable def Universal.homEquiv
    {d : M.Derivation φ} (hd : d.Universal) (N : PresheafOfModulesOfCommRing.{v} R) :
    (M ⟶ N) ≃ N.Derivation φ where
  toFun f := d.postcomp f
  invFun d' := hd.desc d'
  left_inv _ := hd.postcomp_injective _ _ (hd.fac _)
  right_inv d' := hd.fac d'

/-- The bijection of a universal derivation `d` sends a morphism `f` to `d.postcomp f`. -/
@[simp]
lemma Universal.homEquiv_apply
    {d : M.Derivation φ} (hd : d.Universal) (f : M ⟶ N) :
    hd.homEquiv N f = d.postcomp f :=
  (rfl)

/-- The inverse bijection of a universal derivation is its descent map. -/
@[simp]
lemma Universal.homEquiv_symm_apply
    {d : M.Derivation φ} (hd : d.Universal) (d' : N.Derivation φ) :
    (hd.homEquiv N).symm d' = hd.desc d' :=
  (rfl)

end PresheafOfModulesOfCommRing.Derivation
