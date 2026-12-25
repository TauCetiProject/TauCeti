/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Lifting dominant morphisms to the normalization

A dominant map from a normal integral scheme lifts to the normalization of its target.
For a finite normalization this lift is unique, since the normalization is an isomorphism
over a dense open.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- A dominant morphism from a normal integral scheme lifts to the target's normalization
in its function field. -/
theorem exists_lift_toNormalization (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ l : X ⟶ (Y.fromSpecStalk (genericPoint Y)).normalization,
      l ≫ (Y.fromSpecStalk (genericPoint Y)).fromNormalization = f := by
  let ξ := X.fromSpecStalk (genericPoint X)
  let η := Y.fromSpecStalk (genericPoint Y)
  let ν := η.fromNormalization
  have : IsNormalScheme X := ⟨fun _ ↦ inferInstance, hX⟩
  let m := Spec.map f.functionFieldMap ≫ η.toNormalization
  have hm : ξ ≫ f = m ≫ ν := by simp [m, ν, η, ξ]
  let g := pullback.lift ξ m hm
  let p := pullback.fst f ν
  let d := ξ.normalizationDesc g p (by simp [g, p])
  refine ⟨inv ξ.fromNormalization ≫ d ≫ pullback.snd f ν, ?_⟩
  change (inv ξ.fromNormalization ≫ d ≫ pullback.snd f ν) ≫ ν = f
  rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc d,
    show d ≫ pullback.fst f ν = ξ.fromNormalization from Scheme.Hom.normalizationDesc_comp ..,
    IsIso.inv_hom_id_assoc]

/-- The lift of a dominant morphism from a normal integral scheme to a finite normalization
is unique. -/
theorem existsUnique_lift_toNormalization
    [IsFinite (Y.fromSpecStalk (genericPoint Y)).fromNormalization]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃! l : X ⟶ (Y.fromSpecStalk (genericPoint Y)).normalization,
      l ≫ (Y.fromSpecStalk (genericPoint Y)).fromNormalization = f := by
  obtain ⟨l, hl⟩ := exists_lift_toNormalization f hX
  refine ⟨l, hl, fun m hm ↦ ?_⟩
  let ν := (Y.fromSpecStalk (genericPoint Y)).fromNormalization
  have : IsDominant (m ≫ ν) := hm.symm ▸ ‹IsDominant f›
  exact IsModification.hom_ext ν (hm.trans hl.symm)

end TauCeti.AlgebraicGeometry
