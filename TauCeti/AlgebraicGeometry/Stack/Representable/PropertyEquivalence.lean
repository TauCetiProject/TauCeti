/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence

/-!
# Representable properties under equivalence of the source

Equivalences of the source over a fixed target preserve representable properties.

The result is adapted from GromovWitten, Stacks/EquivalenceProperties.lean, to the
pseudofunctor and 2-fibre product APIs of Tau Ceti.
-/

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- Equivalences of source pseudofunctors over a fixed target preserve representable properties.
The pullback comparison over each test scheme is a fibrewise equivalence and commutes with
the projection to the test scheme. -/
theorem representableProperty_iff_of_sourceEquiv {P : MorphismProperty SchemePresheaf.{u}}
    {F F' G : SchPseudofunctor.{u}} {f : F ⟶ G} {f' : F' ⟶ G}
    (κ : F' ⟶ F) (e : f' ≅ κ ≫ f) [∀ U, (κ.app U).toFunctor.IsEquivalence] :
    RepresentableProperty P f' ↔ RepresentableProperty P f := by
  have hrep := isRepresentableBySpaces_iff_of_sourceEquiv κ e
  rw [representableProperty_iff, representableProperty_iff]
  constructor
  · intro hf'
    refine ⟨hrep.1 hf'.1, fun T y H φ a hφ ha ↦ ?_⟩
    let m := twoFiberProduct.mapRight.{u + 1, u} y κ e
    let E := m.equivalenceOfIsEquivalence
    have hφ' (U : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (((φ ≫ E.inv).app U).toFunctor).IsEquivalence := by
      have := hφ U
      rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app,
        Functor.toCatHom_toFunctor]
      infer_instance
    apply hf'.2 y (φ ≫ E.inv) a hφ'
    rw [← ha]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
      whiskerLeftIso φ (whiskerLeftIso E.inv
        (twoFiberProduct.mapRightCompFst.{u + 1, u} y κ e).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _))
  · intro hf
    refine ⟨hrep.2 hf.1, fun T y H φ a hφ ha ↦ ?_⟩
    let m := twoFiberProduct.mapRight.{u + 1, u} y κ e
    apply hf.2 y (φ ≫ m) a
    · intro U
      have := hφ U
      rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
      infer_instance
    · rw [← ha]
      exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso φ (twoFiberProduct.mapRightCompFst.{u + 1, u} y κ e))

end TauCeti.AlgebraicGeometry
