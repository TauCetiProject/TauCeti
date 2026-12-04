/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Isomorphisms of categorical pullbacks

For functors `F : A ⥤ B` and `G : C ⥤ B`, a morphism `x ⟶ y` of the categorical pullback `F ⊡ G`
is a pair of morphisms compatible with the isomorphisms `x.iso` and `y.iso`
(`CategoryTheory.Limits.CategoricalPullback.Hom.w`). When the morphism is an isomorphism, so are
its two components, and this compatibility holds as an equation of isomorphisms.

## Main results

* `CategoryTheory.Limits.CategoricalPullback.mapIso_asIso_fst_trans_iso`: for an isomorphism
  `f : x ⟶ y` of `F ⊡ G` with components `f₁` and `f₂`, `F f₁ ≪≫ y.iso = x.iso ≪≫ G f₂`.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] {F : A ⥤ B} {G : C ⥤ B}

/-- The compatibility square of an isomorphism `f : x ⟶ y` of `F ⊡ G`, as an equation of
isomorphisms: `F f₁ ≪≫ y.iso = x.iso ≪≫ G f₂`, where `f₁` and `f₂` are the components of `f`. -/
lemma mapIso_asIso_fst_trans_iso {x y : F ⊡ G} (f : x ⟶ y) [IsIso f] :
    F.mapIso (asIso f.fst) ≪≫ y.iso = x.iso ≪≫ G.mapIso (asIso f.snd) := by
  ext
  simp

end CategoryTheory.Limits.CategoricalPullback
