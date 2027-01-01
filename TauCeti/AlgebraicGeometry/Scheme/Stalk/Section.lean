/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Stalk maps along a section

Let `σ` be a section of a morphism of schemes `f : X ⟶ S`. At a point `s` of `S`, the stalk maps
`𝒪_{S,f (σ s)} ⟶ 𝒪_{X,σ s} ⟶ 𝒪_{S,s}` of `f` and `σ` compose to the canonical isomorphism given by
`f (σ s) = s` (`AlgebraicGeometry.Scheme.Hom.stalkMap_comp_stalkMap_of_section`). So each local ring
of `S` is a retract of the local ring of `X` at the image point.
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- If `σ` is a section of `f`, the stalk map of `f` at `σ s` followed by the stalk map of `σ` at
`s` is the canonical isomorphism between the stalks at the equal points `f (σ s)` and `s`. -/
@[reassoc]
public theorem stalkMap_comp_stalkMap_of_section {X S : Scheme.{u}} (f : X ⟶ S) {σ : S ⟶ X}
    (hσ : σ ≫ f = 𝟙 S) (s : S) :
    f.stalkMap (σ s) ≫ σ.stalkMap s =
      (S.presheaf.stalkCongr (.of_eq (by simp [← comp_apply, hσ]))).hom := by
  rw [← stalkMap_comp, stalkMap_congr_hom _ _ hσ, stalkMap_id]
  -- the identity is on the stalk at `s`, which is `(𝟙 S) s` by definition
  exact Category.comp_id _

end AlgebraicGeometry.Scheme.Hom
