/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma

/-!
# The five lemma in `TopModuleCat`

`TopModuleCat.bijective_of_surjective_of_bijective_of_right_exact` is the five lemma for a morphism
of right exact sequences of topological modules. It concludes that the third vertical map is
bijective, if the first one is surjective and the second one is bijective.

## References

* `AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact` in `Mathlib.Algebra.FiveLemma`,
  the statement for additive groups.
-/

public section

open CategoryTheory

namespace TopModuleCat

variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- The five lemma for right exact rows of topological modules: in a morphism from the exact
sequence `X₁ → X₂ → X₃ → 0` to the exact sequence `Y₁ → Y₂ → Y₃ → 0`, if the first vertical map
is surjective and the second one is bijective, then the third one is bijective. -/
theorem bijective_of_surjective_of_bijective_of_right_exact
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TopModuleCat R} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {g₁ : Y₁ ⟶ Y₂}
    {g₂ : Y₂ ⟶ Y₃} {i₁ : X₁ ⟶ Y₁} {i₂ : X₂ ⟶ Y₂} {i₃ : X₃ ⟶ Y₃} (sq₁ : f₁ ≫ i₂ = i₁ ≫ g₁)
    (sq₂ : f₂ ≫ i₃ = i₂ ≫ g₂) (hf : Function.Exact f₁.hom f₂.hom)
    (hg : Function.Exact g₁.hom g₂.hom) (hi₁ : Function.Surjective i₁.hom)
    (hi₂ : Function.Bijective i₂.hom) (hf₂ : Function.Surjective f₂.hom)
    (hg₂ : Function.Surjective g₂.hom) : Function.Bijective i₃.hom :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
    f₁.hom.toLinearMap.toAddMonoidHom f₂.hom.toLinearMap.toAddMonoidHom
    g₁.hom.toLinearMap.toAddMonoidHom g₂.hom.toLinearMap.toAddMonoidHom
    i₁.hom.toLinearMap.toAddMonoidHom i₂.hom.toLinearMap.toAddMonoidHom
    i₃.hom.toLinearMap.toAddMonoidHom
    (AddMonoidHom.ext fun x ↦ (ConcreteCategory.congr_hom sq₁ x).symm)
    (AddMonoidHom.ext fun x ↦ (ConcreteCategory.congr_hom sq₂ x).symm) hf hg hi₁ hi₂ hf₂ hg₂

end TopModuleCat
