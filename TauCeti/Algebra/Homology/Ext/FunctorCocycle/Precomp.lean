/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle

/-!
# Pulling a 1-cocycle back along a natural transformation

For a 1-cocycle `D` from `F` to `G` and a natural transformation `α : F' ⟶ F`, the components
`α_c ≫ D(f)` form a 1-cocycle `D.precomp α` from `F'` to `G`, whose class is the pullback of the
class of `D` along `α`.

## Main definitions and statements

* `TauCeti.FunctorCocycle.precomp`: the 1-cocycle `f ↦ α_c ≫ D(f)`.
* `TauCeti.FunctorCocycle.precomp_extClass`: `(D.precomp α).extClass = α ∘ D.extClass`.
-/

public section

open CategoryTheory Abelian

universe w

namespace TauCeti.FunctorCocycle

variable {C : Type*} [Category* C] {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜]
  {F G F' : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- The 1-cocycle `f ↦ α_c ≫ D(f)` from `F'` to `G`, for a natural transformation `α : F' ⟶ F`. -/
def precomp (α : F' ⟶ F) : FunctorCocycle F' G where
  component {c d} f := α.app c ≫ D.component f
  cocycle_comp f g := by
    rw [D.cocycle_comp, Preadditive.comp_add, ← Category.assoc, α.naturality_assoc,
      Category.assoc]

/-- The component of `D.precomp α` at `f` is `α_c ≫ D(f)`. -/
@[simp]
theorem precomp_component (α : F' ⟶ F) {c d : C} (f : c ⟶ d) :
    (D.precomp α).component f = α.app c ≫ D.component f :=
  (rfl)

end TauCeti.FunctorCocycle

namespace TauCeti.FunctorCocycle

variable {C : Type*} [Category* C] {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{w} (C ⥤ 𝒜)]
  {F G F' : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- The class of `D.precomp α` is the pullback of the class of `D` along `α`. -/
theorem precomp_extClass (α : F' ⟶ F) :
    (D.precomp α).extClass = (Ext.mk₀ α).comp D.extClass (zero_add 1) := by
  have h := (D.precomp α).extClass_naturality D α (𝟙 G) fun f ↦ by
    rw [precomp_component, NatTrans.id_app, Category.comp_id]
  rwa [Ext.comp_mk₀_id] at h

end TauCeti.FunctorCocycle
