/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Relative free abelian functors

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`U'.relativeFreeMap U u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`, functorially in maps of pairs.

For instance, for nested subfunctors `W ≤ U ≤ V`, the maps of pairs `(U, W) ⟶ (V, W) ⟶ (V, U)`
induce the two arrows `ℤ[U] / ℤ[W] ⟶ ℤ[V] / ℤ[W] ⟶ ℤ[V] / ℤ[U]` of the exact sequence of the
triple `(V, U, W)`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`:
  the induced morphism, characterized on the cokernel projection.
* `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`:
  functoriality for maps of pairs `(V', U') ⟶ (V, U)`.

## References

The construction follows `New.Variety.relFreeAb.map` in
`src/Lib/Cohomology/Etale/RelativeChains.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC), and a first Tau Ceti formalization by
weiwensangsang.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Subfunctor

/-- For a morphism `u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U : Subfunctor V`, the
induced morphism `ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` on relative free abelian functors. -/
noncomputable def relativeFreeMap {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  have hsq : (homOfLe h ≫ U.fromPreimage u) ≫ U.ι = U'.ι ≫ u := by simp [fromPreimage_ι]
  cokernel.map _ _ (Functor.whiskerRight (homOfLe h ≫ U.fromPreimage u) AddCommGrpCat.free)
    (Functor.whiskerRight u AddCommGrpCat.free) <| by
      simpa only [Functor.whiskerRight_comp] using
        congrArg (Functor.whiskerRight · AddCommGrpCat.free) hsq

/-- `U'.relativeFreeMap U u h` is induced by `ℤ[u] : ℤ[V'] ⟶ ℤ[V]` on cokernels. -/
@[reassoc (attr := simp)]
lemma π_comp_relativeFreeMap {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ U'.relativeFreeMap U u h =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- The identity of `V` induces the identity of `ℤ[V] / ℤ[U]`. -/
@[simp]
lemma relativeFreeMap_id {V : C ⥤ Type w} (U : Subfunctor V) :
    U.relativeFreeMap U (𝟙 V) U.preimage_id.ge = 𝟙 _ := by
  simp only [relativeFreeMap, Functor.whiskerRight_id']
  exact cokernel.map_id _ _ _

/-- `Subfunctor.relativeFreeMap` is compatible with composition of maps of pairs. -/
@[reassoc (attr := simp)]
lemma relativeFreeMap_comp {V'' V' V : C ⥤ Type w} (U'' : Subfunctor V'') (U' : Subfunctor V')
    (U : Subfunctor V) (v : V'' ⟶ V') (u : V' ⟶ V) (h₁ : U'' ≤ U'.preimage v)
    (h₂ : U' ≤ U.preimage u) :
    U''.relativeFreeMap U' v h₁ ≫ U'.relativeFreeMap U u h₂ =
      U''.relativeFreeMap U (v ≫ u)
        (by simpa only [preimage_comp] using h₁.trans (U'.preimage_mono h₂ v)) :=
  (cancel_epi (cokernel.π _)).1 (by simp [Functor.whiskerRight_comp])

end Subfunctor

end CategoryTheory
