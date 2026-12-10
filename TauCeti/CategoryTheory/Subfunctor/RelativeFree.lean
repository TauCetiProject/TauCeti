/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Relative free abelian functors

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`Subfunctor.relativeFreeMap u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`:
  the induced morphism, characterized on the cokernel projection.
* `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`:
  functoriality for maps of pairs `(V', U') ⟶ (V, U)`.
* `CategoryTheory.Subfunctor.relativeFreeIsoOfEq`: equal subfunctors give isomorphic relative free
  abelian functors.

## Provenance

Adapted from https://github.com/TauCetiProject/TauCeti/pull/53079 (weiwensangsang), which adapts
`grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.map`).
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- For a morphism `u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U : Subfunctor V`, the
induced morphism `ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` on relative free abelian functors. -/
noncomputable def Subfunctor.relativeFreeMap {V' V : C ⥤ Type w}
    {U' : Subfunctor V'} {U : Subfunctor V} (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.map _ _ (Functor.whiskerRight (Subfunctor.homOfLe h ≫ U.fromPreimage u)
    AddCommGrpCat.free) (Functor.whiskerRight u AddCommGrpCat.free) (by
      rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, Category.assoc,
        Subfunctor.fromPreimage_ι, Subfunctor.homOfLe_ι_assoc])

/-- `Subfunctor.relativeFreeMap u h` is induced by `ℤ[u] : ℤ[V'] ⟶ ℤ[V]` on cokernels. -/
@[reassoc (attr := simp)]
lemma Subfunctor.π_comp_relativeFreeMap {V' V : C ⥤ Type w}
    {U' : Subfunctor V'} {U : Subfunctor V} (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ Subfunctor.relativeFreeMap u h =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- The identity of `V` induces the identity of `ℤ[V] / ℤ[U]`. -/
@[simp]
lemma Subfunctor.relativeFreeMap_id {V : C ⥤ Type w} (U : Subfunctor V)
    (h : U ≤ U.preimage (𝟙 V) := (U.preimage_id).ge) :
    Subfunctor.relativeFreeMap (U' := U) (U := U) (𝟙 V) h = 𝟙 _ := by
  apply coequalizer.hom_ext; simp

/-- `Subfunctor.relativeFreeMap` is compatible with composition of maps of pairs. -/
@[simp]
lemma Subfunctor.relativeFreeMap_comp {V'' V' V : C ⥤ Type w}
    {U'' : Subfunctor V''} {U' : Subfunctor V'} {U : Subfunctor V}
    (v : V'' ⟶ V') (u : V' ⟶ V) (h₁ : U'' ≤ U'.preimage v) (h₂ : U' ≤ U.preimage u) :
    Subfunctor.relativeFreeMap v h₁ ≫ Subfunctor.relativeFreeMap u h₂ =
      Subfunctor.relativeFreeMap (v ≫ u)
        (by rw [Subfunctor.preimage_comp]; exact h₁.trans (Subfunctor.preimage_mono h₂ v)) := by
  apply coequalizer.hom_ext; simp [Functor.whiskerRight_comp]

/-- Equal subfunctors `U₁ = U₂` of `V` induce an isomorphism `ℤ[V] / ℤ[U₁] ≅ ℤ[V] / ℤ[U₂]`. -/
noncomputable def Subfunctor.relativeFreeIsoOfEq {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V}
    (h : U₁ = U₂) :
    cokernel (Functor.whiskerRight U₁.ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight U₂.ι AddCommGrpCat.free) where
  hom := Subfunctor.relativeFreeMap (𝟙 V) (h.le.trans U₂.preimage_id.ge)
  inv := Subfunctor.relativeFreeMap (𝟙 V) (h.ge.trans U₁.preimage_id.ge)
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The forward morphism of `Subfunctor.relativeFreeIsoOfEq h` is `relativeFreeMap (𝟙 V)`. -/
@[simp]
theorem Subfunctor.relativeFreeIsoOfEq_hom {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V} (h : U₁ = U₂) :
    (Subfunctor.relativeFreeIsoOfEq h).hom =
      Subfunctor.relativeFreeMap (𝟙 V) (h.le.trans U₂.preimage_id.ge) :=
  (rfl)

/-- The inverse morphism of `Subfunctor.relativeFreeIsoOfEq h` is `relativeFreeMap (𝟙 V)`. -/
@[simp]
theorem Subfunctor.relativeFreeIsoOfEq_inv {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V} (h : U₁ = U₂) :
    (Subfunctor.relativeFreeIsoOfEq h).inv =
      Subfunctor.relativeFreeMap (𝟙 V) (h.ge.trans U₁.preimage_id.ge) :=
  (rfl)

/-- Composing the cokernel projection with `(Subfunctor.relativeFreeIsoOfEq h).hom` yields the
cokernel projection for `U₂`. -/
@[reassoc]
theorem Subfunctor.π_comp_relativeFreeIsoOfEq_hom {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V}
    (h : U₁ = U₂) :
    cokernel.π (Functor.whiskerRight U₁.ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeIsoOfEq h).hom =
      cokernel.π (Functor.whiskerRight U₂.ι AddCommGrpCat.free) := by
  simp [Subfunctor.relativeFreeIsoOfEq]

/-- Composing the cokernel projection with `(Subfunctor.relativeFreeIsoOfEq h).inv` yields the
cokernel projection for `U₁`. -/
@[reassoc]
theorem Subfunctor.π_comp_relativeFreeIsoOfEq_inv {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V}
    (h : U₁ = U₂) :
    cokernel.π (Functor.whiskerRight U₂.ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeIsoOfEq h).inv =
      cokernel.π (Functor.whiskerRight U₁.ι AddCommGrpCat.free) := by
  simp [Subfunctor.relativeFreeIsoOfEq]

end CategoryTheory
