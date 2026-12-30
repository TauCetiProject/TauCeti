/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Pulling back shifted morphisms out of an object in degree `0` along an exact functor

Let `H : D ⥤ D'` be an exact functor between abelian categories, with derived functor `H'`, and
let `κ : V' ⟶ H V` be a comparison between objects of `D'` and `D`. For a complex `N` in the
derived category of `D`, write `Hⁿ(V, N)` for `ShiftedHom ((singleFunctor D 0).obj V) N n`; for
sheaves of `Λ`-modules and `V` the constant sheaf, this is the hypercohomology of `N`. The pullback
`H.mapShiftedHomSingle κ N n : Hⁿ(V, N) →+ Hⁿ(V', H' N)` is the map `x ↦ x.map H'` on shifted
morphisms, preceded by `κ` and the identification of `H'` on objects in degree `0` with `H`.

It is functorial in `H`, invariant under isomorphisms of functors, natural in `N` for all shifted
morphisms and in the source `V`, and linear over the scalars of `H`.

This is the analogue, for shifted morphisms into an arbitrary complex and with a comparison `κ`,
of Mathlib's `CategoryTheory.Abelian.Ext.mapExactFunctor`, and its composition and identity laws
follow `CategoryTheory.Abelian.Ext.comp_mapExactFunctor` and
`CategoryTheory.Abelian.Ext.id_mapExactFunctor` in
`Mathlib/Algebra/Homology/DerivedCategory/Ext/Map.lean`.

## Main declarations

* `CategoryTheory.Functor.mapShiftedHomSingle`: the pullback of shifted morphisms along an exact
  functor.
* `CategoryTheory.Functor.mapShiftedHomSingle_comp_apply`: functoriality in the exact functor.
* `CategoryTheory.Functor.mapShiftedHomSingle_congr`: isomorphic functors pull back in the same way.
* `CategoryTheory.Functor.mapShiftedHomSingle_id`: the identity functor pulls back by the identity.
* `CategoryTheory.Functor.mapShiftedHomSingle_naturality`: naturality for shifted morphisms of the
  target complex.
* `CategoryTheory.Functor.mapShiftedHomSingle_singleFunctor_map_comp`: naturality in the source.
* `CategoryTheory.Functor.mapShiftedHomSingle_smul`: linearity over the scalars of the functor.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₂ w₃ w₄

namespace CategoryTheory.Functor

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₃} D']
  (H : D ⥤ D') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {V : D} {V' : D'} (κ : V' ⟶ H.obj V)

/-- The pullback `Hⁿ(V, N) →+ Hⁿ(V', H' N)` of shifted morphisms along an exact functor
`H : D ⥤ D'` and a comparison `κ : V' ⟶ H V`, where `H'` is the derived functor of `H` and
`Hⁿ(V, N) = ShiftedHom V N n`: the image `x.map H'`, preceded by `κ` and the identification
of `H'` on objects in degree `0` with `H`. -/
noncomputable def mapShiftedHomSingle (N : DerivedCategory D) (n : ℤ) :
    ShiftedHom ((singleFunctor D 0).obj V) N n →+
      ShiftedHom ((singleFunctor D' 0).obj V') (H.mapDerivedCategory.obj N) n where
  toFun x := (singleFunctor D' 0).map κ ≫ (H.mapDerivedCategorySingleFunctor 0).inv.app V ≫
    x.map H.mapDerivedCategory
  map_zero' := by simp
  map_add' x y := by simp

/-- The pullback of `x` is `x.map H'`, preceded by `κ` and the identification of `H'` on
objects in degree `0`. -/
lemma mapShiftedHomSingle_apply (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H.mapShiftedHomSingle κ N n x = (singleFunctor D' 0).map κ ≫
      (H.mapDerivedCategorySingleFunctor 0).inv.app V ≫ x.map H.mapDerivedCategory :=
  (rfl)

/-- **The pullback is functorial.** Pulling back along `H ⋙ K` with the comparison
`κ₂ ≫ K κ₁` is pulling back along `H` and then along `K`, up to the comparison
`H' ⋙ K' ≅ (H ⋙ K)'` of derived functors. -/
lemma mapShiftedHomSingle_comp_apply {D'' : Type*} [Category* D''] [Abelian D'']
    [HasDerivedCategory.{w₄} D''] (K : D' ⥤ D'') [K.Additive] [PreservesFiniteLimits K]
    [PreservesFiniteColimits K] {V'' : D''} (κ₂ : V'' ⟶ K.obj V') (N : DerivedCategory D)
    {n : ℤ} (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    (H ⋙ K).mapShiftedHomSingle (κ₂ ≫ K.map κ) N n x =
      K.mapShiftedHomSingle κ₂ (H.mapDerivedCategory.obj N) n (H.mapShiftedHomSingle κ N n x) ≫
        ((mapDerivedCategoryCompIso H K).hom.app N)⟦n⟧' := by
  have h : (singleFunctor D'' 0).map (κ₂ ≫ K.map κ) ≫
      ((H ⋙ K).mapDerivedCategorySingleFunctor 0).inv.app V ≫
        (mapDerivedCategoryCompIso H K).inv.app _ =
      (singleFunctor D'' 0).map κ₂ ≫ (K.mapDerivedCategorySingleFunctor 0).inv.app V' ≫
        K.mapDerivedCategory.map ((singleFunctor D' 0).map κ ≫
          (H.mapDerivedCategorySingleFunctor 0).inv.app V) := by
    have := (K.mapDerivedCategorySingleFunctor 0).inv.naturality κ
    dsimp at this
    rw [mapDerivedCategorySingleFunctor_inv_app_comp_mapDerivedCategoryCompIso_inv_app,
      K.mapDerivedCategory.map_comp, ← reassoc_of% this, Functor.map_comp_assoc]
  rw [mapShiftedHomSingle_apply, mapShiftedHomSingle_apply, mapShiftedHomSingle_apply,
    ← x.map_naturality_1 (mapDerivedCategoryCompIso H K), ShiftedHom.comp_map]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map, Functor.map_comp,
    Category.assoc] at h ⊢
  rw [reassoc_of% h]

/-- **Isomorphic functors pull back in the same way**, up to the isomorphism of derived functors
induced by `φ : H ≅ H'`. -/
lemma mapShiftedHomSingle_congr {H' : D ⥤ D'} [H'.Additive] [PreservesFiniteLimits H']
    [PreservesFiniteColimits H'] (φ : H ≅ H') (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H'.mapShiftedHomSingle (κ ≫ φ.hom.app V) N n x =
      H.mapShiftedHomSingle κ N n x ≫ ((NatIso.mapDerivedCategory φ).hom.app N)⟦n⟧' := by
  have h : (singleFunctor D' 0).map (κ ≫ φ.hom.app V) ≫
      (H'.mapDerivedCategorySingleFunctor 0).inv.app V ≫
        (NatIso.mapDerivedCategory φ).inv.app ((singleFunctor D 0).obj V) =
      (singleFunctor D' 0).map κ ≫ (H.mapDerivedCategorySingleFunctor 0).inv.app V := by
    rw [NatIso.mapDerivedCategory_inv, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
      Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
    simp
  rw [mapShiftedHomSingle_apply, mapShiftedHomSingle_apply,
    ← x.map_naturality_1 (NatIso.mapDerivedCategory φ)]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc, reassoc_of% h]

/-- Pulling back along the identity functor with the identity comparison is the identity, up to
the identification `(𝟭 D)' ≅ 𝟭` of the derived functor of the identity. -/
lemma mapShiftedHomSingle_id (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    (𝟭 D).mapShiftedHomSingle (𝟙 V) N n x = x ≫ ((mapDerivedCategoryIdIso D).inv.app N)⟦n⟧' := by
  rw [mapShiftedHomSingle_apply, ← x.map_naturality_2 (mapDerivedCategoryIdIso D)]
  simp [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    mapDerivedCategoryIdIso_hom_app_singleFunctor_obj']

/-- **Naturality in the coefficient complex.** The pullback commutes with composition by any
shifted morphism `f : N ⟶ N'⟦m⟧` and its image under `H'`. -/
lemma mapShiftedHomSingle_naturality {N N' : DerivedCategory D} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) (f : ShiftedHom N N' m) (h : m + n = n') :
    H.mapShiftedHomSingle κ N' n' (x.comp f h) =
      (H.mapShiftedHomSingle κ N n x).comp (f.map H.mapDerivedCategory) h := by
  rw [mapShiftedHomSingle_apply, mapShiftedHomSingle_apply, ShiftedHom.map_comp]
  simp [ShiftedHom.comp]

/-- **Naturality in the source.** For `g : V₁ ⟶ V` and `g' : V₁' ⟶ V'` intertwining the
comparisons, `κ₁ ≫ H g = g' ≫ κ`, pulling back `g ≫ x` with `κ₁` is `g' ≫` the pullback of `x`
with `κ`, where `g` and `g'` are placed in degree `0`. -/
lemma mapShiftedHomSingle_singleFunctor_map_comp {V₁ : D} {V₁' : D'} (κ₁ : V₁' ⟶ H.obj V₁)
    (g : V₁ ⟶ V) (g' : V₁' ⟶ V') (hg : κ₁ ≫ H.map g = g' ≫ κ) (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H.mapShiftedHomSingle κ₁ N n ((singleFunctor D 0).map g ≫ x) =
      (singleFunctor D' 0).map g' ≫ H.mapShiftedHomSingle κ N n x := by
  have h := (H.mapDerivedCategorySingleFunctor 0).inv.naturality g
  dsimp at h
  rw [mapShiftedHomSingle_apply, mapShiftedHomSingle_apply]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, ← reassoc_of% h]
  rw [← Functor.map_comp_assoc, hg, Functor.map_comp_assoc]

/-- The pullback is linear over every ring of scalars for which `H` is linear. -/
@[simp]
lemma mapShiftedHomSingle_smul {R : Type*} [Ring R] [CategoryTheory.Linear R D]
    [CategoryTheory.Linear R D'] [H.Linear R] (N : DerivedCategory D) {n : ℤ} (r : R)
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H.mapShiftedHomSingle κ N n (r • x) = r • H.mapShiftedHomSingle κ N n x := by
  simp [mapShiftedHomSingle_apply]

end CategoryTheory.Functor
