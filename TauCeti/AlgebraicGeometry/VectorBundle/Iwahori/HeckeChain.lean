/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Twist
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Sign

/-!
# Chains of elementary modifications of Iwahori bundles

Let `Dᵢ`, `i : σ`, be closed subschemes of `X`, let `γ_i : S ⟶ X`, `i : I`, be morphisms, for
instance the graphs of points of a curve, and let `μ_i ∈ {1, -1}`. This file defines chains

`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m`

of Iwahori bundles along the `Dᵢ`, in which the step `c i` is an elementary modification of sign
`μ_i` along `γ_i`, compatibly with the flags: for every `d : σ →₀ ℤ` the vector bundles
`E₀(d) ⤳ E₁(d) ⤳ ⋯ ⤳ E_m(d)` form a chain of elementary modifications of these signs. So for
`μ_i = 1` the bundle `E_{c i}(d)` is contained in `E_{c i + 1}(d)`, with a line bundle on `S` as
quotient, for every `d`, and for `μ_i = -1` it is the other way round. The `γ_i` may meet the `Dᵢ`.

Such a chain is a functor `C` from the poset `σ →₀ ℤ` to chains of modifications of vector bundles,
where `C(d)` is the chain of the `E_j(d)`.

## Main declarations

* `IsIwahoriHeckeChain`, `IwahoriHeckeChain`: the chains and their category;
* `IwahoriHeckeChain.bundleFunctor`: the `j`-th Iwahori bundle of a chain;
* the instance `HasShift (IwahoriHeckeChain D n U c γ μ) (σ →₀ ℤ)`: the fractional twists of all
  bundles of a chain;
* `IwahoriHeckeChain.const`: the constant chain of an Iwahori bundle, if there are no `γ_i`, and
  `IwahoriHeckeChain.constCompBundleFunctorIso`: its bundles are the given Iwahori bundle.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf (FixedRank)

universe w w' u

noncomputable section

variable {S X : Scheme.{u}} {σ : Type w} {I : Type w'} {m : ℕ}

/-- A functor `C` from the poset `σ →₀ ℤ` to chains of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of vector
bundles of rank `n` is a *chain of elementary modifications of Iwahori bundles* if every `E_j` is an
Iwahori bundle along the `Dᵢ` and if, for every `d`, the modifications of the vector bundles
`E_j(d)` are elementary of sign `μ i` along `γ i` in the step `c i`. As for
`ModificationChain.isElementaryOfSign`, the definition is intended for injective `c`. -/
structure IsIwahoriHeckeChain (D : σ → X.IdealSheafData) (n : ℕ) (U : Fin m → X.Opens)
    (c : I → Fin m) (γ : I → (S ⟶ X)) (μ : I → ℤˣ) (C : (σ →₀ ℤ) ⥤ ModificationChain n U) :
    Prop where
  /-- Every bundle of the chain, with its fractional twists, is an Iwahori bundle. -/
  isIwahoriChain (j : Fin (m + 1)) : IsIwahoriChain D n
    (C ⋙ ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
      ObjectProperty.ι _)
  /-- The modifications of all fractional twists are elementary with the prescribed signs. -/
  isElementaryOfSign (d : σ →₀ ℤ) : ModificationChain.isElementaryOfSign n U c γ μ (C.obj d)

variable (D : σ → X.IdealSheafData) (n : ℕ) (U : Fin m → X.Opens) (c : I → Fin m)
  (γ : I → (S ⟶ X)) (μ : I → ℤˣ)

/-- The category of chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of Iwahori bundles of rank `n` along the `Dᵢ` in
which the step `c i` is an elementary modification of sign `μ i` along `γ i`, at every `E_j(d)`. -/
abbrev IwahoriHeckeChain : Type _ :=
  ObjectProperty.FullSubcategory (C := (σ →₀ ℤ) ⥤ ModificationChain n U)
    (IsIwahoriHeckeChain D n U c γ μ)

variable {D n U c γ μ}

namespace IsIwahoriHeckeChain

variable {C : (σ →₀ ℤ) ⥤ ModificationChain n U}

/-- Translating a chain of elementary modifications of Iwahori bundles gives another one. -/
theorem translation_comp (hC : IsIwahoriHeckeChain D n U c γ μ C) (v : σ →₀ ℤ) :
    IsIwahoriHeckeChain D n U c γ μ (Shift.translation v ⋙ C) where
  isIwahoriChain j := (hC.isIwahoriChain j).translation_comp v
  isElementaryOfSign d := hC.isElementaryOfSign (d + v)

end IsIwahoriHeckeChain

/-- Chains of elementary modifications of Iwahori bundles are closed under isomorphism. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (C := (σ →₀ ℤ) ⥤ ModificationChain n U)
    (IsIwahoriHeckeChain D n U c γ μ) where
  of_iso e hC :=
    { isIwahoriChain j := (hC.isIwahoriChain j).of_iso (Functor.isoWhiskerRight e _)
      isElementaryOfSign d := ObjectProperty.prop_of_iso _ (e.app d) (hC.isElementaryOfSign d) }

namespace IwahoriHeckeChain

variable (D n U c γ μ) in
/-- The functor sending a chain of modifications of Iwahori bundles to its `j`-th Iwahori bundle. -/
-- The body is exposed because `bundleFunctor_obj_obj_map` and `bundleFunctor_map_hom_app` compare
-- morphisms between members of the `j`-th bundle with morphisms of the chains `C(d)`.
@[expose]
def bundleFunctor (j : Fin (m + 1)) : IwahoriHeckeChain D n U c γ μ ⥤ IwahoriBundle D n :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj
      (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        ObjectProperty.ι _))
    fun C ↦ C.property.isIwahoriChain j

/-- The member at `d` of the `j`-th Iwahori bundle is the `j`-th bundle of the chain `C(d)`. -/
@[simp]
theorem bundleFunctor_obj_obj_obj (j : Fin (m + 1)) (C : IwahoriHeckeChain D n U c γ μ)
    (d : σ →₀ ℤ) :
    ((bundleFunctor D n U c γ μ j).obj C).obj.obj d = ((C.obj.obj d).bundle j).obj.obj :=
  (rfl)

/-- The maps of the `j`-th Iwahori bundle are the `j`-th components of the maps of the chain. -/
@[simp]
theorem bundleFunctor_obj_obj_map (j : Fin (m + 1)) (C : IwahoriHeckeChain D n U c γ μ)
    {d d' : σ →₀ ℤ} (f : d ⟶ d') :
    ((bundleFunctor D n U c γ μ j).obj C).obj.map f = ((C.obj.map f).app j).hom :=
  (rfl)

/-- A morphism of chains acts on the `j`-th Iwahori bundle by its `j`-th components. -/
@[simp]
theorem bundleFunctor_map_hom_app (j : Fin (m + 1)) {C C' : IwahoriHeckeChain D n U c γ μ}
    (φ : C ⟶ C') (d : σ →₀ ℤ) :
    ((bundleFunctor D n U c γ μ j).map φ).hom.app d = ((φ.hom.app d).app j).hom :=
  (rfl)

/-- The vector bundle `E_j(d)` is the `j`-th bundle of the chain `C(d)`. -/
theorem toFixedRank_obj_bundleFunctor_obj (j : Fin (m + 1)) (C : IwahoriHeckeChain D n U c γ μ)
    (d : σ →₀ ℤ) : (IwahoriBundle.toFixedRank D n d).obj ((bundleFunctor D n U c γ μ j).obj C) =
      (C.obj.obj d).bundle j :=
  (rfl)

/-- The fractional twists form an action of `σ →₀ ℤ` on the category of chains of modifications of
Iwahori bundles, given by translation: in `C⟦v⟧` every `E_j` is replaced by `E_j⟦v⟧`, so that `C(d)`
is replaced by `C(d + v)`. -/
instance : HasShift (IwahoriHeckeChain D n U c γ μ) (σ →₀ ℤ) :=
  Shift.fullSubcategoryTranslationShift fun _ hC v ↦ IsIwahoriHeckeChain.translation_comp hC v

/-- The member at `d` of the twist by `v` is the chain `C(d + v)`. -/
@[simp]
theorem shiftFunctor_obj_obj_obj (C : IwahoriHeckeChain D n U c γ μ) (v d : σ →₀ ℤ) :
    (C⟦v⟧).obj.obj d = C.obj.obj (d + v) :=
  Shift.fullSubcategoryTranslationShift_shiftFunctor_obj_obj_obj _ C v d

/-- The maps between the members of the twist by `v` are maps between members of `C`. -/
theorem shiftFunctor_obj_obj_map (C : IwahoriHeckeChain D n U c γ μ) (v : σ →₀ ℤ)
    {d d' : σ →₀ ℤ} (f : d ⟶ d') (g : d + v ⟶ d' + v) : (C⟦v⟧).obj.map f = C.obj.map g :=
  Shift.fullSubcategoryTranslationShift_shiftFunctor_obj_obj_map _ C v f g

/-- The component at `d` of the twist by `v` of a morphism is its component at `d + v`. -/
@[simp]
theorem shiftFunctor_map_hom_app {C C' : IwahoriHeckeChain D n U c γ μ} (φ : C ⟶ C')
    (v d : σ →₀ ℤ) : (φ⟦v⟧').hom.app d = φ.hom.app (d + v) :=
  Shift.fullSubcategoryTranslationShift_shiftFunctor_map_hom_app _ φ v d

/-- The Iwahori bundles of the twist of a chain by `v` are the fractional twists by `v` of its
Iwahori bundles. -/
@[simp]
theorem bundleFunctor_obj_shiftFunctor_obj (C : IwahoriHeckeChain D n U c γ μ) (v : σ →₀ ℤ)
    (j : Fin (m + 1)) : (bundleFunctor D n U c γ μ j).obj (C⟦v⟧) =
      ((bundleFunctor D n U c γ μ j).obj C)⟦v⟧ :=
  (rfl)

/-- The twist by `v` of a morphism of chains acts on the `j`-th Iwahori bundle by the fractional
twist by `v`. -/
@[simp]
theorem bundleFunctor_map_shiftFunctor_map {C C' : IwahoriHeckeChain D n U c γ μ} (φ : C ⟶ C')
    (v : σ →₀ ℤ) (j : Fin (m + 1)) : (bundleFunctor D n U c γ μ j).map (φ⟦v⟧') =
      ((bundleFunctor D n U c γ μ j).map φ)⟦v⟧' :=
  (rfl)

/-- The comparison `C⟦0⟧ ≅ C` is given by the maps between the members of `C`. -/
theorem shiftFunctorZero_hom_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {d : σ →₀ ℤ}
    (f : d + 0 ⟶ d) :
    ((shiftFunctorZero (IwahoriHeckeChain D n U c γ μ) (σ →₀ ℤ)).hom.app C).hom.app d =
      C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorZero_hom_app_hom_app _ C f

/-- The comparison `C ≅ C⟦0⟧` is given by the maps between the members of `C`. -/
theorem shiftFunctorZero_inv_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {d : σ →₀ ℤ}
    (f : d ⟶ d + 0) :
    ((shiftFunctorZero (IwahoriHeckeChain D n U c γ μ) (σ →₀ ℤ)).inv.app C).hom.app d =
      C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorZero_inv_app_hom_app _ C f

/-- The comparison `C⟦v + w⟧ ≅ C⟦v⟧⟦w⟧` is given by the maps between the members of `C`. -/
theorem shiftFunctorAdd_hom_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v w d : σ →₀ ℤ}
    (f : d + (v + w) ⟶ d + w + v) :
    ((shiftFunctorAdd (IwahoriHeckeChain D n U c γ μ) v w).hom.app C).hom.app d = C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorAdd_hom_app_hom_app _ C f

/-- The comparison `C⟦v⟧⟦w⟧ ≅ C⟦v + w⟧` is given by the maps between the members of `C`. -/
theorem shiftFunctorAdd_inv_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v w d : σ →₀ ℤ}
    (f : d + w + v ⟶ d + (v + w)) :
    ((shiftFunctorAdd (IwahoriHeckeChain D n U c γ μ) v w).inv.app C).hom.app d = C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorAdd_inv_app_hom_app _ C f

/-- For `v = 0`, the comparison `C⟦v⟧ ≅ C` is given by the maps between the members of `C`. -/
theorem shiftFunctorZero'_hom_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v d : σ →₀ ℤ}
    (h : v = 0) (f : d + v ⟶ d) :
    ((shiftFunctorZero' (IwahoriHeckeChain D n U c γ μ) v h).hom.app C).hom.app d = C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorZero'_hom_app_hom_app _ C h f

/-- For `v = 0`, the comparison `C ≅ C⟦v⟧` is given by the maps between the members of `C`. -/
theorem shiftFunctorZero'_inv_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v d : σ →₀ ℤ}
    (h : v = 0) (f : d ⟶ d + v) :
    ((shiftFunctorZero' (IwahoriHeckeChain D n U c γ μ) v h).inv.app C).hom.app d = C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorZero'_inv_app_hom_app _ C h f

/-- For `v + w = u`, the comparison `C⟦u⟧ ≅ C⟦v⟧⟦w⟧` is given by the maps between the members of
`C`. -/
theorem shiftFunctorAdd'_hom_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v w u d : σ →₀ ℤ}
    (h : v + w = u) (f : d + u ⟶ d + w + v) :
    ((shiftFunctorAdd' (IwahoriHeckeChain D n U c γ μ) v w u h).hom.app C).hom.app d =
      C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorAdd'_hom_app_hom_app _ C h f

/-- For `v + w = u`, the comparison `C⟦v⟧⟦w⟧ ≅ C⟦u⟧` is given by the maps between the members of
`C`. -/
theorem shiftFunctorAdd'_inv_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v w u d : σ →₀ ℤ}
    (h : v + w = u) (f : d + w + v ⟶ d + u) :
    ((shiftFunctorAdd' (IwahoriHeckeChain D n U c γ μ) v w u h).inv.app C).hom.app d =
      C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorAdd'_inv_app_hom_app _ C h f

/-- For `v + w = 0`, the comparison `C⟦v⟧⟦w⟧ ≅ C` is given by the maps between the members of
`C`. -/
theorem shiftFunctorCompIsoId_hom_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v w d : σ →₀ ℤ}
    (h : v + w = 0) (f : d + w + v ⟶ d) :
    ((shiftFunctorCompIsoId (IwahoriHeckeChain D n U c γ μ) v w h).hom.app C).hom.app d =
      C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorCompIsoId_hom_app_hom_app _ C h f

/-- For `v + w = 0`, the comparison `C ≅ C⟦v⟧⟦w⟧` is given by the maps between the members of
`C`. -/
theorem shiftFunctorCompIsoId_inv_app_hom_app (C : IwahoriHeckeChain D n U c γ μ) {v w d : σ →₀ ℤ}
    (h : v + w = 0) (f : d ⟶ d + w + v) :
    ((shiftFunctorCompIsoId (IwahoriHeckeChain D n U c γ μ) v w h).inv.app C).hom.app d =
      C.obj.map f :=
  Shift.fullSubcategoryTranslationShift_shiftFunctorCompIsoId_inv_app_hom_app _ C h f

variable (D n U c γ μ) in
/-- The constant chain `E ⤳ E ⤳ ⋯ ⤳ E` of an Iwahori bundle `E`, all of whose modifications are the
identity. It satisfies the conditions along the `γ_i` if there are none. -/
-- The body is exposed because `const_obj_obj_map` and `const_map_hom_app` compare morphisms of the
-- members of the constant chain with morphisms of constant chains of vector bundles.
@[expose]
def const [IsEmpty I] : IwahoriBundle D n ⥤ IwahoriHeckeChain D n U c γ μ where
  obj E :=
    { obj :=
        { obj d := (ModificationChain.const n U).obj ((IwahoriBundle.toFixedRank D n d).obj E)
          map f := (ModificationChain.const n U).map (E.toFixedRankMap f)
          map_id _ := by rw [IwahoriBundle.toFixedRankMap_id, CategoryTheory.Functor.map_id]
          map_comp _ _ := by rw [← IwahoriBundle.toFixedRankMap_comp, Functor.map_comp] }
      property :=
        { -- The members of the `j`-th bundle of the constant chain are those of `E`, by definition,
          -- and its maps are those of `E` by `IwahoriBundle.toFixedRankMap_hom_hom`.
          isIwahoriChain _ := E.property.of_iso (NatIso.ofComponents
            (fun d ↦ Iso.refl (E.obj.obj d)) fun f ↦ (Category.comp_id _).trans
              ((E.toFixedRankMap_hom_hom f).symm.trans (Category.id_comp _).symm))
          isElementaryOfSign _ := ModificationChain.isElementaryOfSign_iff.mpr isEmptyElim } }
  map φ := ObjectProperty.homMk
    { app d := (ModificationChain.const n U).map ((IwahoriBundle.toFixedRank D n d).map φ)
      -- The maps of the two constant chains are images under `ModificationChain.const` by
      -- definition.
      naturality _ _ f := ((ModificationChain.const n U).map_commSq
        ⟨(IwahoriBundle.toFixedRankMap_naturality φ f).symm⟩).w }

/-- The member at `d` of the constant chain of `E` is the constant chain of `E(d)`. -/
@[simp]
theorem const_obj_obj_obj [IsEmpty I] (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    ((const D n U c γ μ).obj E).obj.obj d =
      (ModificationChain.const n U).obj ((IwahoriBundle.toFixedRank D n d).obj E) :=
  (rfl)

/-- The maps of the constant chain of `E` are those of `E`. -/
@[simp]
theorem const_obj_obj_map [IsEmpty I] (E : IwahoriBundle D n) {d d' : σ →₀ ℤ} (f : d ⟶ d') :
    ((const D n U c γ μ).obj E).obj.map f =
      (ModificationChain.const n U).map (E.toFixedRankMap f) :=
  (rfl)

/-- The components of the constant chain of a morphism are the constant chains of its components. -/
@[simp]
theorem const_map_hom_app [IsEmpty I] {E F : IwahoriBundle D n} (φ : E ⟶ F) (d : σ →₀ ℤ) :
    ((const D n U c γ μ).map φ).hom.app d =
      (ModificationChain.const n U).map ((IwahoriBundle.toFixedRank D n d).map φ) :=
  (rfl)

variable (D n U c γ μ) in
/-- Every Iwahori bundle of the constant chain of `E` is `E`, functorially in `E`. -/
def constCompBundleFunctorIso [IsEmpty I] (j : Fin (m + 1)) :
    const D n U c γ μ ⋙ bundleFunctor D n U c γ μ j ≅ 𝟭 _ :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
    -- The members of the two Iwahori bundles agree by definition, see `bundleFunctor_obj_obj_obj`
    -- and `const_obj_obj_obj`, and their maps agree by `IwahoriBundle.toFixedRankMap_hom_hom`.
    (fun d ↦ Iso.refl (E.obj.obj d)) fun f ↦ (Category.comp_id _).trans
      ((E.toFixedRankMap_hom_hom f).trans (Category.id_comp _).symm))) fun φ ↦ by
    ext d : 3
    -- Both sides are the component of `φ` at `d` by definition.
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The members of the isomorphism of a bundle of the constant chain of `E` with `E` are
identities. -/
@[simp]
theorem constCompBundleFunctorIso_hom_app_hom_app [IsEmpty I] (j : Fin (m + 1))
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    ((constCompBundleFunctorIso D n U c γ μ j).hom.app E).hom.app d = 𝟙 (E.obj.obj d) :=
  (rfl)

/-- The members of the isomorphism of `E` with a bundle of the constant chain of `E` are
identities. -/
@[simp]
theorem constCompBundleFunctorIso_inv_app_hom_app [IsEmpty I] (j : Fin (m + 1))
    (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    ((constCompBundleFunctorIso D n U c γ μ j).inv.app E).hom.app d = 𝟙 (E.obj.obj d) :=
  (rfl)

end IwahoriHeckeChain

end

end TauCeti.AlgebraicGeometry
