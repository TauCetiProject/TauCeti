/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal

/-!
# The square of relative diagonals along a fully faithful transformation

Let `α : F ⟶ F'` and `β : F' ⟶ H` be strong transformations of pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`. The relative diagonals of `α ≫ β` and of `β` sit in a square
```
  F ──── diagonal (α ≫ β) ───→ F ×_H F
  │                                │
  α                           selfMap α β
  ↓                                ↓
  F' ───── diagonal β ───────→ F' ×_H F'
```
where `selfMap α β` applies `α` to both factors, and the square commutes up to the invertible
modification `compDiagonalIso α β`. Over an object `X` where the component of `α` is fully faithful,
this square is 2-cartesian on fibres: the induced functor from the fibre of `F` to the fibre of the
2-fibre product `F' ×_{F' ×_H F'} (F ×_H F)` is an equivalence
(`isEquivalence_diagonalSquareLift_app`). For stacks in groupoids this is the statement that the
square of diagonals along a monomorphism is 2-cartesian (Stacks, Properties of Algebraic Stacks,
Lemma 100.8.6).

An object of the 2-fibre product over `X` is an object `x'` of `F'` together with an object
`(x₁, x₂, φ)` of `F ×_H F` and an isomorphism `(x', x', 𝟙) ≅ (α x₁, α x₂, φ)`, that is two
isomorphisms `e₁ : x' ≅ α x₁` and `e₂ : x' ≅ α x₂` with `β e₁ ≫ φ = β e₂`. When `α` is fully
faithful, `e₁⁻¹ ≫ e₂` is the image of a unique `ψ : x₁ ≅ x₂`, and the object is isomorphic to the
image of `x₁`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.selfMap`: the morphism `F ×_H F ⟶ F' ×_H F'` induced by `α`.
* `TauCeti.Stack.twoFiberProduct.compDiagonalIso`: the invertible modification
  `α ≫ diagonal β ≅ diagonal (α ≫ β) ≫ selfMap α β`.
* `TauCeti.Stack.twoFiberProduct.diagonalSquareLift`: the induced morphism
  `F ⟶ F' ×_{F' ×_H F'} (F ×_H F)`.
* `TauCeti.Stack.twoFiberProduct.isEquivalence_diagonalSquareLift_app`: its component over `X` is
  an equivalence when that of `α` is fully faithful.

## References

* Stacks Project, Properties of Algebraic Stacks, Lemma 100.8.6
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F F' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α : F ⟶ F') (β : F' ⟶ H)

/-! ### The morphism `F ×_H F ⟶ F' ×_H F'` -/

/-- The `2`-cell `(fst ≫ α) ≫ β ≅ (snd ≫ α) ≫ β` defining `selfMap α β`: the `2`-cell of
`F ×_H F`, reassociated. -/
def selfMapIso : (fst (α ≫ β) (α ≫ β) ≫ α) ≫ β ≅ (snd (α ≫ β) (α ≫ β) ≫ α) ≫ β :=
  α_ _ _ _ ≪≫ iso (α ≫ β) (α ≫ β) ≪≫ (α_ _ _ _).symm

/-- The morphism `F ×_H F ⟶ F' ×_H F'` of 2-fibre products induced by `α : F ⟶ F'` on both
factors: over `X` it sends `(x₁, x₂, φ)` to `(α x₁, α x₂, φ)`. -/
@[expose]
def selfMap : twoFiberProduct (α ≫ β) (α ≫ β) ⟶ twoFiberProduct β β :=
  lift β β _ _ (selfMapIso α β)

section selfMap

variable {α β} {X : LocallyDiscrete Cᵒᵖ} (k : (twoFiberProduct (α ≫ β) (α ≫ β)).obj X)

@[simp]
lemma selfMap_obj_fst :
    (((selfMap α β).app X).toFunctor.obj k).fst = (α.app X).toFunctor.obj k.fst :=
  (rfl)

@[simp]
lemma selfMap_obj_snd :
    (((selfMap α β).app X).toFunctor.obj k).snd = (α.app X).toFunctor.obj k.snd :=
  (rfl)

/-- The structure isomorphism of the image of `(x₁, x₂, φ)` under `selfMap α β` is `φ`. -/
@[simp]
lemma selfMap_obj_iso_hom : (((selfMap α β).app X).toFunctor.obj k).iso.hom = k.iso.hom := by
  -- The components of the associators of `Cat` are identities, only definitionally.
  change 𝟙 _ ≫ k.iso.hom ≫ 𝟙 _ = _
  simp

@[simp]
lemma selfMap_map_fst {k l : (twoFiberProduct (α ≫ β) (α ≫ β)).obj X} (m : k ⟶ l) :
    (((selfMap α β).app X).toFunctor.map m).fst = (α.app X).toFunctor.map m.fst :=
  (rfl)

@[simp]
lemma selfMap_map_snd {k l : (twoFiberProduct (α ≫ β) (α ≫ β)).obj X} (m : k ⟶ l) :
    (((selfMap α β).app X).toFunctor.map m).snd = (α.app X).toFunctor.map m.snd :=
  (rfl)

end selfMap

/-! ### The square of diagonals -/

/-- The first projection of the `2`-cell `compDiagonalIso α β`: both sides are `α`. -/
private def compDiagonalFstIso :
    (α ≫ diagonal β) ≫ fst β β ≅ (diagonal (α ≫ β) ≫ selfMap α β) ≫ fst β β :=
  α_ _ _ _ ≪≫ whiskerLeftIso α (diagonalCompFst β) ≪≫ ρ_ α ≪≫ (λ_ α).symm ≪≫
    whiskerRightIso (diagonalCompFst (α ≫ β)).symm α ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (liftCompFst β β _ _ (selfMapIso α β)).symm ≪≫ (α_ _ _ _).symm

/-- The second projection of the `2`-cell `compDiagonalIso α β`: both sides are `α`. -/
private def compDiagonalSndIso :
    (α ≫ diagonal β) ≫ snd β β ≅ (diagonal (α ≫ β) ≫ selfMap α β) ≫ snd β β :=
  α_ _ _ _ ≪≫ whiskerLeftIso α (diagonalCompSnd β) ≪≫ ρ_ α ≪≫ (λ_ α).symm ≪≫
    whiskerRightIso (diagonalCompSnd (α ≫ β)).symm α ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (liftCompSnd β β _ _ (selfMapIso α β)).symm ≪≫ (α_ _ _ _).symm

-- The unitors and associators, the components of `diagonalCompFst` and `liftCompFst`, and the
-- whiskered identity `α (𝟙 k)` are the components of `compDiagonalFstIso`, only definitionally.
private lemma compDiagonalFstIso_hom_app (X : LocallyDiscrete Cᵒᵖ) (k : F.obj X) :
    ((compDiagonalFstIso α β).hom.as.app X).toNatTrans.app k = 𝟙 ((α.app X).toFunctor.obj k) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (α.app X).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

-- As for `compDiagonalFstIso_hom_app`.
private lemma compDiagonalSndIso_hom_app (X : LocallyDiscrete Cᵒᵖ) (k : F.obj X) :
    ((compDiagonalSndIso α β).hom.as.app X).toNatTrans.app k = 𝟙 ((α.app X).toFunctor.obj k) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (α.app X).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

/-- The square of relative diagonals commutes: `α ≫ diagonal β ≅ diagonal (α ≫ β) ≫ selfMap α β`.
Over `X`, its component at `x` is the identity of `(α x, α x, 𝟙)`
(`diagonalSquareLift_obj_iso_hom_fst`, `diagonalSquareLift_obj_iso_hom_snd`). -/
def compDiagonalIso : α ≫ diagonal β ≅ diagonal (α ≫ β) ≫ selfMap α β :=
  isoMk β β (compDiagonalFstIso α β) (compDiagonalSndIso α β) (by
    ext X k
    -- The whiskered `2`-cells evaluated at `k`; the associators of `Cat` have identity
    -- components, only definitionally.
    change (β.app X).toFunctor.map (((compDiagonalFstIso α β).hom.as.app X).toNatTrans.app k) ≫
        𝟙 _ ≫ (((selfMap α β).app X).toFunctor.obj
          (((diagonal (α ≫ β)).app X).toFunctor.obj k)).iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ (((diagonal β).app X).toFunctor.obj ((α.app X).toFunctor.obj k)).iso.hom ≫ 𝟙 _ ≫
        (β.app X).toFunctor.map (((compDiagonalSndIso α β).hom.as.app X).toNatTrans.app k)
    rw [compDiagonalFstIso_hom_app, compDiagonalSndIso_hom_app, selfMap_obj_iso_hom,
      diagonal_app_obj_iso_hom, diagonal_app_obj_iso_hom]
    -- What remains are identities of objects of the fibre of `H` which agree only
    -- definitionally, so `simp` does not see the `Functor.map_id` redexes.
    erw [CategoryTheory.Functor.map_id]
    rfl)

/-- The morphism `F ⟶ F' ×_{F' ×_H F'} (F ×_H F)` induced by `α`, the relative diagonal of
`α ≫ β` and `compDiagonalIso α β`: over `X` it sends `x` to `(α x, (x, x, 𝟙), 𝟙)`. The square of
diagonals is 2-cartesian over `X` when this is an equivalence on the fibre over `X`. -/
@[expose]
def diagonalSquareLift : F ⟶ twoFiberProduct (diagonal β) (selfMap α β) :=
  lift _ _ α (diagonal (α ≫ β)) (compDiagonalIso α β)

section diagonalSquareLift

variable {α β} {X : LocallyDiscrete Cᵒᵖ}

@[simp]
lemma diagonalSquareLift_obj_fst (k : F.obj X) :
    (((diagonalSquareLift α β).app X).toFunctor.obj k).fst = (α.app X).toFunctor.obj k :=
  (rfl)

@[simp]
lemma diagonalSquareLift_obj_snd (k : F.obj X) :
    (((diagonalSquareLift α β).app X).toFunctor.obj k).snd =
      ((diagonal (α ≫ β)).app X).toFunctor.obj k :=
  (rfl)

/-- The structure isomorphism of the image of `x` under `diagonalSquareLift α β` has identity
first component. -/
@[simp]
lemma diagonalSquareLift_obj_iso_hom_fst (k : F.obj X) :
    (((diagonalSquareLift α β).app X).toFunctor.obj k).iso.hom.fst =
      𝟙 ((α.app X).toFunctor.obj k) :=
  compDiagonalFstIso_hom_app α β X k

/-- The structure isomorphism of the image of `x` under `diagonalSquareLift α β` has identity
second component. -/
@[simp]
lemma diagonalSquareLift_obj_iso_hom_snd (k : F.obj X) :
    (((diagonalSquareLift α β).app X).toFunctor.obj k).iso.hom.snd =
      𝟙 ((α.app X).toFunctor.obj k) :=
  compDiagonalSndIso_hom_app α β X k

@[simp]
lemma diagonalSquareLift_map_fst {k l : F.obj X} (u : k ⟶ l) :
    (((diagonalSquareLift α β).app X).toFunctor.map u).fst = (α.app X).toFunctor.map u :=
  (rfl)

@[simp]
lemma diagonalSquareLift_map_snd {k l : F.obj X} (u : k ⟶ l) :
    (((diagonalSquareLift α β).app X).toFunctor.map u).snd =
      ((diagonal (α ≫ β)).app X).toFunctor.map u :=
  (rfl)

/-- The component of `diagonalSquareLift α β` over any `X` is faithful: the image of `u` records
`u` as a morphism of `F ×_H F`. -/
instance faithful_diagonalSquareLift_app :
    ((diagonalSquareLift α β).app X).toFunctor.Faithful where
  map_injective {_ _} _ _ h := congrArg (fun m ↦ m.snd.fst) h

/-- The component of `diagonalSquareLift α β` over `X` is full when that of `α` is faithful. -/
instance full_diagonalSquareLift_app [(α.app X).toFunctor.Faithful] :
    ((diagonalSquareLift α β).app X).toFunctor.Full where
  map_surjective {k l} m := by
    -- A morphism `(a, (u₁, u₂))` between images has `a = α u₁` and `a = α u₂`, so `u₁ = u₂` by
    -- faithfulness, and it is the image of `u₁`.
    obtain ⟨a, ⟨u₁, u₂, w₁⟩, w⟩ := m
    have h₁ := congrArg CategoricalPullback.Hom.fst w
    have h₂ := congrArg CategoricalPullback.Hom.snd w
    simp only [comp_fst', comp_snd', diagonalSquareLift_obj_iso_hom_fst,
      diagonalSquareLift_obj_iso_hom_snd] at h₁ h₂
    -- The components of `diagonal β` and `selfMap α β` on morphisms are `a` and `α uᵢ`, only
    -- definitionally.
    replace h₁ : a ≫ 𝟙 _ = 𝟙 _ ≫ (α.app X).toFunctor.map u₁ := h₁
    replace h₂ : a ≫ 𝟙 _ = 𝟙 _ ≫ (α.app X).toFunctor.map u₂ := h₂
    simp only [Category.comp_id, Category.id_comp] at h₁ h₂
    obtain rfl : u₁ = u₂ := (α.app X).toFunctor.map_injective (h₁.symm.trans h₂)
    subst h₁
    exact ⟨u₁, rfl⟩

/-- The component of `diagonalSquareLift α β` over `X` is essentially surjective when that of `α`
is fully faithful. -/
instance essSurj_diagonalSquareLift_app [(α.app X).toFunctor.Full]
    [(α.app X).toFunctor.Faithful] : ((diagonalSquareLift α β).app X).toFunctor.EssSurj where
  mem_essImage z := by
    -- `(x', (x₁, x₂, φ), (e₁, e₂))` with `β e₁ ≫ φ = β e₂` is isomorphic to the image of `x₁`,
    -- through `e₁⁻¹` and `(𝟙, ψ)` for the lift `ψ : x₁ ≅ x₂` of `e₁⁻¹ ≫ e₂`.
    obtain ⟨x', ⟨x₁, x₂, φ⟩, e⟩ := z
    let e₁ : x' ≅ (α.app X).toFunctor.obj x₁ := ((fst β β).app X).toFunctor.mapIso e
    let e₂ : x' ≅ (α.app X).toFunctor.obj x₂ := ((snd β β).app X).toFunctor.mapIso e
    have hw : (β.app X).toFunctor.map e₁.hom ≫ φ.hom = (β.app X).toFunctor.map e₂.hom := by
      have h : (β.app X).toFunctor.map e₁.hom ≫
          (((selfMap α β).app X).toFunctor.obj ⟨x₁, x₂, φ⟩).iso.hom =
            (((diagonal β).app X).toFunctor.obj x').iso.hom ≫ (β.app X).toFunctor.map e₂.hom :=
        e.hom.w
      -- `selfMap_obj_iso_hom` is stated for objects of the fibre of the 2-fibre product, which
      -- `⟨x₁, x₂, φ⟩` is only definitionally, so it is instantiated before rewriting.
      have hs : (((selfMap α β).app X).toFunctor.obj ⟨x₁, x₂, φ⟩).iso.hom = φ.hom :=
        selfMap_obj_iso_hom _
      rw [hs, diagonal_app_obj_iso_hom] at h
      exact h.trans (Category.id_comp _)
    let ψ : x₁ ≅ x₂ :=
      (Functor.FullyFaithful.ofFullyFaithful (α.app X).toFunctor).preimageIso (e₁.symm ≪≫ e₂)
    refine ⟨x₁, ⟨CategoricalPullback.mkIso e₁.symm
      (CategoricalPullback.mkIso (Iso.refl x₁) ψ ?_) ?_⟩⟩
    · -- The structure isomorphism of the image of `x₁` in `F ×_H F` is an identity, only
      -- definitionally.
      change (β.app X).toFunctor.map ((α.app X).toFunctor.map (𝟙 x₁)) ≫ φ.hom =
        𝟙 _ ≫ (β.app X).toFunctor.map ((α.app X).toFunctor.map ψ.hom)
      simp [ψ, ← hw]
    · apply CategoricalPullback.hom_ext
      · rw [comp_fst', comp_fst', diagonalSquareLift_obj_iso_hom_fst]
        -- The first components of the images under `diagonal β` and `selfMap α β`.
        change e₁.inv ≫ e₁.hom = 𝟙 _ ≫ (α.app X).toFunctor.map (𝟙 x₁)
        simp
      · rw [comp_snd', comp_snd', diagonalSquareLift_obj_iso_hom_snd]
        -- As for the first components.
        change e₁.inv ≫ e₂.hom = 𝟙 _ ≫ (α.app X).toFunctor.map ψ.hom
        simp [ψ]

/-- **The square of diagonals along a fully faithful morphism is 2-cartesian.** Over `X` where the
component of `α : F ⟶ F'` is fully faithful, the comparison functor from the fibre of `F` to the
fibre of `F' ×_{F' ×_H F'} (F ×_H F)` is an equivalence (Stacks, Properties of Algebraic Stacks,
Lemma 100.8.6). -/
instance isEquivalence_diagonalSquareLift_app [(α.app X).toFunctor.Full]
    [(α.app X).toFunctor.Faithful] : ((diagonalSquareLift α β).app X).toFunctor.IsEquivalence :=
  { }

end diagonalSquareLift

end TauCeti.Stack.twoFiberProduct
