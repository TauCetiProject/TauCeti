/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Comod.Basic

/-!
# Oplax monoidal functors on categories of comodules

An oplax monoidal functor `F : C ⥤ D` sends a comodule over a comonoid object `K` of `C` to a
comodule over the comonoid object `F.obj K` of `D`. This is the functor
`F.mapComod K : Comod C K ⥤ Comod D (F.obj K)`, the dual of `CategoryTheory.Functor.mapMod`. It
commutes with corestriction along morphisms of comonoids. If `F` is strong monoidal and fully
faithful, then so is `F.mapComod K`, and its essential image consists of the comodules whose
underlying object is in the essential image of `F`: for example, finite-dimensional comodules over
a finite-dimensional coalgebra are the comodules over it in all vector spaces whose underlying
vector space is finite-dimensional.

## Main definitions and results

* `CategoryTheory.Functor.mapComod`: the functor `Comod C K ⥤ Comod D (F.obj K)`.
* `CategoryTheory.Functor.mapComodCorestrictIso`: compatibility with corestriction.
* `CategoryTheory.Functor.essImage_mapComod_iff`: the essential image for `F` fully faithful.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory ComonObj TauCeti
open scoped Obj MonoidalLeftAction

namespace CategoryTheory.Functor

open OplaxMonoidal

attribute [local instance] obj.instComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)

section Oplax

variable [F.OplaxMonoidal] (K : C) [ComonObj K]

/-! The action of a monoidal category on itself is the tensor product, by definition. The next three
lemmas write the axioms of comodules for this action in terms of the tensor product. -/

variable {K} in
private theorem coact_counit_self (M : Comod C K) : M.coact ≫ ε[K] ▷ M.X = (λ_ M.X).inv :=
  M.coact_counit

variable {K} in
private theorem coact_comul_self (M : Comod C K) :
    M.coact ≫ Δ[K] ▷ M.X = M.coact ≫ K ◁ M.coact ≫ (α_ K K M.X).inv :=
  M.coact_comul

variable {K} in
private theorem hom_coact_self {M N : Comod C K} (f : M ⟶ N) :
    f.hom ≫ N.coact = M.coact ≫ K ◁ f.hom :=
  f.hom_coact

/-- Comultiplying after the image under `F` of a morphism `c : X ⟶ K ⊗ X`. -/
private theorem map_comp_comul {X : C} (c : X ⟶ K ⊗ X) :
    (F.map c ≫ δ F K X) ≫ (F.map Δ[K] ≫ δ F K K) ▷ F.obj X =
      F.map (c ≫ Δ[K] ▷ X) ≫ δ F (K ⊗ K) X ≫ δ F K K ▷ F.obj X := by
  rw [comp_whiskerRight, Category.assoc, δ_natural_left_assoc, F.map_comp, Category.assoc]

omit [ComonObj K] in
/-- Applying twice the image under `F` of a morphism `c : X ⟶ K ⊗ X`. -/
private theorem map_comp_whiskerLeft {X : C} (c : X ⟶ K ⊗ X) :
    (F.map c ≫ δ F K X) ≫ F.obj K ◁ (F.map c ≫ δ F K X) ≫ (α_ _ _ _).inv =
      F.map (c ≫ K ◁ c ≫ (α_ K K X).inv) ≫ δ F (K ⊗ K) X ≫ δ F K K ▷ F.obj X := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, δ_natural_right_assoc,
    associativity_inv, F.map_comp, F.map_comp, Category.assoc, Category.assoc]

/-- An oplax monoidal functor `F` sends `K`-comodules to `F.obj K`-comodules. The coaction on
`F.obj M.X` is the image of the coaction on `M.X` followed by the cotensorator. -/
@[expose, simps]
def mapComod : Comod C K ⥤ Comod D (F.obj K) where
  obj M :=
    { X := F.obj M.X
      coact := F.map M.coact ≫ δ F K M.X
      coact_counit := by
        simp [← coact_counit_self M]
      coact_comul := by
        -- The action is the tensor product, and `Δ[F.obj K]` is `F.map Δ[K] ≫ δ F K K`.
        change (F.map M.coact ≫ δ F K M.X) ≫ (F.map Δ[K] ≫ δ F K K) ▷ F.obj M.X =
          (F.map M.coact ≫ δ F K M.X) ≫ F.obj K ◁ (F.map M.coact ≫ δ F K M.X) ≫
            (α_ (F.obj K) (F.obj K) (F.obj M.X)).inv
        rw [map_comp_comul, map_comp_whiskerLeft, coact_comul_self] }
  map {M N} f :=
    { hom := F.map f.hom
      hom_coact := by
        -- The action of a monoidal category on itself is the tensor product.
        change F.map f.hom ≫ F.map N.coact ≫ δ F K N.X =
          (F.map M.coact ≫ δ F K M.X) ≫ F.obj K ◁ F.map f.hom
        rw [← F.map_comp_assoc, hom_coact_self, F.map_comp, Category.assoc, Category.assoc,
          δ_natural_right] }
  map_id M := Comod.hom_ext (F.map_id _)
  map_comp f g := Comod.hom_ext (F.map_comp _ _)

instance [F.Faithful] : (F.mapComod K).Faithful where
  map_injective h := Comod.hom_ext (F.map_injective (congrArg Comod.Hom.hom h))

/-- The functor on comodules induced by `F` commutes with corestriction. -/
def mapComodCorestrictIso {K L : C} [ComonObj K] [ComonObj L] (f : K ⟶ L) [IsComonHom f] :
    Comod.corestrict f ⋙ F.mapComod L ≅ F.mapComod K ⋙ Comod.corestrict (F.map f) :=
  NatIso.ofComponents
    (fun M => Comod.isoMk (M := (F.mapComod L).obj ((Comod.corestrict f).obj M))
      (N := (Comod.corestrict (F.map f)).obj ((F.mapComod K).obj M)) (Iso.refl (F.obj M.X)) <| by
        -- Write out the two coactions as morphisms into a tensor product.
        change 𝟙 _ ≫ (F.map M.coact ≫ δ F K M.X) ≫ F.map f ▷ F.obj M.X =
          (F.map (M.coact ≫ f ▷ M.X) ≫ δ F L M.X) ≫ F.obj L ◁ 𝟙 _
        simp)
    fun g => Comod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison with corestriction is the identity on underlying objects. -/
@[simp]
theorem mapComodCorestrictIso_hom_app_hom {K L : C} [ComonObj K] [ComonObj L] (f : K ⟶ L)
    [IsComonHom f] (M : Comod C K) :
    ((F.mapComodCorestrictIso f).hom.app M).hom = 𝟙 (F.obj M.X) :=
  (rfl)

/-- The inverse of the comparison with corestriction is the identity on underlying objects. -/
@[simp]
theorem mapComodCorestrictIso_inv_app_hom {K L : C} [ComonObj K] [ComonObj L] (f : K ⟶ L)
    [IsComonHom f] (M : Comod C K) :
    ((F.mapComodCorestrictIso f).inv.app M).hom = 𝟙 (F.obj M.X) :=
  (rfl)

end Oplax

variable [F.Monoidal] (K : C) [ComonObj K]

/-- A fully faithful strong monoidal functor is full on comodules. -/
instance [F.Full] [F.Faithful] : (F.mapComod K).Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := F.map_surjective g.hom
    refine ⟨{ hom := f, hom_coact := F.map_injective ?_ }, Comod.hom_ext hf⟩
    have h : F.map f ≫ F.map N.coact ≫ δ F K N.X =
        (F.map M.coact ≫ δ F K M.X) ≫ F.obj K ◁ F.map f := by
      rw [hf]
      -- The coactions are those of `mapComod_obj_coact`.
      exact hom_coact_self g
    -- The action of a monoidal category on itself is the tensor product.
    change F.map (f ≫ N.coact) = F.map (M.coact ≫ K ◁ f)
    rw [← cancel_mono (δ F K N.X), F.map_comp, F.map_comp, Category.assoc, Category.assoc, h,
      Category.assoc, δ_natural_right]

/-- For a fully faithful strong monoidal functor `F`, the comodules over `F.obj K` which come from
comodules over `K` are those whose underlying object is in the essential image of `F`. -/
theorem essImage_mapComod_iff [F.Full] [F.Faithful] (N : Comod D (F.obj K)) :
    (F.mapComod K).essImage N ↔ F.essImage N.X := by
  refine ⟨fun ⟨M, ⟨e⟩⟩ => ⟨M.X, ⟨(Comod.forget D (F.obj K)).mapIso e⟩⟩, fun ⟨X, ⟨e⟩⟩ => ?_⟩
  -- Transport the comodule structure to `F.obj X`, and lift its coaction `d` along `F`.
  let d : F.obj X ⟶ F.obj K ⊗ F.obj X := (N.transport e).coact
  -- The counit and the comultiplication of `F.obj K` are the images of those of `K`.
  have hd₁ : d ≫ (F.map ε[K] ≫ η F) ▷ F.obj X = (λ_ (F.obj X)).inv :=
    coact_counit_self (N.transport e)
  have hd₂ : d ≫ (F.map Δ[K] ≫ δ F K K) ▷ F.obj X =
      d ≫ F.obj K ◁ d ≫ (α_ (F.obj K) (F.obj K) (F.obj X)).inv :=
    coact_comul_self (N.transport e)
  obtain ⟨c, hc⟩ := F.map_surjective (d ≫ LaxMonoidal.μ F K X)
  replace hc : F.map c ≫ δ F K X = d := by simp [hc]
  let M : Comod C K :=
    { X := X
      coact := c
      coact_counit := F.map_injective <| by
        -- The action of a monoidal category on itself is the tensor product.
        change F.map (c ≫ ε[K] ▷ X) = F.map (λ_ X).inv
        rw [Functor.Monoidal.map_leftUnitor_inv, ← hd₁, ← hc]
        simp
      coact_comul := F.map_injective <| by
        -- The action of a monoidal category on itself is the tensor product.
        change F.map (c ≫ Δ[K] ▷ X) = F.map (c ≫ K ◁ c ≫ (α_ K K X).inv)
        rw [← hc, map_comp_comul, map_comp_whiskerLeft] at hd₂
        rwa [← cancel_mono (δ F (K ⊗ K) X ≫ δ F K K ▷ F.obj X)] }
  exact ⟨M, ⟨Comod.isoMk (M := (F.mapComod K).obj M) (N := N.transport e) (Iso.refl _) (by
    -- Write out the two coactions on `F.obj X` as morphisms into a tensor product.
    change 𝟙 _ ≫ d = (F.map c ≫ δ F K X) ≫ F.obj K ◁ 𝟙 _
    simp [hc]) ≪≫ N.transportIso e⟩⟩

end CategoryTheory.Functor
