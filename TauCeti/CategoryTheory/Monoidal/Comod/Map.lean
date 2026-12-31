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
commutes with corestriction along morphisms of comonoids. If `F` is fully faithful and the
cotensorators `F.obj (K ⊗ X) ⟶ F.obj K ⊗ F.obj X` are invertible, for instance if `F` is strong
monoidal, then the functor `F.mapComod K` is fully faithful, and its essential image consists of the
comodules whose underlying object is in the essential image of `F`: for example, finite-dimensional
comodules over a finite-dimensional coalgebra are the comodules over it in all vector spaces whose
underlying vector space is finite-dimensional.

## Main definitions and results

* `CategoryTheory.Functor.mapComod`: the functor `Comod C K ⥤ Comod D (F.obj K)`, with
  `CategoryTheory.Functor.mapComod_comp_forget` for its underlying functor.
* `CategoryTheory.Functor.mapComodCorestrictIso`: compatibility with corestriction.
* `CategoryTheory.Functor.essImage_mapComod_iff`: the essential image, for `F` fully faithful and
  with invertible cotensorators.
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
  [F.OplaxMonoidal] (K : C) [ComonObj K]

/-- An oplax monoidal functor `F` sends `K`-comodules to `F.obj K`-comodules. The coaction on
`F.obj M.X` is the image of the coaction on `M.X` followed by the cotensorator. -/
@[expose, simps]
def mapComod : Comod C K ⥤ Comod D (F.obj K) where
  obj M :=
    { X := F.obj M.X
      coact := F.map M.coact ≫ δ F K M.X
      coact_counit := by
        simp [← Comod.coact_counit_self M, -Comod.coact_counit_self]
      coact_comul := by
        simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso, obj.Δ_def]
        simpa [-Comod.coact_comul_self] using
          congr(F.map $(M.coact_comul_self) ≫ δ F (K ⊗ K) M.X ≫ δ F K K ▷ F.obj M.X) }
  map {M N} f :=
    { hom := F.map f.hom
      hom_coact := by
        rw [← F.map_comp_assoc, Comod.Hom.hom_coact_self]
        simp }
  map_id M := Comod.hom_ext (F.map_id _)
  map_comp f g := Comod.hom_ext (F.map_comp _ _)

/-- The underlying functor of `F.mapComod K` is `F` on underlying objects. -/
theorem mapComod_comp_forget :
    F.mapComod K ⋙ Comod.forget D (F.obj K) = Comod.forget C K ⋙ F :=
  (rfl)

instance [F.Faithful] : (F.mapComod K).Faithful where
  map_injective h := Comod.hom_ext (F.map_injective (congrArg Comod.Hom.hom h))

/-- The functor on comodules induced by `F` commutes with corestriction. -/
def mapComodCorestrictIso {K L : C} [ComonObj K] [ComonObj L] (f : K ⟶ L) [IsComonHom f] :
    Comod.corestrict f ⋙ F.mapComod L ≅ F.mapComod K ⋙ Comod.corestrict (F.map f) :=
  NatIso.ofComponents
    (fun M => Comod.isoMk (M := (F.mapComod L).obj ((Comod.corestrict f).obj M))
      (N := (Comod.corestrict (F.map f)).obj ((F.mapComod K).obj M)) (Iso.refl (F.obj M.X)) <| by
        -- Write the underlying objects as `F.obj M.X`, by `mapComod_obj_X` and `corestrict_obj_X`:
        -- they occur in the types of the morphisms, so `simp` does not rewrite them.
        change 𝟙 (F.obj M.X) ≫ (F.map M.coact ≫ δ F K M.X) ≫ F.map f ⊵ₗ F.obj M.X =
          (F.map (M.coact ≫ f ⊵ₗ M.X) ≫ δ F L M.X) ≫ F.obj L ⊴ₗ 𝟙 (F.obj M.X)
        simp)
    -- Both composites act by `F.map g.hom`, by `mapComod_map_hom` and `Comod.corestrict_map_hom`.
    -- As above, the underlying objects in the types keep `simp` from cancelling the identities.
    fun g => Comod.hom_ext ((Category.comp_id (F.map g.hom)).trans (Category.id_comp _).symm)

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

/-- For a fully faithful oplax monoidal functor `F`, the functor on `K`-comodules is full if the
cotensorators `F.obj (K ⊗ X) ⟶ F.obj K ⊗ F.obj X` are monomorphisms, for instance if `F` is strong
monoidal. -/
instance full_mapComod [F.Full] [F.Faithful] [∀ X, Mono (δ F K X)] : (F.mapComod K).Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := F.map_surjective g.hom
    refine ⟨{ hom := f, hom_coact := F.map_injective ?_ }, Comod.hom_ext hf⟩
    have h : F.map f ≫ F.map N.coact ≫ δ F K N.X =
        (F.map M.coact ≫ δ F K M.X) ≫ F.obj K ◁ F.map f := by
      rw [hf]
      -- The coactions are those of `mapComod_obj_coact`.
      exact g.hom_coact_self
    rw [← cancel_mono (δ F K N.X)]
    simpa using h

/-- Let `F` be a fully faithful oplax monoidal functor whose cotensorators
`F.obj (K ⊗ X) ⟶ F.obj K ⊗ F.obj X` are invertible, for instance a strong monoidal one. The
comodules over `F.obj K` which come from comodules over `K` are those whose underlying object is in
the essential image of `F`. -/
@[simp]
theorem essImage_mapComod_iff [F.Full] [F.Faithful] [∀ X, IsIso (δ F K X)]
    (N : Comod D (F.obj K)) : (F.mapComod K).essImage N ↔ F.essImage N.X := by
  refine ⟨fun ⟨M, ⟨e⟩⟩ => ⟨M.X, ⟨(Comod.forget D (F.obj K)).mapIso e⟩⟩, fun ⟨X, ⟨e⟩⟩ => ?_⟩
  -- Transport the comodule structure to `F.obj X`, and lift its coaction `d` along `F`.
  let d : F.obj X ⟶ F.obj K ⊗ F.obj X := (N.transport e).coact
  -- The axioms for `N.transport e`, whose underlying object is `F.obj X`, by `Comod.transport_X`.
  have hd₁ : d ≫ (F.map ε[K] ≫ η F) ▷ F.obj X = (λ_ (F.obj X)).inv :=
    obj.ε_def F K ▸ Comod.coact_counit_self (N.transport e)
  have hd₂ : d ≫ (F.map Δ[K] ≫ δ F K K) ▷ F.obj X =
      d ≫ F.obj K ◁ d ≫ (α_ (F.obj K) (F.obj K) (F.obj X)).inv :=
    obj.Δ_def F K ▸ Comod.coact_comul_self (N.transport e)
  obtain ⟨c, hc⟩ := F.map_surjective (d ≫ CategoryTheory.inv (δ F K X))
  replace hc : F.map c ≫ δ F K X = d := by simp [hc]
  let M : Comod C K :=
    { X := X
      coact := c
      coact_counit := F.map_injective <| by
        rw [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso,
          ← cancel_mono (F.map (λ_ X).hom), ← F.map_comp (λ_ X).inv, Iso.inv_hom_id, F.map_id,
          ← left_unitality_hom, ← Iso.inv_hom_id (λ_ (F.obj X)), ← hd₁, ← hc]
        simp
      coact_comul := F.map_injective <| by
        rw [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso]
        have : Mono (δ F (K ⊗ K) X ≫ δ F K K ▷ F.obj X) := by
          rw [δ_comp_δ_whiskerRight]
          infer_instance
        rw [← hc] at hd₂
        rw [← cancel_mono (δ F (K ⊗ K) X ≫ δ F K K ▷ F.obj X)]
        simpa using hd₂ }
  exact ⟨M, ⟨Comod.isoMk (M := (F.mapComod K).obj M) (N := N.transport e) (Iso.refl _) (by
    -- Write the underlying objects as `F.obj X`, by `mapComod_obj_X` and `Comod.transport_X`: they
    -- occur in the types of the morphisms, so `simp` does not rewrite them.
    change 𝟙 (F.obj X) ≫ d = (F.map c ≫ δ F K X) ≫ F.obj K ⊴ₗ 𝟙 (F.obj X)
    simp [hc]) ≪≫ N.transportIso e⟩⟩

end CategoryTheory.Functor
