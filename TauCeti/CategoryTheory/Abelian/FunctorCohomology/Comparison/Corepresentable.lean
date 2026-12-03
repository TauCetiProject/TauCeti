/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Bijective cohomology comparisons for corepresentable functors

When `Y : C ⥤ Type w` is corepresented by `A : C` via `e : Y.CorepresentableBy A`, the additive
Yoneda lemma (`CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv`) turns a comparison
`(φ, β)` from `F` to `F'` and a map `u : Y' ⟶ φ ⋙ Y` into an additive homomorphism
`e.extComparisonValueHom φ β u : F.obj A →+ (Y' ⋙ AddCommGrpCat.free ⟶ F')`, evaluating on the
generator of `y ∈ Y'(B)` as `β.app B (F.map (e.homEquiv.symm (u.app B y)) x)`.

Because `ℤ[Y]` is projective, its positive-degree `Ext` groups vanish, so the comparison
`Extⁿ(ℤ[Y], F) ⟶ Extⁿ(ℤ[Y'], F')` along `ℤ[u]` is bijective in every degree if and only if
`e.extComparisonValueHom φ β u` is bijective and `Ext^{n+1}(ℤ[Y'], F')` vanishes for all `n`
(`bijective_extComparison_iff`). In particular, when `Y'` is also corepresented by `B : C'`,
bijectivity reduces to the induced map `F(A) → F'(B)`
(`bijective_extComparison_of_corepresentable`), and two comparisons into the same target `G` are
simultaneously bijective whenever a bijection `F₁(A₁) → F₂(A₂)` intertwines their pointwise
evaluation maps (`bijective_extComparison_transfer_iff`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean,
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.Comparison.homOfValue`,
  `homOfValue_app`, `isBijective_reprBy_iff`, `isBijective_of_repr`) and
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.Comparison.IsBijective.transfer`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Adapted to Mathlib's `Ext` and `CorepresentableBy`.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor.CorepresentableBy

section Single

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
  {Y : C ⥤ Type w} {Y' : C' ⥤ Type w} {A : C}

/-- For `e : Y.CorepresentableBy A`, a comparison `(φ, β)` from `F` to `F'`, and `u : Y' ⟶ φ ⋙ Y`,
the additive homomorphism `F(A) → (ℤ[Y'] ⟶ F')` sending `x ∈ F(A)` via the additive Yoneda
bijection to `ℤ[u] ≫ φ.whiskerLeft (freeHomAddEquiv⁻¹ x) ≫ β`. -/
def extComparisonValueHom (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    F.obj A →+ (Y' ⋙ AddCommGrpCat.free ⟶ F') where
  toFun x :=
    Functor.whiskerRight u AddCommGrpCat.free ≫
      (Functor.associator φ Y AddCommGrpCat.free).hom ≫
      φ.whiskerLeft ((e.freeHomAddEquiv F).symm x) ≫ β
  map_zero' := NatTrans.ext <| funext fun B ↦ by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, AddEquiv.map_zero, NatTrans.app_zero, Limits.zero_comp,
      Limits.comp_zero]
  map_add' x y := NatTrans.ext <| funext fun B ↦ by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Category.id_comp, AddEquiv.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]

/-- Evaluating `e.extComparisonValueHom φ β u x` on the generator of `y ∈ Y'(B)` gives
`β.app B (F.map (e.homEquiv.symm (u.app B y)) x)`. -/
lemma extComparisonValueHom_apply_app_of (e : Y.CorepresentableBy A)
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) {B : C'} (y : Y'.obj B) :
    (e.extComparisonValueHom φ β u x).app B (FreeAddCommGroup.of y) =
      β.app B (F.map (e.homEquiv.symm (u.app B y)) x) := by
  have hu : AddCommGrpCat.free.map (u.app B) (FreeAddCommGroup.of y) =
      FreeAddCommGroup.of (u.app B y) :=
    congrFun (FreeAddCommGroup.lift.symm_apply_apply (FreeAddCommGroup.of ∘ u.app B)) y
  calc (e.extComparisonValueHom φ β u x).app B (FreeAddCommGroup.of y)
      = β.app B ((((e.freeHomAddEquiv F).symm x).app (φ.obj B))
          (AddCommGrpCat.free.map (u.app B) (FreeAddCommGroup.of y))) := rfl
    _ = β.app B ((((e.freeHomAddEquiv F).symm x).app (φ.obj B))
          (FreeAddCommGroup.of (u.app B y))) := by rw [hu]
    _ = β.app B (F.map (e.homEquiv.symm (u.app B y)) x) :=
        congrArg (β.app B) (e.freeHomAddEquiv_symm_apply_app_of F x (u.app B y))

/-- For a corepresentable functor `Y` (via `e : Y.CorepresentableBy A`) and `u : Y' ⟶ φ ⋙ Y`, the
comparison `Extⁿ(ℤ[Y], F) ⟶ Extⁿ(ℤ[Y'], F')` is bijective in all degrees if and only if
`e.extComparisonValueHom φ β u : F(A) → (ℤ[Y'] ⟶ F')` is bijective and `Ext^{n+1}(ℤ[Y'], F')`
vanishes for all `n`. -/
lemma bijective_extComparison_iff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    (∀ n : ℕ, Function.Bijective (extComparison.{t, t'} φ β
        (Functor.whiskerRight u AddCommGrpCat.free ≫
          (Functor.associator φ Y AddCommGrpCat.free).hom) n)) ↔
      Function.Bijective (e.extComparisonValueHom φ β u) ∧
        ∀ n : ℕ, Subsingleton (Ext.{t'} (Y' ⋙ AddCommGrpCat.free) F' (n + 1)) := by
  have : Y.IsCorepresentable := e.isCorepresentable
  refine Nat.and_forall_add_one.symm.trans (and_congr ?_ (forall_congr' fun n ↦ ?_))
  · let e₀ : Ext.{t} (Y ⋙ AddCommGrpCat.free) F 0 ≃ F.obj A :=
      Ext.homEquiv₀.trans (e.freeHomAddEquiv F).toEquiv
    have hsq :
        extComparison.{t, t'} φ β (Functor.whiskerRight u AddCommGrpCat.free ≫
            (Functor.associator φ Y AddCommGrpCat.free).hom) 0 ∘ e₀.symm =
          Ext.mk₀ ∘ e.extComparisonValueHom φ β u := funext fun x ↦ by
      simp [e₀, extComparison_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        extComparisonValueHom, Category.assoc]
    have hmk₀ : Function.Bijective
        (Ext.mk₀ : (Y' ⋙ AddCommGrpCat.free ⟶ F') → Ext.{t'} (Y' ⋙ AddCommGrpCat.free) F' 0) :=
      Ext.homEquiv₀.symm.bijective
    rw [← e₀.symm.bijective.of_comp_iff, hsq, hmk₀.of_comp_iff']
  · have hsub : Subsingleton (Ext.{t} (Y ⋙ AddCommGrpCat.free) F (n + 1)) :=
      ⟨fun x y ↦ (Ext.eq_zero_of_projective x).trans (Ext.eq_zero_of_projective y).symm⟩
    exact ⟨fun h ↦ h.surjective.subsingleton,
      fun h ↦ ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, h.allEq _ y⟩⟩⟩

/-- If `Y` is corepresented by `A` and `Y'` is corepresented by `B`, then the comparison along
`ℤ[u]` is bijective in all degrees whenever the induced map `F(A) → F'(B)` on values is
bijective. -/
lemma bijective_extComparison_of_corepresentable
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (e : Y.CorepresentableBy A) {B : C'} (e' : Y'.CorepresentableBy B) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y)
    (hcoeff : Function.Bijective
      fun x : F.obj A ↦ β.app B (F.map (e.homEquiv.symm (u.app B (e'.homEquiv (𝟙 B)))) x)) :
    ∀ n : ℕ, Function.Bijective (extComparison.{t, t'} φ β
      (Functor.whiskerRight u AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom) n) := by
  have : Y'.IsCorepresentable := e'.isCorepresentable
  rw [e.bijective_extComparison_iff]
  refine ⟨?_, fun n ↦
    ⟨fun x y ↦ (Ext.eq_zero_of_projective x).trans (Ext.eq_zero_of_projective y).symm⟩⟩
  rw [← (e'.freeHomAddEquiv F').bijective.of_comp_iff']
  have hcomp :
      ⇑(e'.freeHomAddEquiv F') ∘ e.extComparisonValueHom φ β u =
        fun x : F.obj A ↦ β.app B (F.map (e.homEquiv.symm (u.app B (e'.homEquiv (𝟙 B)))) x) :=
    funext fun x ↦ by
      rw [Function.comp_apply, e'.freeHomAddEquiv_apply, e.extComparisonValueHom_apply_app_of]
  rwa [hcomp]

end Single

/-- Transfer of bijectivity between two comparisons into the same target coefficient functor `G`:
given corepresentable functors `Y₁` and `Y₂` with maps `u₁ : Y ⟶ φ₁ ⋙ Y₁` and `u₂ : Y ⟶ φ₂ ⋙ Y₂`
from the same `Y`, if a bijection `γ : F₁(A₁) → F₂(A₂)` intertwines their pointwise evaluation maps
into `G`, then the two comparisons are simultaneously bijective in all degrees. -/
lemma bijective_extComparison_transfer_iff
    {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
    {D : Type u''} [Category.{v''} D]
    [HasExt.{t} (C₁ ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C₂ ⥤ AddCommGrpCat.{w})]
    [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {F₁ : C₁ ⥤ AddCommGrpCat.{w}} {F₂ : C₂ ⥤ AddCommGrpCat.{w}} {G : D ⥤ AddCommGrpCat.{w}}
    {Y₁ : C₁ ⥤ Type w} {Y₂ : C₂ ⥤ Type w} {Y : D ⥤ Type w} {A₁ : C₁} {A₂ : C₂}
    (e₁ : Y₁.CorepresentableBy A₁) (e₂ : Y₂.CorepresentableBy A₂)
    {φ₁ : D ⥤ C₁} {φ₂ : D ⥤ C₂} (β₁ : φ₁ ⋙ F₁ ⟶ G) (β₂ : φ₂ ⋙ F₂ ⟶ G)
    (u₁ : Y ⟶ φ₁ ⋙ Y₁) (u₂ : Y ⟶ φ₂ ⋙ Y₂)
    {γ : F₁.obj A₁ → F₂.obj A₂} (hγ : Function.Bijective γ)
    (hcompat : ∀ (B : D) (y : Y.obj B) (x : F₁.obj A₁),
      β₁.app B (F₁.map (e₁.homEquiv.symm (u₁.app B y)) x) =
        β₂.app B (F₂.map (e₂.homEquiv.symm (u₂.app B y)) (γ x))) :
    (∀ n : ℕ, Function.Bijective (extComparison.{t, t''} φ₁ β₁
        (Functor.whiskerRight u₁ AddCommGrpCat.free ≫
          (Functor.associator φ₁ Y₁ AddCommGrpCat.free).hom) n)) ↔
      ∀ n : ℕ, Function.Bijective (extComparison.{t', t''} φ₂ β₂
        (Functor.whiskerRight u₂ AddCommGrpCat.free ≫
          (Functor.associator φ₂ Y₂ AddCommGrpCat.free).hom) n) := by
  have hsec :
      ⇑(e₁.extComparisonValueHom φ₁ β₁ u₁) = e₂.extComparisonValueHom φ₂ β₂ u₂ ∘ γ :=
    funext fun x ↦ NatTrans.ext <| funext fun B ↦ AddCommGrpCat.hom_ext <|
      FreeAddCommGroup.lift.symm.injective <| funext fun y ↦
        (e₁.extComparisonValueHom_apply_app_of φ₁ β₁ u₁ x y).trans
          ((hcompat B y x).trans (e₂.extComparisonValueHom_apply_app_of φ₂ β₂ u₂ (γ x) y).symm)
  rw [e₁.bijective_extComparison_iff, e₂.bijective_extComparison_iff, hsec, hγ.of_comp_iff]

end CategoryTheory.Functor.CorepresentableBy
