/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

/-!
# External products along right-whiskered natural transformations and pairings

This file completes the compatibility of comparison maps with external products for functors
restricted from a third category `A` along a natural transformation `η : Θ' ⟶ φ ⋙ Θ`:

* `CategoryTheory.objectwiseTensor.whiskerRight`: right whiskering `η : Θ₁ ⟶ Θ₂` with an
  objectwise tensor product `N ⊗ N'` factors as `(η ◫ N) ⊗ (η ◫ N')`.
* `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct_of_eq`: source naturality of the total
  external product along a map `γ : L ⟶ M ⊗ N` factoring as `γ' ≫ (α ⊗ β)`.
* `CategoryTheory.Functor.totalExtComparison_externalProduct_comp_mk₀`: compatibility of total
  comparison maps with external products pushed forward along pairings `μ : F ⊗ G ⟶ K` and
  `μ' : F' ⊗ G' ⟶ K'`.
* `CategoryTheory.Functor.extComparison_externalProduct_whiskerRight` and
  `CategoryTheory.Functor.totalExtComparison_externalProduct_whiskerRight`: for `Θ : C ⥤ A`,
  `Θ' : C' ⥤ A`, `η : Θ' ⟶ φ ⋙ Θ`, and `N, N' : A ⥤ AddCommGrpCat` with `N` of flat values,
  pulling back `x ∪_μ y` along `(φ, β)` and `η ◫ (N ⊗ N')` equals the `μ'`-product of the
  pull-backs of `x` along `η ◫ N` and of `y` along `η ◫ N'`, in both `Ext` and `TotalExt`.

## Provenance

Adapted from `New.Variety.Comparison.pull_cup` (`src/Lib/Cohomology/Hodge/CupProduct.lean`) in
`grh-lean` (https://github.com/lsernau/grh-lean, commit `e4a38e1fd292c45690e455458c58cca52d646a87`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u' v₃ u₃

namespace CategoryTheory

/-- Right whiskering a natural transformation `η : Θ₁ ⟶ Θ₂` with an objectwise tensor product
`N ⊗ N'` agrees with the tensor product of the right whiskerings `η ◫ N` and `η ◫ N'`. -/
theorem objectwiseTensor.whiskerRight {C' : Type u'} [Category.{v'} C'] {A : Type u₃}
    [Category.{v₃} A] {Θ₁ Θ₂ : C' ⥤ A} (η : Θ₁ ⟶ Θ₂) (N N' : A ⥤ AddCommGrpCat.{w}) :
    Functor.whiskerRight η (((objectwiseTensor A).obj N).obj N') =
      (((objectwiseTensor C').map (Functor.whiskerRight η N)).app (Θ₁ ⋙ N') ≫
        ((objectwiseTensor C').obj (Θ₂ ⋙ N)).map (Functor.whiskerRight η N') :
          Θ₁ ⋙ ((objectwiseTensor A).obj N).obj N' ⟶ _) :=
  NatTrans.ext (funext fun _ ↦ AddCommGrpCat.tensor_hom_ext fun _ _ ↦ rfl)

namespace Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {M N F G M' N' L : C ⥤ AddCommGrpCat.{w}}

/-- Source naturality of `TotalExt.externalProduct` along a map `γ : L ⟶ M ⊗ N` factoring as
`γ' ≫ (α ⊗ β)`. -/
theorem mk₀_comp_externalProduct_of_eq [M.HasFlatValues] [G.HasFlatValues] [M'.HasFlatValues]
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) (α : M' ⟶ M) (β : N' ⟶ N)
    {γ : L ⟶ ((objectwiseTensor C).obj M).obj N}
    {γ' : L ⟶ ((objectwiseTensor C).obj M').obj N'}
    (hγ : γ' ≫ ((objectwiseTensor C).map α).app N' ≫ ((objectwiseTensor C).obj M).map β = γ) :
    comp (mk₀ γ) (externalProduct x y) =
      comp (mk₀ γ') (externalProduct (comp (mk₀ α) x) (comp (mk₀ β) y)) := by
  rw [mk₀_comp_externalProduct, ← comp_assoc, mk₀_comp_mk₀, hγ]

end Abelian.TotalExt

namespace Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F G K : C ⥤ AddCommGrpCat.{w}} {F' G' K' : C' ⥤ AddCommGrpCat.{w}}

/-- **Total comparison maps respect paired external products.** If `(φ, βF)`, `(φ, βG)`, `(φ, βK)`
intertwine pairings `μ : F ⊗ G ⟶ K` and `μ' : F' ⊗ G' ⟶ K'`, then `totalExtComparison` carries
`externalProduct x y · mk₀ μ` to `externalProduct (pull x) (pull y) · mk₀ μ'`. -/
theorem totalExtComparison_externalProduct_comp_mk₀ {M M' : C ⥤ AddCommGrpCat.{w}}
    {N₁ N₂ : C' ⥤ AddCommGrpCat.{w}} [G.HasFlatValues] [G'.HasFlatValues]
    [M.HasFlatValues] [N₁.HasFlatValues] (φ : C' ⥤ C)
    (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG ≫
      μ' = φ.whiskerLeft μ ≫ βK)
    (α₁ : N₁ ⟶ φ ⋙ M) (α₂ : N₂ ⟶ φ ⋙ M') (x : TotalExt.{t} M F) (y : TotalExt.{t} M' G) :
    totalExtComparison φ βK (((objectwiseTensor C').map α₁).app N₂ ≫
        ((objectwiseTensor C').obj (φ ⋙ M)).map α₂ :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj M).obj M')
        (TotalExt.comp (TotalExt.externalProduct x y) (TotalExt.mk₀ μ)) =
      TotalExt.comp (TotalExt.externalProduct (totalExtComparison φ βF α₁ x)
        (totalExtComparison φ βG α₂ y)) (TotalExt.mk₀ μ') := by
  let βFG : φ ⋙ ((objectwiseTensor C).obj F).obj G ⟶ ((objectwiseTensor C').obj F').obj G' :=
    ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG
  have hμ' : φ.whiskerLeft μ ≫ βK = βFG ≫ μ' :=
    hμ.symm.trans (Category.assoc (((objectwiseTensor C').map βF).app (φ ⋙ G))
      (((objectwiseTensor C').obj F').map βG) μ').symm
  exact (totalExtComparison_comp_mk₀ φ (β := βFG) (β' := βK) (γ := μ) (γ' := μ') hμ'
    (((objectwiseTensor C').map α₁).app N₂ ≫ ((objectwiseTensor C').obj (φ ⋙ M)).map α₂ :
      _ ⟶ φ ⋙ ((objectwiseTensor C).obj M).obj M')
    (TotalExt.externalProduct x y)).trans
    (congrArg (fun z ↦ TotalExt.comp z (TotalExt.mk₀ μ'))
      (totalExtComparison_externalProduct φ βF βG α₁ α₂ x y))

/-- **Comparison maps respect external products along right-whiskered natural transformations
(homogeneous `Ext`).** For `η : Θ' ⟶ φ ⋙ Θ` and `N, N' : A ⥤ AddCommGrpCat` with `N` of flat
values, pulling back `Ext.externalProduct μ x y h` along `(φ, βK)` and `η ◫ (N ⊗ N')` equals the
`μ'`-product of the pull-backs along `η ◫ N` and `η ◫ N'`. -/
theorem extComparison_externalProduct_whiskerRight {A : Type u₃} [Category.{v₃} A]
    [G.HasFlatValues] [G'.HasFlatValues] {N N' : A ⥤ AddCommGrpCat.{w}} [N.HasFlatValues]
    (φ : C' ⥤ C) (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG ≫
      μ' = φ.whiskerLeft μ ≫ βK)
    {Θ : C ⥤ A} {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ) {a b n : ℕ}
    (x : Ext.{t} (Θ ⋙ N) F a) (y : Ext.{t} (Θ ⋙ N') G b) (h : a + b = n) :
    extComparison φ βK (whiskerRight η (((objectwiseTensor A).obj N).obj N')) n
        (Ext.externalProduct μ x y h) =
      Ext.externalProduct μ' (extComparison φ βF (whiskerRight η N) a x)
        (extComparison φ βG (whiskerRight η N') b y) h := by
  have hη : whiskerRight η (((objectwiseTensor A).obj N).obj N') =
      (((objectwiseTensor C').map (whiskerRight η N)).app (Θ' ⋙ N') ≫
        ((objectwiseTensor C').obj (φ ⋙ Θ ⋙ N)).map (whiskerRight η N') :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')) :=
    objectwiseTensor.whiskerRight η N N'
  rw [hη]
  exact extComparison_externalProduct φ βF βG βK hμ x y
    (whiskerRight η N) (whiskerRight η N') h

/-- **Comparison maps respect external products along right-whiskered natural transformations
(`TotalExt`).** For `η : Θ' ⟶ φ ⋙ Θ` and `N, N' : A ⥤ AddCommGrpCat` with `N` of flat values,
pulling back `TotalExt.externalProduct x y · mk₀ μ` along `(φ, βK)` and `η ◫ (N ⊗ N')` equals the
`μ'`-product of the pull-backs along `η ◫ N` and `η ◫ N'`. -/
theorem totalExtComparison_externalProduct_whiskerRight {A : Type u₃} [Category.{v₃} A]
    [G.HasFlatValues] [G'.HasFlatValues] {N N' : A ⥤ AddCommGrpCat.{w}} [N.HasFlatValues]
    (φ : C' ⥤ C) (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG ≫
      μ' = φ.whiskerLeft μ ≫ βK)
    {Θ : C ⥤ A} {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ)
    (x : TotalExt.{t} (Θ ⋙ N) F) (y : TotalExt.{t} (Θ ⋙ N') G) :
    totalExtComparison φ βK (whiskerRight η (((objectwiseTensor A).obj N).obj N'))
        (TotalExt.comp (TotalExt.externalProduct x y) (TotalExt.mk₀ μ)) =
      TotalExt.comp (TotalExt.externalProduct (totalExtComparison φ βF (whiskerRight η N) x)
        (totalExtComparison φ βG (whiskerRight η N') y)) (TotalExt.mk₀ μ') := by
  have hη : whiskerRight η (((objectwiseTensor A).obj N).obj N') =
      (((objectwiseTensor C').map (whiskerRight η N)).app (Θ' ⋙ N') ≫
        ((objectwiseTensor C').obj (φ ⋙ Θ ⋙ N)).map (whiskerRight η N') :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')) :=
    objectwiseTensor.whiskerRight η N N'
  have h := totalExtComparison_externalProduct_comp_mk₀ φ βF βG βK hμ
    (whiskerRight η N) (whiskerRight η N') x y
  rwa [← hη] at h

end Functor

end CategoryTheory
