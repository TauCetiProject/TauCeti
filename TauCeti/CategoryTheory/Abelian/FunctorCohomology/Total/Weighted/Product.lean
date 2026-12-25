/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Binomial
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct

/-!
# The product rule for weighted comparison maps

Let `(φ, β)` be a comparison with `β : φ ⋙ F ⟶ F'` multiplicative for products `μ` on `F` and
`μ'` on `F'`, and let the pull-back `α₁₂` be the tensor product of `α₁` and `α₂` up to
identifications `τ`, `τ'` of the sources with tensor products. Then `totalExtComparison` carries
an external product along `μ` to the external product of the comparisons along `μ'`
(`CategoryTheory.Functor.totalExtComparison_of_mk₀_comp_externalProduct`). If moreover `κ` is a
graded derivation of `μ'` (the hypotheses of
`CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀`), the weighted
comparison maps satisfy the graded binomial rule
(`CategoryTheory.Functor.weightedExtComparison_mk₀_comp_externalProduct`).

The identifications `τ`, `τ'` are needed for coefficients raised by `Functor.uliftCoeff`, which
commutes with objectwise tensor products only up to isomorphism.

## Main results

* `CategoryTheory.Functor.totalExtComparison_of_mk₀_comp_externalProduct`
* `CategoryTheory.Functor.weightedExtComparison_mk₀_comp_externalProduct`

## Provenance

Adapted from `New.Variety.HodgeTatePair.contractionPow_succ_cup`,
`New.Variety.HodgeTatePair.contractionPow_cup` and `New.Variety.hodgeTateMap_cup` in
`src/Lib/PadicComparison/HodgeTate/Map.lean`, and `New.Variety.Comparison.pull_cup`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} [F.HasFlatValues] [F'.HasFlatValues]
  (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (μ : ((objectwiseTensor C).obj F).obj F ⟶ F)
  (μ' : ((objectwiseTensor C').obj F').obj F' ⟶ F')
  {N₁ N₂ N₁₂ : C ⥤ AddCommGrpCat.{w}} [N₁.HasFlatValues]
  {N₁' N₂' N₁₂' : C' ⥤ AddCommGrpCat.{w}} [N₁'.HasFlatValues]
  (τ : N₁₂ ⟶ ((objectwiseTensor C).obj N₁).obj N₂)
  (τ' : N₁₂' ⟶ ((objectwiseTensor C').obj N₁').obj N₂')
  (α₁ : N₁' ⟶ φ ⋙ N₁) (α₂ : N₂' ⟶ φ ⋙ N₂) (α₁₂ : N₁₂' ⟶ φ ⋙ N₁₂)

local notation "T" => objectwiseTensor C
local notation "T'" => objectwiseTensor C'

/-- **Comparison of external products.** If `β` is multiplicative and `α₁₂` is `α₁ ⊗ α₂` up to
`τ` and `τ'`, the comparison of the external product of `x` and `y` along `μ` is the external
product of the comparisons along `μ'`. -/
theorem totalExtComparison_of_mk₀_comp_externalProduct
    (hβ : φ.whiskerLeft μ ≫ β = ((T').map β).app (φ ⋙ F) ≫ ((T').obj F').map β ≫ μ')
    (hα : α₁₂ ≫ φ.whiskerLeft τ = τ' ≫ ((T').map α₁).app N₂' ≫ ((T').obj (φ ⋙ N₁)).map α₂)
    {q q' n : ℕ} (h : q + q' = n) (x : Ext.{t} N₁ F q) (y : Ext.{t} N₂ F q') :
    totalExtComparison φ β α₁₂
        (DirectSum.of _ n ((Ext.mk₀ τ).comp (Ext.externalProduct μ x y h) (zero_add n))) =
      TotalExt.comp (TotalExt.mk₀ τ') (TotalExt.comp (TotalExt.externalProduct
        (totalExtComparison φ β α₁ (DirectSum.of _ q x))
        (totalExtComparison φ β α₂ (DirectSum.of _ q' y))) (TotalExt.mk₀ μ')) := by
  -- write the class as `τ · (x ⊠ y) · μ`, move `τ` across the comparison along `hα`, and apply
  -- the product rule `totalExtComparison_externalProduct_comp_mk₀` for the multiplicative `β`
  rw [← TotalExt.comp_of_of (Ext.mk₀ _) _ (zero_add n),
    ← TotalExt.externalProduct_of_of_comp_mk₀ _ _ _ h]
  exact (mk₀_comp_totalExtComparison φ β hα.symm _).symm.trans
    (congrArg (TotalExt.comp (TotalExt.mk₀ τ'))
      (totalExtComparison_externalProduct_comp_mk₀ φ β β β hβ.symm α₁ α₂ _ _))

/-- **Product rule for weighted comparison maps.** If moreover `κ` is a graded derivation of `μ'`
with involution `σ` and `π` is multiplicative from `μ'` to `m`, then
`λ_l (x × y) = ∑_{i ≤ l} C(l, i) (-1)^((q + i)(l - i)) m (λ_i x ⊠ λ_{l-i} y)` (read through `τ'`)
for `λ_i = weightedExtComparison φ β κ π _ i`. -/
theorem weightedExtComparison_mk₀_comp_externalProduct
    {S : C' ⥤ AddCommGrpCat.{w}} [S.HasFlatValues] (κ : Ext.{t'} F' F' 1) (π : F' ⟶ S)
    (m : ((T').obj S).obj S ⟶ S) (σ : F' ⟶ F')
    (hμ : μ' ≫ π = ((T').map π).app F' ≫ ((T').obj S).map π ≫ m)
    (hσκ : TotalExt.comp (TotalExt.mk₀ σ) (DirectSum.of _ 1 κ) =
      -TotalExt.comp (DirectSum.of _ 1 κ) (TotalExt.mk₀ σ))
    (hσπ : σ ≫ π = π)
    (hleibniz : ∀ {a : ℕ} (x : Ext.{t'} N₁' F' a) (y : TotalExt.{t'} N₂' F'),
      TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
          (TotalExt.mk₀ μ')) (DirectSum.of _ 1 κ) =
        (-1 : ℤ) ^ a • TotalExt.comp (TotalExt.externalProduct
            (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ σ))
            (TotalExt.comp y (DirectSum.of _ 1 κ))) (TotalExt.mk₀ μ') +
          TotalExt.comp (TotalExt.externalProduct
            (TotalExt.comp (DirectSum.of _ a x) (DirectSum.of _ 1 κ)) y) (TotalExt.mk₀ μ'))
    (hβ : φ.whiskerLeft μ ≫ β = ((T').map β).app (φ ⋙ F) ≫ ((T').obj F').map β ≫ μ')
    (hα : α₁₂ ≫ φ.whiskerLeft τ = τ' ≫ ((T').map α₁).app N₂' ≫ ((T').obj (φ ⋙ N₁)).map α₂)
    {q q' n : ℕ} (h : q + q' = n) (l : ℕ) (x : Ext.{t} N₁ F q) (y : Ext.{t} N₂ F q') :
    weightedExtComparison φ β κ π α₁₂ l n
        ((Ext.mk₀ τ).comp (Ext.externalProduct μ x y h) (zero_add n)) =
      ∑ i ∈ Finset.range (l + 1), ((l.choose i : ℤ) * (-1) ^ ((q + i) * (l - i))) •
        TotalExt.comp (TotalExt.mk₀ τ') (TotalExt.comp (TotalExt.externalProduct
          (weightedExtComparison φ β κ π α₁ i q x)
          (weightedExtComparison φ β κ π α₂ (l - i) q' y)) (TotalExt.mk₀ m)) := by
  rw [weightedExtComparison_apply,
    totalExtComparison_of_mk₀_comp_externalProduct φ β μ μ' τ τ' α₁ α₂ α₁₂ hβ hα h x y,
    TotalExt.comp_assoc, totalExtComparison_of φ β α₁ x,
    TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀ hμ hσκ hσπ hleibniz l, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedExtComparison_apply, weightedExtComparison_apply, totalExtComparison_of φ β α₁ x,
    _root_.map_nsmul, _root_.map_zsmul, mul_smul, natCast_zsmul]

end CategoryTheory.Functor
