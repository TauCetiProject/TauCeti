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
`μ'` on `F'`, and let the sources be restrictions `Θ ⋙ N`, `Θ' ⋙ N` of functors `N` on a third
category, compared by whiskering `η : Θ' ⟶ φ ⋙ Θ`. If `κ` is a graded derivation of `μ'` (the
hypotheses of `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀`), the
weighted comparison maps satisfy the graded binomial rule
(`CategoryTheory.Functor.weightedExtComparison_externalProduct_whiskerRight`). It follows from the
unweighted rule `CategoryTheory.Functor.totalExtComparison_externalProduct_whiskerRight`.

## Main results

* `CategoryTheory.Functor.weightedExtComparison_externalProduct_whiskerRight`

## Provenance

Adapted from `New.Variety.HodgeTatePair.contractionPow_succ_cup`,
`New.Variety.HodgeTatePair.contractionPow_cup` and `New.Variety.hodgeTateMap_cup` in
`src/Lib/PadicComparison/HodgeTate/Map.lean`, and `New.Variety.Comparison.pull_cup`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u' v₃ u₃

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} [F.HasFlatValues] [F'.HasFlatValues]
  (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (μ : ((objectwiseTensor C).obj F).obj F ⟶ F)
  (μ' : ((objectwiseTensor C').obj F').obj F' ⟶ F')
  {A : Type u₃} [Category.{v₃} A] {Θ : C ⥤ A} {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ)
  {N N' : A ⥤ AddCommGrpCat.{w}} [(Θ ⋙ N).HasFlatValues] [(Θ' ⋙ N).HasFlatValues]

local notation "T'" => objectwiseTensor C'

/-- **Product rule for weighted comparison maps.** Let `β` be multiplicative from `μ` to
`μ'`, let `π` be multiplicative from `μ'` to `m`, and let `κ` be a graded derivation of `μ'` twisted
by an endomorphism `σ` (in applications, the grade involution) that anticommutes with `κ` and
satisfies `σ ≫ π = π`. Then, for classes `x` on `Θ ⋙ N` and `y` on `Θ ⋙ N'`,
`λ_l (x × y) = ∑_{i ≤ l} C(l, i) (-1)^((q + i)(l - i)) m (λ_i x ⊠ λ_{l-i} y)`
for `λ_i = weightedExtComparison φ β κ π (whiskerRight η _) i`, where `x × y` is the external
product along `μ`, read on `Θ ⋙ (N ⊗ N')` through `objectwiseTensor.comp_obj_obj`. -/
theorem weightedExtComparison_externalProduct_whiskerRight
    {S : C' ⥤ AddCommGrpCat.{w}} [S.HasFlatValues] (κ : Ext.{t'} F' F' 1) (π : F' ⟶ S)
    (m : ((T').obj S).obj S ⟶ S) (σ : F' ⟶ F')
    (hμ : μ' ≫ π = ((T').map π).app F' ≫ ((T').obj S).map π ≫ m)
    (hσκ : TotalExt.comp (TotalExt.mk₀ σ) (DirectSum.of _ 1 κ) =
      -TotalExt.comp (DirectSum.of _ 1 κ) (TotalExt.mk₀ σ))
    (hσπ : σ ≫ π = π)
    (hleibniz : ∀ {a : ℕ} (x : Ext.{t'} (Θ' ⋙ N) F' a) (y : TotalExt.{t'} (Θ' ⋙ N') F'),
      TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
          (TotalExt.mk₀ μ')) (DirectSum.of _ 1 κ) =
        (-1 : ℤ) ^ a • TotalExt.comp (TotalExt.externalProduct
            (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ σ))
            (TotalExt.comp y (DirectSum.of _ 1 κ))) (TotalExt.mk₀ μ') +
          TotalExt.comp (TotalExt.externalProduct
            (TotalExt.comp (DirectSum.of _ a x) (DirectSum.of _ 1 κ)) y) (TotalExt.mk₀ μ'))
    (hβ : φ.whiskerLeft μ ≫ β = ((T').map β).app (φ ⋙ F) ≫ ((T').obj F').map β ≫ μ')
    {q q' n : ℕ} (h : q + q' = n) (l : ℕ) (x : Ext.{t} (Θ ⋙ N) F q)
    (y : Ext.{t} (Θ ⋙ N') F q') :
    weightedExtComparison φ β κ π (whiskerRight η (((objectwiseTensor A).obj N).obj N')) l n
        ((Ext.mk₀ (eqToHom (objectwiseTensor.comp_obj_obj Θ N N'))).comp
          (Ext.externalProduct μ x y h) (zero_add n)) =
      ∑ i ∈ Finset.range (l + 1), ((l.choose i : ℤ) * (-1) ^ ((q + i) * (l - i))) •
        TotalExt.comp (TotalExt.externalProduct
          (weightedExtComparison φ β κ π (whiskerRight η N) i q x)
          (weightedExtComparison φ β κ π (whiskerRight η N') (l - i) q' y)) (TotalExt.mk₀ m) := by
  -- the class is `(x ⊠ y) · μ` in `TotalExt`: `objectwiseTensor.comp_obj_obj` holds by `rfl`, so
  -- its `eqToHom` is the identity
  have hx : DirectSum.of (Ext.{t} (Θ ⋙ ((objectwiseTensor A).obj N).obj N') F) n
        ((Ext.mk₀ (eqToHom (objectwiseTensor.comp_obj_obj Θ N N'))).comp
          (Ext.externalProduct μ x y h) (zero_add n)) =
      TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ q x) (DirectSum.of _ q' y))
        (TotalExt.mk₀ μ) :=
    (congrArg (DirectSum.of _ n) (Ext.mk₀_id_comp (Ext.externalProduct μ x y h))).trans
      (TotalExt.externalProduct_of_of_comp_mk₀ μ x y h).symm
  have hcomp := (congrArg (totalExtComparison φ β _) hx).trans
    (totalExtComparison_externalProduct_whiskerRight φ β β β hβ.symm η _ _)
  rw [weightedExtComparison_apply, hcomp, totalExtComparison_of φ β (whiskerRight η N) x]
  -- the source `Θ' ⋙ (N ⊗ N')` is `(Θ' ⋙ N) ⊗ (Θ' ⋙ N')`, again by `rfl`
  refine (TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀ hμ hσκ hσπ hleibniz l _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedExtComparison_apply, weightedExtComparison_apply,
    totalExtComparison_of φ β (whiskerRight η N) x, mul_smul, natCast_zsmul]

end CategoryTheory.Functor
