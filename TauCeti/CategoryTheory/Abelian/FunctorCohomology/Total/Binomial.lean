/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# Graded Leibniz binomial rule for Yoneda powers on total external products

Given an endomorphism class `κ ∈ Ext¹(Λ, Λ)` on a flat-valued functor `Λ : C ⥤ AddCommGrpCat`
equipped with a pairing `μ : Λ ⊗ Λ ⟶ Λ`, an augmentation `ε : Λ ⟶ S` multiplicative with respect
to a pairing `m : S ⊗ S ⟶ S`, and a grade involution `σ : Λ ⟶ Λ` anticommuting with `κ` and
preserving `ε`, suppose `κ` satisfies the graded Leibniz rule on `TotalExt.externalProduct`
followed by `mk₀ μ`. Then the `l`-th Yoneda power `κ ^ l` followed by `mk₀ ε` satisfies the
graded binomial rule
`κ_l(x ∧ y) = ∑ h ∈ range (l + 1), l.choose h • (-1) ^ ((a + h) * (l - h)) • (κ_h(x) × κ_{l-h}(y))`
for every homogeneous class `x ∈ Extᵃ(M, Λ)` (with `M` flat-valued) and total class
`y ∈ TotalExt L Λ`.

## Main results

* `CategoryTheory.Abelian.TotalExt.comp_mk₀_comp_pow_comp_mk₀_of_anticomm`: if `mk₀ σ`
  anticommutes with `κ : TotalExt Λ Λ` and `σ ≫ ε = ε`, then `mk₀ σ` acts on `comp (κ ^ h) (mk₀ ε)`
  by `(-1 : ℤ) ^ h`.
* `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀`: the graded
  Leibniz binomial rule for Yoneda powers of a degree-`1` class `κ : Ext Λ Λ 1` on
  `TotalExt.externalProduct`.
* `CategoryTheory.Abelian.TotalExt.of_externalProduct_comp_pow_comp_mk₀`: the homogeneous form for
  `Ext.externalProduct μ x y h`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair.contractionPow_cup`,
`New.Variety.hodgeTateMap_cup`).
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory.Abelian.TotalExt

/-- If `mk₀ σ` anticommutes with `κ : TotalExt Λ Λ` and `σ ≫ ε = ε`, then precomposing
`comp (κ ^ h) (mk₀ ε)` with `mk₀ σ` multiplies it by `(-1 : ℤ) ^ h`. -/
theorem comp_mk₀_comp_pow_comp_mk₀_of_anticomm {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
    [HasExt.{w} 𝒜] {Λ S : 𝒜} {κ : TotalExt.{w} Λ Λ} {σ : Λ ⟶ Λ} {ε : Λ ⟶ S}
    (hσκ : comp (mk₀ σ) κ = -comp κ (mk₀ σ)) (hσε : σ ≫ ε = ε) (h : ℕ) :
    comp (mk₀ σ) (comp (κ ^ h) (mk₀ ε)) = (-1 : ℤ) ^ h • comp (κ ^ h) (mk₀ ε) := by
  have h1 : comp (mk₀ σ) κ = comp (comp κ (mk₀ σ)) (-1 : TotalExt.{w} Λ Λ) := by
    rw [hσκ, map_neg, one_eq_mk₀_id, comp_mk₀_id]
  have h2 : comp (-1 : TotalExt.{w} Λ Λ) (mk₀ ε) = comp (mk₀ ε) (-1 : TotalExt.{w} S S) := by
    rw [map_neg, AddMonoidHom.neg_apply, map_neg, one_eq_mk₀_id, one_eq_mk₀_id, mk₀_id_comp,
      comp_mk₀_id]
  have h3 := comp_pow_comp_eq_pow_comp_comp_pow h1 (Commute.neg_right (Commute.one_right κ))
    (by rw [mk₀_comp_mk₀, hσε]) h2 h
  rw [h3]
  have hpow : (-1 : TotalExt.{w} S S) ^ h = (-1 : ℤ) ^ h • (1 : TotalExt.{w} S S) := by
    rw [zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hpow, map_zsmul, one_eq_mk₀_id, comp_mk₀_id]

section Binomial

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

local notation "T" => objectwiseTensor C

/-- **Graded Leibniz binomial rule for Yoneda powers on `TotalExt.externalProduct`.**
If `κ ∈ Ext¹(Λ, Λ)` anticommutes with `σ : Λ ⟶ Λ`, `σ ≫ ε = ε`, `ε : Λ ⟶ S` is multiplicative
for pairings `μ : Λ ⊗ Λ ⟶ Λ` and `m : S ⊗ S ⟶ S`, and `κ` satisfies the graded Leibniz rule on
`externalProduct` followed by `mk₀ μ`, then for every homogeneous `x ∈ Extᵃ(M, Λ)` (with `M`
flat-valued) and `y ∈ TotalExt L Λ`, the `l`-th Yoneda power `κ ^ l` followed by `mk₀ ε` expands
by the signed binomial rule. -/
theorem externalProduct_comp_mk₀_comp_pow_comp_mk₀
    {Λ S : C ⥤ AddCommGrpCat.{w}} [Λ.HasFlatValues] [S.HasFlatValues]
    {μ : ((T).obj Λ).obj Λ ⟶ Λ} {m : ((T).obj S).obj S ⟶ S} {ε : Λ ⟶ S} {σ : Λ ⟶ Λ}
    {κ : Ext.{t} Λ Λ 1}
    (hμ : μ ≫ ε = ((T).map ε).app Λ ≫ ((T).obj S).map ε ≫ m)
    (hσκ : comp (mk₀ σ) (DirectSum.of _ 1 κ) = -comp (DirectSum.of _ 1 κ) (mk₀ σ))
    (hσε : σ ≫ ε = ε)
    {M L : C ⥤ AddCommGrpCat.{w}} [M.HasFlatValues]
    (hleibniz : ∀ {a : ℕ} (x : Ext.{t} M Λ a) (y : TotalExt.{t} L Λ),
      comp (comp (externalProduct (DirectSum.of _ a x) y) (mk₀ μ)) (DirectSum.of _ 1 κ) =
        (-1 : ℤ) ^ a •
          comp (externalProduct (comp (DirectSum.of _ a x) (mk₀ σ))
            (comp y (DirectSum.of _ 1 κ))) (mk₀ μ) +
        comp (externalProduct (comp (DirectSum.of _ a x) (DirectSum.of _ 1 κ)) y) (mk₀ μ))
    {a : ℕ} (l : ℕ) (x : Ext.{t} M Λ a) (y : TotalExt.{t} L Λ) :
    comp (comp (externalProduct (DirectSum.of _ a x) y) (mk₀ μ))
        (comp ((DirectSum.of _ 1 κ : TotalExt.{t} Λ Λ) ^ l) (mk₀ ε)) =
      ∑ h ∈ Finset.range (l + 1),
        l.choose h • (-1 : ℤ) ^ ((a + h) * (l - h)) •
          comp (externalProduct
            (comp (DirectSum.of _ a x) (comp ((DirectSum.of _ 1 κ) ^ h) (mk₀ ε)))
            (comp y (comp ((DirectSum.of _ 1 κ) ^ (l - h)) (mk₀ ε)))) (mk₀ m) := by
  induction l generalizing a y with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_zero,
      mul_zero, pow_zero, one_smul, one_eq_mk₀_id, mk₀_id_comp]
    rw [comp_assoc, mk₀_comp_mk₀, hμ, ← Category.assoc, ← mk₀_comp_mk₀, ← comp_assoc,
      ← externalProduct_comp_mk₀_left_right]
  | succ l ih =>
    let κ₁ : TotalExt.{t} Λ Λ := DirectSum.of _ 1 κ
    have hpow : ∀ n : ℕ, κ₁ ^ (n + 1) = comp κ₁ (κ₁ ^ n) := fun n ↦ by
      rw [pow_succ', mul_eq_comp]
    have hstep : comp (comp (externalProduct (DirectSum.of _ a x) y) (mk₀ μ))
        (comp (κ₁ ^ (l + 1)) (mk₀ ε)) =
      (-1 : ℤ) ^ a •
        comp (comp (externalProduct (comp (DirectSum.of _ a x) (mk₀ σ)) (comp y κ₁)) (mk₀ μ))
          (comp (κ₁ ^ l) (mk₀ ε)) +
      comp (comp (externalProduct (comp (DirectSum.of _ a x) κ₁) y) (mk₀ μ))
          (comp (κ₁ ^ l) (mk₀ ε)) := by
      rw [hpow l, ← comp_assoc, ← comp_assoc (comp (externalProduct _ y) (mk₀ μ)) κ₁, hleibniz x y]
      simp only [map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.smul_apply, comp_assoc]
      rfl
    rw [hstep, Finset.sum_choose_succ_nsmul fun h j ↦ (-1 : ℤ) ^ ((a + h) * j) •
      comp (externalProduct
        (comp (DirectSum.of _ a x) (comp (κ₁ ^ h) (mk₀ ε)))
        (comp y (comp (κ₁ ^ j) (mk₀ ε)))) (mk₀ m)]
    congr 1
    · have hxσ : comp (DirectSum.of _ a x) (mk₀ σ) =
          DirectSum.of _ a (x.comp (Ext.mk₀ σ) (add_zero a)) :=
        comp_of_of x (Ext.mk₀ σ) (add_zero a)
      rw [hxσ, ih (x.comp (Ext.mk₀ σ) (add_zero a)) (comp y κ₁), Finset.smul_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hhl : h ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hsign : (-1 : ℤ) ^ ((a + h) * (l - h + 1)) =
          (-1 : ℤ) ^ a * (-1 : ℤ) ^ h * (-1 : ℤ) ^ ((a + h) * (l - h)) := by ring
      have hsub : l + 1 - h = l - h + 1 := by omega
      rw [← hxσ, comp_assoc, comp_mk₀_comp_pow_comp_mk₀_of_anticomm hσκ hσε h,
        map_zsmul, map_zsmul, AddMonoidHom.smul_apply, map_zsmul, AddMonoidHom.smul_apply,
        comp_assoc y κ₁, ← comp_assoc κ₁, ← hpow (l - h), hsub,
        hsign, mul_smul, mul_smul, smul_comm (l.choose h) ((-1 : ℤ) ^ a),
        smul_comm ((-1 : ℤ) ^ ((a + h) * (l - h))) ((-1 : ℤ) ^ h),
        smul_comm (l.choose h) ((-1 : ℤ) ^ h)]
    · have hxκ : comp (DirectSum.of _ a x) κ₁ = DirectSum.of _ (a + 1) (x.comp κ rfl) :=
        comp_of_of x κ rfl
      rw [hxκ, ih (x.comp κ rfl) y]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← hxκ, comp_assoc, ← comp_assoc κ₁, ← hpow h, Nat.add_right_comm a 1 h, Nat.add_assoc]

/-- Homogeneous form of `externalProduct_comp_mk₀_comp_pow_comp_mk₀` for `Ext.externalProduct`. -/
theorem of_externalProduct_comp_pow_comp_mk₀
    {Λ S : C ⥤ AddCommGrpCat.{w}} [Λ.HasFlatValues] [S.HasFlatValues]
    {μ : ((T).obj Λ).obj Λ ⟶ Λ} {m : ((T).obj S).obj S ⟶ S} {ε : Λ ⟶ S} {σ : Λ ⟶ Λ}
    {κ : Ext.{t} Λ Λ 1}
    (hμ : μ ≫ ε = ((T).map ε).app Λ ≫ ((T).obj S).map ε ≫ m)
    (hσκ : comp (mk₀ σ) (DirectSum.of _ 1 κ) = -comp (DirectSum.of _ 1 κ) (mk₀ σ))
    (hσε : σ ≫ ε = ε)
    {M L : C ⥤ AddCommGrpCat.{w}} [M.HasFlatValues]
    (hleibniz : ∀ {a : ℕ} (x : Ext.{t} M Λ a) (y : TotalExt.{t} L Λ),
      comp (comp (externalProduct (DirectSum.of _ a x) y) (mk₀ μ)) (DirectSum.of _ 1 κ) =
        (-1 : ℤ) ^ a •
          comp (externalProduct (comp (DirectSum.of _ a x) (mk₀ σ))
            (comp y (DirectSum.of _ 1 κ))) (mk₀ μ) +
        comp (externalProduct (comp (DirectSum.of _ a x) (DirectSum.of _ 1 κ)) y) (mk₀ μ))
    {a b n : ℕ} (l : ℕ) (x : Ext.{t} M Λ a) (y : Ext.{t} L Λ b) (h : a + b = n) :
    comp (DirectSum.of _ n (Ext.externalProduct μ x y h))
        (comp ((DirectSum.of _ 1 κ : TotalExt.{t} Λ Λ) ^ l) (mk₀ ε)) =
      ∑ k ∈ Finset.range (l + 1),
        l.choose k • (-1 : ℤ) ^ ((a + k) * (l - k)) •
          comp (externalProduct
            (comp (DirectSum.of _ a x) (comp ((DirectSum.of _ 1 κ) ^ k) (mk₀ ε)))
            (comp (DirectSum.of _ b y) (comp ((DirectSum.of _ 1 κ) ^ (l - k)) (mk₀ ε))))
            (mk₀ m) := by
  rw [← externalProduct_of_of_comp_mk₀ μ x y h]
  exact externalProduct_comp_mk₀_comp_pow_comp_mk₀ hμ hσκ hσε hleibniz l x (DirectSum.of _ b y)

end Binomial

end CategoryTheory.Abelian.TotalExt
