/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# Yoneda-power-weighted comparison maps on total Ext groups of functors

Given a comparison `(φ, β)` with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, a source map
`α : N' ⟶ φ ⋙ N`, a degree-`d` endomorphism class `κ : Ext F' F' d`, and `π : F' ⟶ S`, the
*weighted Ext comparison map*
`CategoryTheory.Functor.weightedExtComparison φ β κ π α h q : Ext N F q →+ TotalExt N' S`
composes `totalExtComparison φ β α (DirectSum.of _ q x)` with `(DirectSum.of _ d κ) ^ h` and
`TotalExt.mk₀ π`.

* `weightedExtComparison_apply`, `weightedExtComparison_eq_of`: unfolding and degree-`(q + h • d)`
  homogeneity.
* `weightedExtComparison_extComparison`: composition with a comparison map.
* `mk₀_comp_weightedExtComparison`: source naturality.
* `weightedExtComparison_scale_of_totalExtComparison_eq`, `weightedExtComparison_scale`,
  `weightedExtComparison_scale_whiskerRight`, `weightedExtComparison_comp_mk₀`: general weight-`h`
  scaling law (allowing `sF' ≫ π = π ≫ tS`) and its coefficient, site-endomorphism, and
  commuting-endomorphism specializations.
* `weightedExtComparison_mapExactFunctor_whiskeringRight`: compatibility with pushing the
  coefficients along an exact functor `L`.
* `existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective`: unique
  degree-`(q + h • d)` lifting along a bijective comparison into `S`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.hodgeTateMap`,
`New.Variety.hodgeTateMap_map`, `New.Variety.hodgeTateMap_scale`,
`New.Variety.PairRestrictBijective.injective_restrictToPairs`,
`New.Variety.PairRestrictBijective.exists_hodgeTateMap_eq`).
-/

public section

open CategoryTheory Abelian Limits

universe t t' t'' t''' w w' v u v' u' v'' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N M : C ⥤ AddCommGrpCat.{w}} {F' S N' M' : C' ⥤ AddCommGrpCat.{w}}
  (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {d : ℕ} (κ : Ext.{t'} F' F' d) (π : F' ⟶ S)

/-- The *weighted Ext comparison map* `Ext N F q →+ TotalExt N' S`, composing
`totalExtComparison φ β α (DirectSum.of _ q x)` with `(DirectSum.of _ d κ) ^ h` and `mk₀ π`. -/
noncomputable def weightedExtComparison (α : N' ⟶ φ ⋙ N) (h q : ℕ) :
    Ext.{t} N F q →+ TotalExt.{t'} N' S :=
  (TotalExt.comp.flip (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h)
      (TotalExt.mk₀ π))).comp
    ((totalExtComparison φ β α).comp (DirectSum.of (Ext.{t} N F) q))

/-- Unfolding lemma for `weightedExtComparison`. -/
theorem weightedExtComparison_apply (α : N' ⟶ φ ⋙ N) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q x =
      TotalExt.comp (totalExtComparison φ β α (DirectSum.of _ q x))
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) := by rfl

/-- `weightedExtComparison φ β κ π α h q x` is homogeneous of degree `q + h • d`. -/
@[simp]
theorem weightedExtComparison_eq_of (α : N' ⟶ φ ⋙ N) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q x =
      DirectSum.of _ (q + h • d)
        ((extComparison φ β α q x).comp
          ((GradedMonoid.GMonoid.gnpow h κ).comp (Ext.mk₀ π) rfl) (by rw [add_zero])) := by
  rw [weightedExtComparison_apply, totalExtComparison_of, TotalExt.comp_of_pow_of,
    TotalExt.comp_of_of _ _ (by rw [add_zero])]

/-- Weighted Ext comparison maps compose with comparison maps: the weighted comparison along `φ` of
the comparison image of `x` along `χ` is the weighted comparison of `x` along `φ ⋙ χ`. -/
theorem weightedExtComparison_extComparison {B : Type u''} [Category.{v''} B]
    [HasExt.{t''} (B ⥤ AddCommGrpCat.{w})] {F₀ N₀ : B ⥤ AddCommGrpCat.{w}} (χ : C ⥤ B)
    (β₀ : χ ⋙ F₀ ⟶ F) (α₀ : N ⟶ χ ⋙ N₀) (α : N' ⟶ φ ⋙ N) (h q : ℕ) (x : Ext.{t''} N₀ F₀ q) :
    weightedExtComparison φ β κ π α h q (extComparison χ β₀ α₀ q x) =
      weightedExtComparison (φ ⋙ χ) (φ.whiskerLeft β₀ ≫ β) κ π (α ≫ φ.whiskerLeft α₀) h q x := by
  rw [weightedExtComparison_apply, weightedExtComparison_apply, ← totalExtComparison_of,
    totalExtComparison_totalExtComparison]

/-- Weighted Ext comparison maps are natural in the source. -/
theorem mk₀_comp_weightedExtComparison {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N}
    {b : M' ⟶ φ ⋙ M} (hab : a' ≫ a = b ≫ φ.whiskerLeft γ) (h q : ℕ) (x : Ext.{t} N F q) :
    TotalExt.comp (TotalExt.mk₀ a') (weightedExtComparison φ β κ π a h q x) =
      weightedExtComparison φ β κ π b h q ((Ext.mk₀ γ).comp x (zero_add q)) := by
  rw [weightedExtComparison_apply, weightedExtComparison_apply, ← TotalExt.comp_assoc,
    mk₀_comp_totalExtComparison φ β hab, TotalExt.comp_of_of (Ext.mk₀ γ) x (zero_add q)]

/-- **General weight-`h` scaling law for `weightedExtComparison`.** If `x'` has the same comparison
image as `x` pushed forward by `sF'`, `sF'` twists `κ` by a commuting `mF'`, `sF' ≫ π = π ≫ tS`,
and `mF' ≫ π = π ≫ mS`, then `weightedExtComparison φ β κ π α h q x'` equals
`weightedExtComparison φ β κ π α h q x` followed by `mk₀ tS` and `(mk₀ mS) ^ h`. -/
theorem weightedExtComparison_scale_of_totalExtComparison_eq (α : N' ⟶ φ ⋙ N)
    {sF' mF' : F' ⟶ F'} {tS mS : S ⟶ S} {h q : ℕ} {x x' : Ext.{t} N F q}
    (hx : totalExtComparison φ β α (DirectSum.of _ q x') =
      TotalExt.comp (totalExtComparison φ β α (DirectSum.of _ q x)) (TotalExt.mk₀ sF'))
    (hsκ : TotalExt.comp (TotalExt.mk₀ sF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ sF')) (TotalExt.mk₀ mF'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ mF'))
    (hsπ : sF' ≫ π = π ≫ tS) (hmπ : mF' ≫ π = π ≫ mS) :
    weightedExtComparison φ β κ π α h q x' =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS))
        ((TotalExt.mk₀ mS) ^ h) := by
  rw [weightedExtComparison_apply, weightedExtComparison_apply, hx, TotalExt.comp_assoc,
    TotalExt.comp_pow_comp_eq_pow_comp_comp_pow hsκ hmκ
      (by rw [TotalExt.mk₀_comp_mk₀, hsπ, ← TotalExt.mk₀_comp_mk₀])
      (by rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, hmπ]) h]
  simp only [TotalExt.comp_assoc]

/-- Weight-`h` scaling law for `weightedExtComparison` under a coefficient endomorphism
`sF : F ⟶ F` intertwining with `sF'` along `β`. -/
theorem weightedExtComparison_scale (α : N' ⟶ φ ⋙ N) {sF : F ⟶ F} {sF' mF' : F' ⟶ F'}
    {tS mS : S ⟶ S} (hβ : φ.whiskerLeft sF ≫ β = β ≫ sF')
    (hsκ : TotalExt.comp (TotalExt.mk₀ sF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ sF')) (TotalExt.mk₀ mF'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ mF'))
    (hsπ : sF' ≫ π = π ≫ tS) (hmπ : mF' ≫ π = π ≫ mS) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q (x.comp (Ext.mk₀ sF) (add_zero q)) =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS))
        ((TotalExt.mk₀ mS) ^ h) :=
  weightedExtComparison_scale_of_totalExtComparison_eq φ β κ π α
    (by rw [← TotalExt.comp_of_of x (Ext.mk₀ sF) (add_zero q), totalExtComparison_comp_mk₀ φ hβ])
    hsκ hmκ hsπ hmπ

/-- Equivariance of `weightedExtComparison` for coefficient endomorphisms intertwining `β`,
commuting with `κ`, and intertwining `π`. -/
theorem weightedExtComparison_comp_mk₀ (α : N' ⟶ φ ⋙ N) {tF : F ⟶ F} {tF' : F' ⟶ F'} {tS : S ⟶ S}
    (hβ : φ.whiskerLeft tF ≫ β = β ≫ tF')
    (hκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ tF'))
    (hπ : tF' ≫ π = π ≫ tS) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q (x.comp (Ext.mk₀ tF) (add_zero q)) =
      TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS) := by
  have hsκ : TotalExt.comp (TotalExt.mk₀ tF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ tF'))
        (TotalExt.mk₀ (𝟙 F')) := by
    rw [TotalExt.comp_mk₀_id, ← TotalExt.mul_eq_comp, ← TotalExt.mul_eq_comp, hκ.eq]
  have hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ (𝟙 F')) := by
    rw [← TotalExt.one_eq_mk₀_id]; exact Commute.one_right _
  have hscale := weightedExtComparison_scale φ β κ π α (mS := 𝟙 S) hβ hsκ hmκ hπ (by simp) h q x
  rwa [← TotalExt.one_eq_mk₀_id, one_pow, TotalExt.one_eq_mk₀_id, TotalExt.comp_mk₀_id] at hscale

/-- Weight-`h` scaling law for a site endomorphism `τ : 𝟭 C ⟶ 𝟭 C`: pulling `x` back along
`whiskerRight τ N` scales `weightedExtComparison φ β κ π α h q x` on the right by `mk₀ tS` and
`(mk₀ mS) ^ h`. -/
theorem weightedExtComparison_scale_whiskerRight (α : N' ⟶ φ ⋙ N) (τ : 𝟭 C ⟶ 𝟭 C)
    {sF' mF' : F' ⟶ F'} {tS mS : S ⟶ S} (hβ : φ.whiskerLeft (whiskerRight τ F) ≫ β = β ≫ sF')
    (hsκ : TotalExt.comp (TotalExt.mk₀ sF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ sF')) (TotalExt.mk₀ mF'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ mF'))
    (hsπ : sF' ≫ π = π ≫ tS) (hmπ : mF' ≫ π = π ≫ mS) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q ((Ext.mk₀ (whiskerRight τ N)).comp x (zero_add q)) =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS))
        ((TotalExt.mk₀ mS) ^ h) := by
  refine weightedExtComparison_scale_of_totalExtComparison_eq φ β κ π α ?_ hsκ hmκ hsπ hmπ
  calc _ = totalExtComparison φ β α (TotalExt.comp (TotalExt.mk₀ (whiskerRight τ N : N ⟶ N))
            (DirectSum.of (Ext.{t} N F) q x)) :=
        congrArg (totalExtComparison φ β α)
          (TotalExt.comp_of_of (X := N) (Y := N) (Z := F) (Ext.mk₀ (whiskerRight τ N)) x
            (zero_add q)).symm
    _ = totalExtComparison φ β (α ≫ φ.whiskerLeft (whiskerRight τ N : N ⟶ N))
          (DirectSum.of (Ext.{t} N F) q x) := by
        simpa only [TotalExt.mk₀_id_comp] using
          (mk₀_comp_totalExtComparison φ β (a' := 𝟙 N')
            (a := α ≫ φ.whiskerLeft (whiskerRight τ N : N ⟶ N))
            (γ := (whiskerRight τ N : N ⟶ N)) (Category.id_comp _)
            (DirectSum.of (Ext.{t} N F) q x)).symm
    _ = TotalExt.comp (totalExtComparison φ β α (DirectSum.of (Ext.{t} N F) q x))
          (TotalExt.mk₀ sF') :=
        totalExtComparison_comp_whiskerRight (φ.whiskerLeft τ) β β sF'
          (NatTrans.ext (funext fun c ↦ congrArg (fun f ↦ f.app c) hβ)) α _

/-- **Pushing coefficients along an exact functor commutes with weighted comparison maps.** For
`L : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w'}` whose whiskerings are exact, the weighted comparison
map of the data pushed along `L` sends the image of `x` to the image of the weighted comparison
of `x`. -/
theorem weightedExtComparison_mapExactFunctor_whiskeringRight
    (L : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w'}) [L.Additive]
    [HasExt.{t''} (C ⥤ AddCommGrpCat.{w'})] [HasExt.{t'''} (C' ⥤ AddCommGrpCat.{w'})]
    [PreservesFiniteLimits ((whiskeringRight C _ _).obj L)]
    [PreservesFiniteColimits ((whiskeringRight C _ _).obj L)]
    [PreservesFiniteLimits ((whiskeringRight C' _ _).obj L)]
    [PreservesFiniteColimits ((whiskeringRight C' _ _).obj L)]
    (α : N' ⟶ φ ⋙ N) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison.{t'', t'''} (F := F ⋙ L) (N := N ⋙ L) φ
        (((whiskeringRight C' _ _).obj L).map β)
        (κ.mapExactFunctor ((whiskeringRight C' _ _).obj L))
        (((whiskeringRight C' _ _).obj L).map π) (((whiskeringRight C' _ _).obj L).map α) h q
        (x.mapExactFunctor ((whiskeringRight C _ _).obj L)) =
      TotalExt.map ((whiskeringRight C' _ _).obj L) (weightedExtComparison φ β κ π α h q x) := by
  have key : TotalExt.map.{t', t'''} ((whiskeringRight C' _ _).obj L)
      (TotalExt.map.{t, t'} ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
        (DirectSum.of _ q x)) =
      TotalExt.map.{t'', t'''} ((whiskeringLeft C' C AddCommGrpCat.{w'}).obj φ)
        (DirectSum.of _ q (x.mapExactFunctor ((whiskeringRight C _ _).obj L))) := by
    rw [TotalExt.map_map, ← TotalExt.map_of, TotalExt.map_map]
    -- both composites send `F` to `φ ⋙ F ⋙ L`
    rfl
  rw [weightedExtComparison_apply, weightedExtComparison_apply, totalExtComparison_apply,
    totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_comp, TotalExt.map_comp,
    TotalExt.map_comp, TotalExt.map_mk₀, TotalExt.map_mk₀, TotalExt.map_mk₀, TotalExt.map_pow,
    key]
  simp only [TotalExt.map_of]
  -- `(φ ⋙ F) ⋙ L` and `φ ⋙ F ⋙ L` agree by definition
  rfl

/-- **Unique lifting along a bijective comparison.** If a comparison `(ψ, γ, δ)` into `S` induces a
bijection `extComparison ψ γ δ (q + h • d)`, then every `weightedExtComparison φ β κ π α h q x`
equals `totalExtComparison ψ γ δ (DirectSum.of _ (q + h • d) ξ)` for a unique
`ξ : Ext N₀ G₀ (q + h • d)`. -/
theorem existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective
    {C₀ : Type u''} [Category.{v''} C₀] [HasExt.{t''} (C₀ ⥤ AddCommGrpCat.{w})]
    {G₀ N₀ : C₀ ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ C₀) (γ : ψ ⋙ G₀ ⟶ S) (δ : N' ⟶ ψ ⋙ N₀) (h q : ℕ)
    (hψ : Function.Bijective (extComparison ψ γ δ (q + h • d))) (x : Ext.{t} N F q) :
    ∃! ξ : Ext.{t''} N₀ G₀ (q + h • d),
      weightedExtComparison φ β κ π α h q x =
        totalExtComparison ψ γ δ (DirectSum.of _ (q + h • d) ξ) := by
  obtain ⟨ξ, hξ⟩ := hψ.2
    ((extComparison φ β α q x).comp
      ((GradedMonoid.GMonoid.gnpow h κ).comp (Ext.mk₀ π) rfl) (by rw [add_zero]))
  refine ⟨ξ, ?_, fun ξ' hξ' ↦ hψ.1 ?_⟩
  · dsimp only; rw [weightedExtComparison_eq_of, totalExtComparison_of, hξ]
  · rw [hξ]
    exact DirectSum.of_injective (q + h • d)
      (by rw [← totalExtComparison_of, ← hξ', weightedExtComparison_eq_of])

end CategoryTheory.Functor
