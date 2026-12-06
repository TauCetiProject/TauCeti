/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.WeightedComparison

import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# Endofunctor twists of weighted Ext comparison maps

In `TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.WeightedComparison`, a comparison
`(φ, β)` with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, a source map `α : N' ⟶ φ ⋙ N`, a degree-`d`
class `κ : Ext F' F' d`, and `π : F' ⟶ S` define the weighted comparison map
`weightedExtComparison φ β κ π α h q : Ext N F q →+ TotalExt N' S`.

This file establishes how an endofunctor twist `(T', γS, τN')` on `C'` interacts with
`weightedExtComparison` and with a second comparison `(ψ, γ, δ)` from a base category `D` to `C'`:
when `T'` lifts a base endofunctor `T_D` along `e : ψ ⋙ T_D ⟶ T' ⋙ ψ`, twists `φ` via
`σ : φ ⟶ T' ⋙ φ` into a scaling `sF'` followed by `twF'`, leaves `(of d κ) ^ h ≫ mk₀ π`
invariant, and `sF'` scales `κ` with weight `h`, any class `ξ : TotalExt M G` whose image under
`totalExtComparison ψ γ δ` agrees with `weightedExtComparison φ β κ π α h q x` satisfies a
weight-`h` twist identity after applying `totalExtComparison ψ γ δ`.

## Main results

* `CategoryTheory.Functor.totalExtComparison_comm_of_natTrans`: intertwining of two
  `totalExtComparison` composites along a natural transformation `e : ψ ⋙ T_D ⟶ T' ⋙ ψ`.
* `CategoryTheory.Functor.totalExtComparison_comp_mk₀_pow`: `totalExtComparison` commutes with
  powers `(TotalExt.mk₀ m) ^ h` of intertwining coefficient endomorphisms.
* `CategoryTheory.Functor.totalExtComparison_weightedExtComparison_twist`: twisting
  `weightedExtComparison φ β κ π α h q x` along `(T', γS, τN')` scales it on the right by
  `TotalExt.mk₀ tS` and `(TotalExt.mk₀ mS) ^ h`.
* `CategoryTheory.Functor.totalExtComparison_twist_eq_of_weightedExtComparison_eq`,
  `CategoryTheory.Functor.totalExtComparison_twist_eq_comp_pow_of_weightedExtComparison_eq`:
  weight-`h` twist identities for any class `ξ : TotalExt M G` whose comparison image agrees with
  `weightedExtComparison φ β κ π α h q x`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.hodgeTateMap_galois_twist`).
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor

section Intertwining

variable {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {D : Type u''} [Category.{v''} D] [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]

/-- If `e : ψ ⋙ T_D ⟶ T' ⋙ ψ` intertwines the coefficient maps `γ_G`, `γ_S` and the source maps
`τ_M`, `τ_N'` with `(ψ, γ, δ)`, then `totalExtComparison ψ γ δ` intertwines the twist
`totalExtComparison T_D γ_G τ_M` on `D` with the twist `totalExtComparison T' γ_S τ_N'` on `C'`. -/
theorem totalExtComparison_comm_of_natTrans {G M : D ⥤ AddCommGrpCat.{w}}
    {S N' : C' ⥤ AddCommGrpCat.{w}} (ψ : C' ⥤ D) (γ : ψ ⋙ G ⟶ S) (δ : N' ⟶ ψ ⋙ M)
    (T_D : D ⥤ D) (γ_G : T_D ⋙ G ⟶ G) (τ_M : M ⟶ T_D ⋙ M)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (e : ψ ⋙ T_D ⟶ T' ⋙ ψ)
    (hγ : whiskerRight e G ≫ T'.whiskerLeft γ ≫ γ_S = ψ.whiskerLeft γ_G ≫ γ)
    (hδ : δ ≫ ψ.whiskerLeft τ_M ≫ whiskerRight e M = τ_N' ≫ T'.whiskerLeft δ)
    (ξ : TotalExt.{t''} M G) :
    totalExtComparison ψ γ δ (totalExtComparison T_D γ_G τ_M ξ) =
      totalExtComparison T' γ_S τ_N' (totalExtComparison ψ γ δ ξ) := by
  rw [totalExtComparison_totalExtComparison, ← hγ, totalExtComparison_whiskerRight_comp,
    Category.assoc, hδ, ← totalExtComparison_totalExtComparison]

/-- `totalExtComparison` commutes with powers `(TotalExt.mk₀ m) ^ h` of intertwining coefficient
endomorphisms. -/
theorem totalExtComparison_comp_mk₀_pow {G M : D ⥤ AddCommGrpCat.{w}}
    {S N' : C' ⥤ AddCommGrpCat.{w}} (ψ : C' ⥤ D) (γ : ψ ⋙ G ⟶ S) (δ : N' ⟶ ψ ⋙ M)
    {m_G : G ⟶ G} {m_S : S ⟶ S} (hm : ψ.whiskerLeft m_G ≫ γ = γ ≫ m_S)
    (h : ℕ) (ξ : TotalExt.{t''} M G) :
    totalExtComparison ψ γ δ (TotalExt.comp ξ ((TotalExt.mk₀ m_G) ^ h)) =
      TotalExt.comp (totalExtComparison ψ γ δ ξ) ((TotalExt.mk₀ m_S) ^ h) := by
  induction h generalizing ξ with
  | zero =>
    rw [pow_zero, pow_zero, TotalExt.one_eq_mk₀_id, TotalExt.one_eq_mk₀_id,
      TotalExt.comp_mk₀_id, TotalExt.comp_mk₀_id]
  | succ h ih =>
    rw [pow_succ, pow_succ, TotalExt.mul_eq_comp, TotalExt.mul_eq_comp, ← TotalExt.comp_assoc,
      ← TotalExt.comp_assoc, totalExtComparison_comp_mk₀ ψ hm, ih]

end Intertwining

section WeightedTwist

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N : C ⥤ AddCommGrpCat.{w}} {F' S N' : C' ⥤ AddCommGrpCat.{w}}
  (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {d : ℕ} (κ : Ext.{t'} F' F' d) (π : F' ⟶ S)

/-- **Endofunctor twist of a weighted Ext comparison map.** If `T' : C' ⥤ C'` twists `(φ, β, α)`
via `σ : φ ⟶ T' ⋙ φ` into `sF' ≫ twF'`, leaves `(of d κ) ^ h ≫ mk₀ π` invariant along
`(T', γS, twF')`, and `sF'` scales `κ` by a commuting `mF'` intertwining `π` with `tS` and `mS`,
then twisting `weightedExtComparison φ β κ π α h q x` along `(T', γS, τN')` scales it on the right
by `TotalExt.mk₀ tS` and `(TotalExt.mk₀ mS) ^ h`. -/
theorem totalExtComparison_weightedExtComparison_twist (α : N' ⟶ φ ⋙ N)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (σ : φ ⟶ T' ⋙ φ) (tw_F' : F' ⟶ T' ⋙ F') {s_F' m_F' : F' ⟶ F'} {t_S m_S : S ⟶ S}
    (hβ : whiskerRight σ F ≫ T'.whiskerLeft β = β ≫ (s_F' ≫ tw_F'))
    (hα : τ_N' ≫ T'.whiskerLeft α = α ≫ whiskerRight σ N)
    {h q : ℕ}
    (hκ_tw : totalExtComparison T' γ_S tw_F'
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) =
      TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π))
    (hsκ : TotalExt.comp (TotalExt.mk₀ s_F') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ s_F')) (TotalExt.mk₀ m_F'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ m_F'))
    (hsπ : s_F' ≫ π = π ≫ t_S) (hmπ : m_F' ≫ π = π ≫ m_S)
    (x : Ext.{t} N F q) :
    totalExtComparison T' γ_S τ_N' (weightedExtComparison φ β κ π α h q x) =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ t_S))
        ((TotalExt.mk₀ m_S) ^ h) := by
  let y := totalExtComparison φ β α (DirectSum.of _ q x)
  let u := TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)
  have htw : TotalExt.comp (TotalExt.mk₀ τ_N')
      (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj T') y) =
      TotalExt.comp y (TotalExt.mk₀ (s_F' ≫ tw_F')) :=
    totalExtComparison_twist φ β α T' σ τ_N' (s_F' ≫ tw_F') hβ hα (DirectSum.of _ q x)
  calc totalExtComparison T' γ_S τ_N' (weightedExtComparison φ β κ π α h q x)
      = TotalExt.comp
          (TotalExt.comp (TotalExt.mk₀ τ_N')
            (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj T') y))
          (TotalExt.comp (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj T') u)
            (TotalExt.mk₀ γ_S)) := by
        simp only [totalExtComparison_apply, weightedExtComparison_apply, TotalExt.map_comp,
          TotalExt.comp_assoc, y, u]
    _ = TotalExt.comp (TotalExt.comp y (TotalExt.mk₀ s_F'))
          (totalExtComparison T' γ_S tw_F' u) := by
        rw [htw, ← TotalExt.mk₀_comp_mk₀, totalExtComparison_apply]
        simp only [TotalExt.comp_assoc]
    _ = TotalExt.comp y (TotalExt.comp (TotalExt.mk₀ s_F') u) := by
        rw [hκ_tw, TotalExt.comp_assoc]
    _ = TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ t_S))
          ((TotalExt.mk₀ m_S) ^ h) := by
        rw [weightedExtComparison_apply,
          TotalExt.comp_pow_comp_eq_pow_comp_comp_pow hsκ hmκ
            (by rw [TotalExt.mk₀_comp_mk₀, hsπ, ← TotalExt.mk₀_comp_mk₀])
            (by rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, hmπ]) h]
        simp only [TotalExt.comp_assoc, y]

/-- **Weight-`h` twist identity for a lifted class.** If `ξ : TotalExt M G` has the same image
under `totalExtComparison ψ γ δ` as `weightedExtComparison φ β κ π α h q x`, and `(T_D, γ_G, τ_M)`
lifts along `e : ψ ⋙ T_D ⟶ T' ⋙ ψ` to a twist `(T', γ_S, τ_N')` scaling `weightedExtComparison`
by `t_S` and `m_S ^ h`, then pulling `ξ` back along `(T_D, γ_G, τ_M)` has the same image under
`totalExtComparison ψ γ δ` as scaling `totalExtComparison ψ γ δ ξ` by `t_S` and `m_S ^ h`. -/
theorem totalExtComparison_twist_eq_of_weightedExtComparison_eq
    {D : Type u''} [Category.{v''} D] [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {G M : D ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ D) (γ : ψ ⋙ G ⟶ S) (δ : N' ⟶ ψ ⋙ M)
    (T_D : D ⥤ D) (γ_G : T_D ⋙ G ⟶ G) (τ_M : M ⟶ T_D ⋙ M)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (e : ψ ⋙ T_D ⟶ T' ⋙ ψ)
    (hγ : whiskerRight e G ≫ T'.whiskerLeft γ ≫ γ_S = ψ.whiskerLeft γ_G ≫ γ)
    (hδ : δ ≫ ψ.whiskerLeft τ_M ≫ whiskerRight e M = τ_N' ≫ T'.whiskerLeft δ)
    (σ : φ ⟶ T' ⋙ φ) (tw_F' : F' ⟶ T' ⋙ F') {s_F' m_F' : F' ⟶ F'} {t_S m_S : S ⟶ S}
    (hβ : whiskerRight σ F ≫ T'.whiskerLeft β = β ≫ (s_F' ≫ tw_F'))
    (hα : τ_N' ≫ T'.whiskerLeft α = α ≫ whiskerRight σ N)
    {h q : ℕ}
    (hκ_tw : totalExtComparison T' γ_S tw_F'
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) =
      TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π))
    (hsκ : TotalExt.comp (TotalExt.mk₀ s_F') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ s_F')) (TotalExt.mk₀ m_F'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ m_F'))
    (hsπ : s_F' ≫ π = π ≫ t_S) (hmπ : m_F' ≫ π = π ≫ m_S)
    {x : Ext.{t} N F q} {ξ : TotalExt.{t''} M G}
    (hξ : weightedExtComparison φ β κ π α h q x = totalExtComparison ψ γ δ ξ) :
    totalExtComparison ψ γ δ (totalExtComparison T_D γ_G τ_M ξ) =
      TotalExt.comp (TotalExt.comp (totalExtComparison ψ γ δ ξ) (TotalExt.mk₀ t_S))
        ((TotalExt.mk₀ m_S) ^ h) := by
  rw [totalExtComparison_comm_of_natTrans ψ γ δ T_D γ_G τ_M T' γ_S τ_N' e hγ hδ ξ, ← hξ,
    totalExtComparison_weightedExtComparison_twist φ β κ π α T' γ_S τ_N' σ tw_F' hβ hα hκ_tw
      hsκ hmκ hsπ hmπ x]

/-- Specialization of `totalExtComparison_twist_eq_of_weightedExtComparison_eq` when `s_F' ≫ π = π`
and `m_S` lifts to `m_G : G ⟶ G` along `γ`: the twist of `ξ` has the same image under
`totalExtComparison ψ γ δ` as `TotalExt.comp ξ ((TotalExt.mk₀ m_G) ^ h)`. -/
theorem totalExtComparison_twist_eq_comp_pow_of_weightedExtComparison_eq
    {D : Type u''} [Category.{v''} D] [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {G M : D ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ D) (γ : ψ ⋙ G ⟶ S) (δ : N' ⟶ ψ ⋙ M)
    (T_D : D ⥤ D) (γ_G : T_D ⋙ G ⟶ G) (τ_M : M ⟶ T_D ⋙ M)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (e : ψ ⋙ T_D ⟶ T' ⋙ ψ)
    (hγ : whiskerRight e G ≫ T'.whiskerLeft γ ≫ γ_S = ψ.whiskerLeft γ_G ≫ γ)
    (hδ : δ ≫ ψ.whiskerLeft τ_M ≫ whiskerRight e M = τ_N' ≫ T'.whiskerLeft δ)
    (σ : φ ⟶ T' ⋙ φ) (tw_F' : F' ⟶ T' ⋙ F') {s_F' m_F' : F' ⟶ F'} {m_G : G ⟶ G} {m_S : S ⟶ S}
    (hβ : whiskerRight σ F ≫ T'.whiskerLeft β = β ≫ (s_F' ≫ tw_F'))
    (hα : τ_N' ≫ T'.whiskerLeft α = α ≫ whiskerRight σ N)
    {h q : ℕ}
    (hκ_tw : totalExtComparison T' γ_S tw_F'
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) =
      TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π))
    (hsκ : TotalExt.comp (TotalExt.mk₀ s_F') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ s_F')) (TotalExt.mk₀ m_F'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ m_F'))
    (hsπ : s_F' ≫ π = π) (hmπ : m_F' ≫ π = π ≫ m_S) (hmγ : ψ.whiskerLeft m_G ≫ γ = γ ≫ m_S)
    {x : Ext.{t} N F q} {ξ : TotalExt.{t''} M G}
    (hξ : weightedExtComparison φ β κ π α h q x = totalExtComparison ψ γ δ ξ) :
    totalExtComparison ψ γ δ (totalExtComparison T_D γ_G τ_M ξ) =
      totalExtComparison ψ γ δ (TotalExt.comp ξ ((TotalExt.mk₀ m_G) ^ h)) := by
  rw [totalExtComparison_twist_eq_of_weightedExtComparison_eq φ β κ π α ψ γ δ T_D γ_G τ_M
      T' γ_S τ_N' e hγ hδ σ tw_F' hβ hα hκ_tw hsκ hmκ (hsπ.trans (Category.comp_id π).symm) hmπ hξ,
    TotalExt.comp_mk₀_id, totalExtComparison_comp_mk₀_pow ψ γ δ hmγ h ξ]

end WeightedTwist

end CategoryTheory.Functor
