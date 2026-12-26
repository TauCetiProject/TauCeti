/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct

/-!
# Comparison maps on total Ext groups of functors

A comparison `(φ, β)` with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, together with `α : N' ⟶ φ ⋙ N`,
induces `CategoryTheory.Functor.totalExtComparison φ β α : TotalExt N F →+ TotalExt N' F'`
extending `CategoryTheory.Functor.extComparison` across all degrees at once.

We establish degreewise agreement (`totalExtComparison_of`), source and coefficient naturality
(`mk₀_comp_totalExtComparison`, `totalExtComparison_comp_mk₀`, `totalExtComparison_comp_mk₀_pow`),
composition and whiskering (`totalExtComparison_totalExtComparison`,
`totalExtComparison_whiskerRight_comp`, `totalExtComparison_comm_of_natTrans`), and
compatibility with endofunctor twists (`totalExtComparison_twist`), precomposition by restricted
`TotalExt` classes (`comp_totalExtComparison_whiskerRight`), total external products
(`totalExtComparison_externalProduct`, `totalExtComparison_externalProduct_comp_mk₀`, and
`totalExtComparison_of_mk₀_comp_externalProduct` for sources identified with tensor products), and
their whiskered form along `η : Θ' ⟶ φ ⋙ Θ` (`totalExtComparison_externalProduct_whiskerRight`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.TotalH.pull_twist`,
  `New.Variety.Comparison.pull_comp_restrictAlong`, `New.Variety.Comparison.pull_cup`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u'' v₃ u₃

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N : C ⥤ AddCommGrpCat.{w}}

/-- Naturality of `TotalExt.map` along left whiskering of a natural transformation `η : φ ⟶ ψ`. -/
lemma comp_map_whiskeringLeft_mk₀_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ)
    (x : TotalExt.{t} N F) :
    comp (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x)
        (mk₀ (Functor.whiskerRight η F)) =
      comp (mk₀ (Functor.whiskerRight η N))
        (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj ψ) x) :=
  comp_map_mk₀ ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
    ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).map η) x

end CategoryTheory.Abelian.TotalExt

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F G N M : C ⥤ AddCommGrpCat.{w}} {F' G' N' M' : C' ⥤ AddCommGrpCat.{w}}

/-- The *total comparison map* `TotalExt N F →+ TotalExt N' F'` of `(φ, β)` along `α`:
restrict along `φ`, push forward by `β`, and pull back by `α`. -/
noncomputable def totalExtComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    TotalExt.{t} N F →+ TotalExt.{t'} N' F' :=
  (TotalExt.comp (TotalExt.mk₀ α)).comp
    ((TotalExt.comp.flip (TotalExt.mk₀ β)).comp
      (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)))

/-- Unfolding lemma for `totalExtComparison`. -/
lemma totalExtComparison_apply (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (x : TotalExt.{t} N F) :
    totalExtComparison φ β α x = TotalExt.comp (TotalExt.mk₀ α)
      (TotalExt.comp (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x)
        (TotalExt.mk₀ β)) := by rfl

/-- On homogeneous classes, `totalExtComparison` agrees with `extComparison`. -/
@[simp]
lemma totalExtComparison_of (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) {n : ℕ}
    (x : Ext.{t} N F n) :
    totalExtComparison φ β α (DirectSum.of _ n x) =
      DirectSum.of _ n (extComparison φ β α n x) := by
  rw [totalExtComparison_apply, TotalExt.map_of]
  simp only [TotalExt.mk₀, whiskeringLeft_obj_obj]
  rw [TotalExt.comp_of_of _ _ (add_zero n), TotalExt.comp_of_of _ _ (zero_add n),
    extComparison_apply]

/-- Total comparison maps are natural in the source. -/
lemma mk₀_comp_totalExtComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {a' : M' ⟶ N'}
    {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M} (h : a' ≫ a = b ≫ φ.whiskerLeft γ)
    (x : TotalExt.{t} N F) :
    TotalExt.comp (TotalExt.mk₀ a') (totalExtComparison φ β a x) =
      totalExtComparison φ β b (TotalExt.comp (TotalExt.mk₀ γ) x) := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀, ← TotalExt.comp_assoc,
    TotalExt.mk₀_comp_mk₀, whiskeringLeft_obj_map, h]
  simp only [whiskeringLeft_obj_obj]

/-- Total comparison maps are natural in the coefficients. -/
lemma totalExtComparison_comp_mk₀ (φ : C' ⥤ C) {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'} {γ : F ⟶ G}
    {γ' : F' ⟶ G'} (h : φ.whiskerLeft γ ≫ β' = β ≫ γ') (α : N' ⟶ φ ⋙ N)
    (x : TotalExt.{t} N F) :
    totalExtComparison φ β' α (TotalExt.comp x (TotalExt.mk₀ γ)) =
      TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ γ') := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀, TotalExt.comp_assoc,
    TotalExt.mk₀_comp_mk₀, whiskeringLeft_obj_map, h]

/-- Total comparison maps commute with powers `(TotalExt.mk₀ m) ^ h` of intertwining coefficient
endomorphisms. -/
theorem totalExtComparison_comp_mk₀_pow (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    {m : F ⟶ F} {m' : F' ⟶ F'} (hm : φ.whiskerLeft m ≫ β = β ≫ m')
    (h : ℕ) (x : TotalExt.{t} N F) :
    totalExtComparison φ β α (TotalExt.comp x ((TotalExt.mk₀ m) ^ h)) =
      TotalExt.comp (totalExtComparison φ β α x) ((TotalExt.mk₀ m') ^ h) := by
  induction h generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, TotalExt.one_eq_mk₀_id, TotalExt.one_eq_mk₀_id,
      TotalExt.comp_mk₀_id, TotalExt.comp_mk₀_id]
  | succ h ih =>
    rw [pow_succ, pow_succ, TotalExt.mul_eq_comp, TotalExt.mul_eq_comp, ← TotalExt.comp_assoc,
      ← TotalExt.comp_assoc, totalExtComparison_comp_mk₀ φ hm, ih]

/-- Total comparison maps compose. -/
lemma totalExtComparison_totalExtComparison {C'' : Type u''} [Category.{v''} C'']
    [HasExt.{t''} (C'' ⥤ AddCommGrpCat.{w})] {F'' N'' : C'' ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (ψ : C'' ⥤ C') (β : φ ⋙ F ⟶ F') (β' : ψ ⋙ F' ⟶ F'')
    (α : N' ⟶ φ ⋙ N) (α' : N'' ⟶ ψ ⋙ N') (x : TotalExt.{t} N F) :
    totalExtComparison ψ β' α' (totalExtComparison φ β α x) =
      totalExtComparison (ψ ⋙ φ) (ψ.whiskerLeft β ≫ β') (α' ≫ ψ.whiskerLeft α) x := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀,
    ← TotalExt.mk₀_comp_mk₀, TotalExt.comp_assoc, whiskeringLeft_obj_map]
  rw [TotalExt.map_map ((whiskeringLeft C' C _).obj φ) ((whiskeringLeft C'' C' _).obj ψ) x]
  simp only [← whiskeringLeft_obj_comp, whiskeringLeft_obj_obj, Functor.assoc]

/-- Moving a natural transformation `η : φ ⟶ ψ` from the coefficients to the source. -/
lemma totalExtComparison_whiskerRight_comp {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ φ ⋙ N) (x : TotalExt.{t} N F) :
    totalExtComparison φ (whiskerRight η F ≫ β) α x =
      totalExtComparison ψ β (α ≫ whiskerRight η N) x := by
  simp only [totalExtComparison_apply, ← TotalExt.mk₀_comp_mk₀, TotalExt.comp_assoc]
  rw [← TotalExt.comp_assoc (TotalExt.map _ x), TotalExt.comp_map_whiskeringLeft_mk₀_whiskerRight,
    TotalExt.comp_assoc]
  simp only [whiskeringLeft_obj_obj]

/-- If `η : φ ⟶ ψ` intertwines `β : φ ⋙ F ⟶ F'` and `β' : ψ ⋙ F ⟶ G'` via `s : F' ⟶ G'`,
then pulling back along `α ≫ whiskerRight η N` agrees with pushing `totalExtComparison φ β α x`
forward along `s`. -/
lemma totalExtComparison_comp_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : φ ⋙ F ⟶ F')
    (β' : ψ ⋙ F ⟶ G') (s : F' ⟶ G') (hβ : whiskerRight η F ≫ β' = β ≫ s) (α : N' ⟶ φ ⋙ N)
    (x : TotalExt.{t} N F) :
    totalExtComparison ψ β' (α ≫ whiskerRight η N) x =
      TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ s) := by
  rw [← totalExtComparison_whiskerRight_comp, hβ]
  simpa only [TotalExt.comp_mk₀_id] using
    totalExtComparison_comp_mk₀ φ (β := β) (β' := β ≫ s) (γ := 𝟙 F) (γ' := s) (by simp) α x

/-- Compatibility of a comparison image with an endofunctor twist `ψ : C' ⥤ C'` intertwined
via `σ : φ ⟶ ψ ⋙ φ`. -/
theorem totalExtComparison_twist (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ C') (σ : φ ⟶ ψ ⋙ φ) (α' : N' ⟶ ψ ⋙ N') (s : F' ⟶ ψ ⋙ F')
    (hβ : whiskerRight σ F ≫ ψ.whiskerLeft β = β ≫ s)
    (hα : α' ≫ ψ.whiskerLeft α = α ≫ whiskerRight σ N) (x : TotalExt.{t} N F) :
    TotalExt.comp (TotalExt.mk₀ α') (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj ψ)
        (totalExtComparison φ β α x)) =
      TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ s) := by
  calc TotalExt.comp (TotalExt.mk₀ α')
        (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj ψ)
          (totalExtComparison φ β α x))
      = totalExtComparison ψ (𝟙 (ψ ⋙ F')) α' (totalExtComparison φ β α x) := by
          simp only [totalExtComparison_apply, TotalExt.comp_mk₀_id, whiskeringLeft_obj_obj]
    _ = totalExtComparison (ψ ⋙ φ) (ψ.whiskerLeft β) (α ≫ whiskerRight σ N) x := by
          rw [totalExtComparison_totalExtComparison, Category.comp_id, hα]
    _ = TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ s) :=
          totalExtComparison_comp_whiskerRight σ β (ψ.whiskerLeft β) s hβ α x

/-- If `e : φ ⋙ T ⟶ T' ⋙ φ` intertwines the coefficient maps `γ`, `γ'` and the source maps
`τ`, `τ'` with `(φ, β, α)`, then `totalExtComparison φ β α` intertwines the twist
`totalExtComparison T γ τ` on `C` with the twist `totalExtComparison T' γ' τ'` on `C'`. -/
theorem totalExtComparison_comm_of_natTrans (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (T : C ⥤ C) (γ : T ⋙ F ⟶ F) (τ : N ⟶ T ⋙ N)
    (T' : C' ⥤ C') (γ' : T' ⋙ F' ⟶ F') (τ' : N' ⟶ T' ⋙ N')
    (e : φ ⋙ T ⟶ T' ⋙ φ)
    (hγ : whiskerRight e F ≫ T'.whiskerLeft β ≫ γ' = φ.whiskerLeft γ ≫ β)
    (hα : α ≫ φ.whiskerLeft τ ≫ whiskerRight e N = τ' ≫ T'.whiskerLeft α)
    (x : TotalExt.{t} N F) :
    totalExtComparison φ β α (totalExtComparison T γ τ x) =
      totalExtComparison T' γ' τ' (totalExtComparison φ β α x) := by
  rw [totalExtComparison_totalExtComparison, ← hγ, totalExtComparison_whiskerRight_comp,
    Category.assoc, hα, ← totalExtComparison_totalExtComparison]

/-- Pulling back along `(φ, β)` and `η : Θ' ⟶ φ ⋙ Θ` commutes in `TotalExt` with precomposition
by a class `ξ : TotalExt N₂ N₁` on `A`, restricted along `Θ` before and `Θ'` after. -/
theorem comp_totalExtComparison_whiskerRight {A : Type u₃} [Category.{v₃} A]
    [HasExt.{t''} (A ⥤ AddCommGrpCat.{w})] {N₁ N₂ : A ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Θ : C ⥤ A} {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ)
    (ξ : TotalExt.{t''} N₂ N₁) (x : TotalExt.{t} (Θ ⋙ N₁) F) :
    TotalExt.comp (TotalExt.map ((whiskeringLeft C' A AddCommGrpCat.{w}).obj Θ') ξ)
        (totalExtComparison φ β (whiskerRight η N₁) x) =
      totalExtComparison φ β (whiskerRight η N₂)
        (TotalExt.comp (TotalExt.map ((whiskeringLeft C A AddCommGrpCat.{w}).obj Θ) ξ) x) := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, ← TotalExt.comp_assoc]
  rw [TotalExt.map_map]
  simp only [← whiskeringLeft_obj_comp, whiskeringLeft_obj_obj]
  exact congrArg (fun z ↦ TotalExt.comp (TotalExt.comp z _) (TotalExt.mk₀ β))
    (TotalExt.comp_map_whiskeringLeft_mk₀_whiskerRight η ξ)

/-- **Total comparison maps respect total external products.** -/
theorem totalExtComparison_externalProduct {M' : C ⥤ AddCommGrpCat.{w}}
    {N₁ N₂ : C' ⥤ AddCommGrpCat.{w}} [G.HasFlatValues] [G'.HasFlatValues]
    [M.HasFlatValues] [N₁.HasFlatValues] (φ : C' ⥤ C)
    (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (α₁ : N₁ ⟶ φ ⋙ M) (α₂ : N₂ ⟶ φ ⋙ M')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} M' G) :
    totalExtComparison φ
        (((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG :
          φ ⋙ ((objectwiseTensor C).obj F).obj G ⟶ _)
        (((objectwiseTensor C').map α₁).app N₂ ≫ ((objectwiseTensor C').obj (φ ⋙ M)).map α₂ :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj M).obj M')
        (TotalExt.externalProduct x y) =
      TotalExt.externalProduct (totalExtComparison φ βF α₁ x) (totalExtComparison φ βG α₂ y) := by
  rw [totalExtComparison_apply, TotalExt.map_whiskeringLeft_externalProduct]
  simp only [totalExtComparison_apply, TotalExt.mk₀_comp_externalProduct,
    TotalExt.externalProduct_comp_mk₀_left_right, whiskeringLeft_obj_obj]
  -- `((objectwiseTensor C').obj (φ ⋙ A)).obj (φ ⋙ B)` is definitionally
  -- `φ ⋙ ((objectwiseTensor C).obj A).obj B`.
  rfl

/-- **Total comparison maps respect paired external products.** If `(φ, βF)`, `(φ, βG)`, `(φ, βK)`
intertwine pairings `μ : F ⊗ G ⟶ K` and `μ' : F' ⊗ G' ⟶ K'`, then `totalExtComparison` carries
`externalProduct x y · mk₀ μ` to `externalProduct (pull x) (pull y) · mk₀ μ'`. -/
theorem totalExtComparison_externalProduct_comp_mk₀ {K : C ⥤ AddCommGrpCat.{w}}
    {K' : C' ⥤ AddCommGrpCat.{w}} {M' : C ⥤ AddCommGrpCat.{w}}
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

/-- **Comparison of external products.** If `(φ, βF)`, `(φ, βG)`, `(φ, βK)` intertwine pairings
`μ : F ⊗ G ⟶ K` and `μ' : F' ⊗ G' ⟶ K'`, and `α₁₂` is `α₁ ⊗ α₂` up to maps `τ`, `τ'` from the
sources to tensor products, the comparison of the external product of `x` and `y` along `μ` is the
external product of the comparisons along `μ'`, read through `τ` and `τ'`. -/
theorem totalExtComparison_of_mk₀_comp_externalProduct {K : C ⥤ AddCommGrpCat.{w}}
    {K' : C' ⥤ AddCommGrpCat.{w}} {N₂ N₁₂ : C ⥤ AddCommGrpCat.{w}}
    {N₂' N₁₂' : C' ⥤ AddCommGrpCat.{w}} [G.HasFlatValues] [G'.HasFlatValues]
    [N.HasFlatValues] [N'.HasFlatValues] (φ : C' ⥤ C)
    (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : φ.whiskerLeft μ ≫ βK = ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫
      ((objectwiseTensor C').obj F').map βG ≫ μ')
    (τ : N₁₂ ⟶ ((objectwiseTensor C).obj N).obj N₂)
    (τ' : N₁₂' ⟶ ((objectwiseTensor C').obj N').obj N₂')
    (α₁ : N' ⟶ φ ⋙ N) (α₂ : N₂' ⟶ φ ⋙ N₂) (α₁₂ : N₁₂' ⟶ φ ⋙ N₁₂)
    (hα : α₁₂ ≫ φ.whiskerLeft τ = τ' ≫ ((objectwiseTensor C').map α₁).app N₂' ≫
      ((objectwiseTensor C').obj (φ ⋙ N)).map α₂)
    {q q' n : ℕ} (h : q + q' = n) (x : Ext.{t} N F q) (y : Ext.{t} N₂ G q') :
    totalExtComparison φ βK α₁₂
        (DirectSum.of _ n ((Ext.mk₀ τ).comp (Ext.externalProduct μ x y h) (zero_add n))) =
      TotalExt.comp (TotalExt.mk₀ τ') (TotalExt.comp (TotalExt.externalProduct
        (totalExtComparison φ βF α₁ (DirectSum.of _ q x))
        (totalExtComparison φ βG α₂ (DirectSum.of _ q' y))) (TotalExt.mk₀ μ')) := by
  -- write the class as `τ · (x ⊠ y) · μ`, move `τ` across the comparison along `hα`, and apply
  -- the product rule for the pairings
  rw [← TotalExt.comp_of_of (Ext.mk₀ _) _ (zero_add n),
    ← TotalExt.externalProduct_of_of_comp_mk₀ _ _ _ h]
  exact (mk₀_comp_totalExtComparison φ βK hα.symm _).symm.trans
    (congrArg (TotalExt.comp (TotalExt.mk₀ τ'))
      (totalExtComparison_externalProduct_comp_mk₀ φ βF βG βK hμ.symm α₁ α₂ _ _))

/-- **Comparison maps respect external products along right-whiskered natural transformations
(`TotalExt`).** For `η : Θ' ⟶ φ ⋙ Θ` and `N, N' : A ⥤ AddCommGrpCat` with `Θ ⋙ N` and `Θ' ⋙ N`
of flat values, pulling back `TotalExt.externalProduct x y · mk₀ μ` along `(φ, βK)` and
`whiskerRight η (((objectwiseTensor A).obj N).obj N')` equals the `μ'`-product of the pull-backs
along `whiskerRight η N` and `whiskerRight η N'`. -/
theorem totalExtComparison_externalProduct_whiskerRight {A : Type u₃} [Category.{v₃} A]
    {K : C ⥤ AddCommGrpCat.{w}} {K' : C' ⥤ AddCommGrpCat.{w}}
    [G.HasFlatValues] [G'.HasFlatValues] {N N' : A ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (βK : φ ⋙ K ⟶ K')
    {μ : ((objectwiseTensor C).obj F).obj G ⟶ K}
    {μ' : ((objectwiseTensor C').obj F').obj G' ⟶ K'}
    (hμ : ((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG ≫
      μ' = φ.whiskerLeft μ ≫ βK)
    {Θ : C ⥤ A} {Θ' : C' ⥤ A} [(Θ ⋙ N).HasFlatValues] [(Θ' ⋙ N).HasFlatValues]
    (η : Θ' ⟶ φ ⋙ Θ) (x : TotalExt.{t} (Θ ⋙ N) F) (y : TotalExt.{t} (Θ ⋙ N') G) :
    totalExtComparison φ βK (whiskerRight η (((objectwiseTensor A).obj N).obj N'))
        (TotalExt.comp (TotalExt.externalProduct x y) (TotalExt.mk₀ μ)) =
      TotalExt.comp (TotalExt.externalProduct (totalExtComparison φ βF (whiskerRight η N) x)
        (totalExtComparison φ βG (whiskerRight η N') y)) (TotalExt.mk₀ μ') := by
  -- The codomain retyping of `objectwiseTensor.whiskerRight_obj_obj` to
  -- `φ ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')` holds by
  -- `objectwiseTensor.comp_obj_obj` (`rfl`).
  have hη : whiskerRight η (((objectwiseTensor A).obj N).obj N') =
      (((objectwiseTensor C').map (whiskerRight η N)).app (Θ' ⋙ N') ≫
        ((objectwiseTensor C').obj (φ ⋙ Θ ⋙ N)).map (whiskerRight η N') :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')) :=
    objectwiseTensor.whiskerRight_obj_obj η N N'
  have h := totalExtComparison_externalProduct_comp_mk₀ φ βF βG βK hμ
    (whiskerRight η N) (whiskerRight η N') x y
  rwa [← hη] at h

end CategoryTheory.Functor
