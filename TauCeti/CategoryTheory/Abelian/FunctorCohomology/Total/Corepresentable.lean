/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

/-!
# Total Ext groups of corepresentable functors

If `Y : C ⥤ Type w` is corepresented by `A : C` (`e : Y.CorepresentableBy A`), then the free
abelian functor `ℤ[Y] = Y ⋙ AddCommGrpCat.free` is projective
(`CategoryTheory.projective_free`), so its higher Ext groups vanish and `TotalExt (ℤ[Y], G)` is
concentrated in degree zero. Composing with the additive Yoneda isomorphism
`CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv` identifies `G.obj A` with
`TotalExt (ℤ[Y], G)`.

## Main definitions and results

* `CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv`: the additive isomorphism
  `G.obj A ≃+ TotalExt (Y ⋙ AddCommGrpCat.free) G`.
* `CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_comp_mk₀`,
  `CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_symm_comp_mk₀`: naturality in `G`.
* `CategoryTheory.Functor.CorepresentableBy.mk₀_comp_totalExtAddEquiv`,
  `CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_symm_mk₀_comp`: naturality along a
  morphism `ψ : Y' ⟶ Y` of corepresentable functors.
* `CategoryTheory.Functor.CorepresentableBy.totalExtComparison_totalExtAddEquiv`,
  `CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_symm_totalExtComparison`:
  compatibility with `CategoryTheory.Functor.totalExtComparison`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.TotalH.sectionEquiv`,
  `New.Variety.TotalH.bijective_directSum_of_zero_reprBy`) and
  `src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean`
  (`New.Variety.TotalH.comp_homClass_sectionEquiv`). Adapted for arbitrary corepresentable
  functors on an arbitrary category.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor.CorepresentableBy

section Basic

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A) (G : C ⥤ AddCommGrpCat.{w})

/-- **Total-Ext Yoneda isomorphism.** If `Y : C ⥤ Type w` is corepresented by `A`, then
`TotalExt (Y ⋙ AddCommGrpCat.free) G` is concentrated in degree zero and is canonically isomorphic
to `G.obj A`. -/
noncomputable def totalExtAddEquiv : G.obj A ≃+ TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G where
  toFun g := TotalExt.mk₀ ((e.freeHomAddEquiv G).symm g)
  invFun x := e.freeHomAddEquiv G (Ext.addEquiv₀ (x 0))
  left_inv g := by
    dsimp only
    rw [DirectSum.of_eq_same, (Ext.mk₀_bijective _ _).injective (Ext.mk₀_addEquiv₀_apply _),
      AddEquiv.apply_symm_apply]
  right_inv x := by
    have : Y.IsCorepresentable := e.isCorepresentable
    ext n
    cases n with
    | zero => rw [DirectSum.of_eq_same, AddEquiv.symm_apply_apply, Ext.mk₀_addEquiv₀_apply]
    | succ n =>
      rw [DirectSum.of_eq_of_ne 0 (n + 1) _ (Nat.succ_ne_zero n)]
      exact (Ext.eq_zero_of_projective (x (n + 1))).symm
  map_add' g₁ g₂ := by
    simp only [TotalExt.mk₀]
    rw [AddEquiv.map_add, Ext.mk₀_add, AddMonoidHom.map_add]

/-- `totalExtAddEquiv` sends `g ∈ G(A)` to the degree-zero class of its Yoneda morphism. -/
@[simp]
lemma totalExtAddEquiv_apply (g : G.obj A) :
    e.totalExtAddEquiv G g = TotalExt.mk₀ ((e.freeHomAddEquiv G).symm g) := by rfl

/-- The inverse of `totalExtAddEquiv` evaluates the degree-zero component at the universal
element. -/
lemma totalExtAddEquiv_symm_apply (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e.totalExtAddEquiv G).symm x = e.freeHomAddEquiv G (Ext.addEquiv₀ (x 0)) := by rfl

/-- On the degree-zero class of `f : Y ⋙ AddCommGrpCat.free ⟶ G`, `(totalExtAddEquiv).symm`
recovers `e.freeHomAddEquiv G f`. -/
@[simp]
lemma totalExtAddEquiv_symm_mk₀ (f : Y ⋙ AddCommGrpCat.free ⟶ G) :
    (e.totalExtAddEquiv G).symm (TotalExt.mk₀ f) = e.freeHomAddEquiv G f := by
  rw [totalExtAddEquiv_symm_apply, DirectSum.of_eq_same,
    (Ext.mk₀_bijective _ _).injective (Ext.mk₀_addEquiv₀_apply _)]

/-- Naturality of `totalExtAddEquiv` in the coefficient functor `G`. -/
lemma totalExtAddEquiv_comp_mk₀ {G' : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ G') (g : G.obj A) :
    TotalExt.comp (e.totalExtAddEquiv G g) (TotalExt.mk₀ α) =
      e.totalExtAddEquiv G' (α.app A g) := by
  rw [totalExtAddEquiv_apply, TotalExt.mk₀_comp_mk₀, totalExtAddEquiv_apply]
  congr 1
  apply (e.freeHomAddEquiv G').injective
  rw [e.freeHomAddEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Naturality of `(totalExtAddEquiv).symm` in the coefficient functor `G`. -/
lemma totalExtAddEquiv_symm_comp_mk₀ {G' : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ G')
    (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e.totalExtAddEquiv G').symm (TotalExt.comp x (TotalExt.mk₀ α)) =
      α.app A ((e.totalExtAddEquiv G).symm x) := by
  obtain ⟨g, rfl⟩ := (e.totalExtAddEquiv G).surjective x
  rw [e.totalExtAddEquiv_comp_mk₀ G α g, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- Naturality of `totalExtAddEquiv` along `ψ : Y' ⟶ Y`: precomposition with `ℤ[ψ]` corresponds
to applying `G.map` to the induced morphism `A ⟶ A'`. -/
lemma mk₀_comp_totalExtAddEquiv {Y' : C ⥤ Type w} {A' : C} (e' : Y'.CorepresentableBy A')
    (ψ : Y' ⟶ Y) (g : G.obj A) :
    TotalExt.comp (TotalExt.mk₀ (Functor.whiskerRight ψ AddCommGrpCat.free))
        (e.totalExtAddEquiv G g) =
      e'.totalExtAddEquiv G (G.map (e.homEquiv.symm (ψ.app A' (e'.homEquiv (𝟙 A')))) g) := by
  rw [totalExtAddEquiv_apply, TotalExt.mk₀_comp_mk₀, totalExtAddEquiv_apply]
  congr 1
  apply (e'.freeHomAddEquiv G).injective
  rw [AddEquiv.apply_symm_apply, e'.freeHomAddEquiv_apply, NatTrans.comp_app,
    Functor.whiskerRight_app]
  exact e.freeHomAddEquiv_symm_apply_app_of G g (ψ.app A' (e'.homEquiv (𝟙 A')))

/-- Naturality of `(totalExtAddEquiv).symm` along `ψ : Y' ⟶ Y`. -/
lemma totalExtAddEquiv_symm_mk₀_comp {Y' : C ⥤ Type w} {A' : C} (e' : Y'.CorepresentableBy A')
    (ψ : Y' ⟶ Y) (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e'.totalExtAddEquiv G).symm
        (TotalExt.comp (TotalExt.mk₀ (Functor.whiskerRight ψ AddCommGrpCat.free)) x) =
      G.map (e.homEquiv.symm (ψ.app A' (e'.homEquiv (𝟙 A')))) ((e.totalExtAddEquiv G).symm x) := by
  obtain ⟨g, rfl⟩ := (e.totalExtAddEquiv G).surjective x
  rw [e.mk₀_comp_totalExtAddEquiv G e' ψ g, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end Basic

section Comparison

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)
  {Y' : C' ⥤ Type w} {A' : C'} (e' : Y'.CorepresentableBy A')

/-- Compatibility of `totalExtAddEquiv` with `Functor.totalExtComparison`. -/
lemma totalExtComparison_totalExtAddEquiv (φ : C' ⥤ C) {G : C ⥤ AddCommGrpCat.{w}}
    {G' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ G ⟶ G') (α : Y' ⟶ φ ⋙ Y) (g : G.obj A) :
    Functor.totalExtComparison φ β (Functor.whiskerRight α AddCommGrpCat.free)
        (e.totalExtAddEquiv G g) =
      e'.totalExtAddEquiv G'
        (β.app A' (G.map (e.homEquiv.symm (α.app A' (e'.homEquiv (𝟙 A')))) g)) := by
  rw [totalExtAddEquiv_apply, totalExtAddEquiv_apply, Functor.totalExtComparison_apply,
    TotalExt.map_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀]
  congr 1
  apply (e'.freeHomAddEquiv G').injective
  rw [AddEquiv.apply_symm_apply, e'.freeHomAddEquiv_comp, e'.freeHomAddEquiv_apply,
    NatTrans.comp_app, Functor.whiskerRight_app]
  exact congrArg (β.app A')
    (e.freeHomAddEquiv_symm_apply_app_of G g (α.app A' (e'.homEquiv (𝟙 A'))))

/-- Compatibility of `(totalExtAddEquiv).symm` with `Functor.totalExtComparison`. -/
lemma totalExtAddEquiv_symm_totalExtComparison (φ : C' ⥤ C) {G : C ⥤ AddCommGrpCat.{w}}
    {G' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ G ⟶ G') (α : Y' ⟶ φ ⋙ Y)
    (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e'.totalExtAddEquiv G').symm
        (Functor.totalExtComparison φ β (Functor.whiskerRight α AddCommGrpCat.free) x) =
      β.app A' (G.map (e.homEquiv.symm (α.app A' (e'.homEquiv (𝟙 A'))))
        ((e.totalExtAddEquiv G).symm x)) := by
  obtain ⟨g, rfl⟩ := (e.totalExtAddEquiv G).surjective x
  rw [e.totalExtComparison_totalExtAddEquiv e' φ β α g, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]

end Comparison

end CategoryTheory.Functor.CorepresentableBy
