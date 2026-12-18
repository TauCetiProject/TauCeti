/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Base change of relative functor complexes

Consider a pullback square of simplicial sets with sides `t : E' ⟶ E`, `p' : E' ⟶ B'`,
`p : E ⟶ B` and `b : B' ⟶ B`, and a map `f : K ⟶ B'`. A map `K ⊗ Δ[n] ⟶ E'` over `f` is the same
as a map `K ⊗ Δ[n] ⟶ E` over `f ≫ b`, by the universal property of the pullback. So
postcomposition with `t` is an isomorphism `Fun_{B'}(K, E') ≅ Fun_B(K, E)` of relative functor
complexes (`SSet.ihomOver.isoOfIsPullback`). For `f` the identity of `B'`, it identifies the
sections of `p'` with the functors from `B'` to `E` over `b`; this is how the algebras over an
`∞`-operad in a pulled-back symmetric monoidal quasicategory are compared with maps of
`∞`-operads.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

universe u

namespace SSet.ihomOver

variable {K E E' B B' : SSet.{u}} {t : E' ⟶ E} {p' : E' ⟶ B'} {p : E ⟶ B} {b : B' ⟶ B}
  {f : K ⟶ B'} {g : K ⟶ B}

/-- **Base change of relative functor complexes.** For a pullback square with sides
`t : E' ⟶ E`, `p' : E' ⟶ B'`, `p : E ⟶ B` and `b : B' ⟶ B`, and maps `f : K ⟶ B'` and
`g : K ⟶ B` with `f ≫ b = g`, postcomposition with `t` is an isomorphism
`Fun_{B'}(K, E') ≅ Fun_B(K, E)` from the functors over `f` to the functors over `g`. -/
noncomputable def isoOfIsPullback (sq : IsPullback t p' p b) (h : f ≫ b = g) :
    (ihomOver p' f : SSet) ≅ ihomOver p g where
  hom := homEquiv.symm ⟨(homEquiv (𝟙 (ihomOver p' f : SSet))).val ≫ t, by
    rw [Category.assoc, sq.w, ← Category.assoc, (homEquiv _).property, Category.assoc, h]⟩
  inv := homEquiv.symm ⟨sq.lift (homEquiv (𝟙 (ihomOver p g : SSet))).val (fst K _ ≫ f) (by
    rw [(homEquiv _).property, Category.assoc, h]), sq.lift_snd _ _ _⟩
  hom_inv_id := homEquiv.injective <| Subtype.ext <| by
    refine sq.hom_ext ?_ ?_
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, Category.assoc, sq.lift_fst,
        ← homEquiv_comp_coe, Category.comp_id, Equiv.apply_symm_apply]
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, Category.assoc, sq.lift_snd,
        whiskerLeft_fst_assoc, (homEquiv _).property]
  inv_hom_id := homEquiv.injective <| Subtype.ext <| by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← Category.assoc, ← homEquiv_comp_coe,
      Category.comp_id, Equiv.apply_symm_apply, sq.lift_fst]

/-- Under the universal property, base change postcomposes a family of functors over `f` with
`t`. -/
lemma homEquiv_comp_isoOfIsPullback_hom_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    {Z : SSet.{u}} (φ : Z ⟶ ihomOver p' f) :
    (homEquiv (φ ≫ (isoOfIsPullback sq h).hom)).val = (homEquiv φ).val ≫ t := by
  rw [homEquiv_comp_coe, isoOfIsPullback, Equiv.apply_symm_apply, ← Category.assoc,
    ← homEquiv_comp_coe, Category.comp_id]

/-- Under the universal property, the inverse of base change is the lift to the pullback of a
family of functors over `g` and the projection to `K` followed by `f`. -/
lemma homEquiv_comp_isoOfIsPullback_inv_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    {Z : SSet.{u}} (φ : Z ⟶ ihomOver p g) :
    (homEquiv (φ ≫ (isoOfIsPullback sq h).inv)).val =
      sq.lift (homEquiv φ).val (fst K Z ≫ f)
        (by rw [(homEquiv φ).property, Category.assoc, h]) := by
  refine sq.hom_ext ?_ ?_
  · rw [sq.lift_fst, ← homEquiv_comp_isoOfIsPullback_hom_coe sq h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · rw [sq.lift_snd, (homEquiv _).property]

/-- Base change is postcomposition with `t` on the ambient internal homs. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_hom_ι (sq : IsPullback t p' p b) (h : f ≫ b = g) :
    (isoOfIsPullback sq h).hom ≫ (ihomOver p g).ι = (ihomOver p' f).ι ≫ (ihom K).map t := by
  simp only [isoOfIsPullback, homEquiv_symm_apply_ι, curry_natural_right, homEquiv_apply_coe,
    Category.id_comp, curry_uncurry]

/-- On vertices, base change postcomposes a functor over `f` with `t`. -/
lemma obj₀Equiv_isoOfIsPullback_hom_app_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    (v : (ihomOver p' f : SSet) _⦋0⦌) :
    (obj₀Equiv ((isoOfIsPullback sq h).hom.app _ v)).val = (obj₀Equiv v).val ≫ t := by
  have H := homEquiv_comp_isoOfIsPullback_hom_coe sq h (𝟙 _)
  rw [Category.id_comp] at H
  rw [obj₀Equiv_app_coe, H, ← Category.assoc, ← obj₀Equiv_app_coe]
  -- The identity of `Fun_{B'}(K, E')` fixes the vertex `v`.
  rfl

/-- On vertices, the inverse of base change sends a functor over `g` to its unique lift to `E'`
over `f`. -/
lemma obj₀Equiv_isoOfIsPullback_inv_app_coe_comp (sq : IsPullback t p' p b) (h : f ≫ b = g)
    (v : (ihomOver p g : SSet) _⦋0⦌) :
    (obj₀Equiv ((isoOfIsPullback sq h).inv.app _ v)).val ≫ t = (obj₀Equiv v).val := by
  rw [← obj₀Equiv_isoOfIsPullback_hom_app_coe sq h, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, ConcreteCategory.id_apply]

end SSet.ihomOver
