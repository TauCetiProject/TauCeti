/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Upper
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.OrderDiagram

/-!
# Gluing rectangular grids on the upper triangle

A map from `Cpt_n` to the cartesian bisimplicial nerve assigns grids compatibly
to rectangles. Restricting along chains of intervals and applying the comparison to
the nerve gives a string of composable arrows on each chain. These strings assemble
into a diagram on the triangle. On any rectangle this construction recovers the
original grid, since on square grids the comparison is ordinary diagonal restriction.
-/

open CategoryTheory Opposite Simplicial CategoryTheory.Prod

universe u v

namespace TauCeti.cartesianBiNerve

open compactificationBisimplex

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
  {n m : ℕ} (τ : compactificationBisimplex.obj ⦋n⦌ ⟶ cartesianBiNerve C E₁ E₂)

/-- Evaluate a compatible family of grids on a chain of intervals. -/
private noncomputable def chain (f : Fin (m + 1) →o Index n) : ComposableArrows C m :=
  (restrictedCartesianNerveToNerve C E₁ E₂).app (op ⦋m⦌) ((homEquiv m n).symm f ≫ τ)

private lemma chain_comp {k : ℕ} (α : Fin (k + 1) →o Fin (m + 1))
    (f : Fin (m + 1) →o Index n) :
    chain τ (f.comp α) = α.monotone.functor ⋙ chain τ f := by
  have e : (homEquiv.{max u v} k n).symm (f.comp α) =
      compactificationBisimplex.map (SimplexCategory.mkHom α) ≫ (homEquiv m n).symm f := by
    apply (homEquiv k n).injective
    rw [Equiv.apply_symm_apply, homEquiv_comp, Equiv.apply_symm_apply]
    rfl
  unfold chain
  rw [e, Category.assoc]
  exact (restrictedCartesianNerveToNerve C E₁ E₂).naturality_apply
    (SimplexCategory.mkHom α).op _

variable {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
  (x : (compactificationBisimplex.{max u v}.obj ⦋n⦌).obj pq)
  (a : ⦋m⦌ ⟶ pq.1.unop) (b : ⦋m⦌ ⟶ pq.2.unop)

private def corners (x : (compactificationBisimplex.{u}.obj ⦋n⦌).obj pq)
    (a : ⦋m⦌ ⟶ pq.1.unop) (b : ⦋m⦌ ⟶ pq.2.unop) : Fin (m + 1) →o Index n where
  toFun i := (rectangle x).obj (a.toOrderHom i, b.toOrderHom i)
  monotone' _ _ h := ⟨x.val.down.1.toOrderHom.monotone (a.toOrderHom.monotone h),
    x.val.down.2.toOrderHom.monotone (b.toOrderHom.monotone h)⟩

private lemma corners_eq :
    (homEquiv m n).symm (corners x a b) ≫ τ =
      (cartesianNerveToRestrictedDiagonal C E₁ E₂).app (op ⦋m⦌)
        ((cartesianBiNerve C E₁ E₂).map (a.op ×ₘ b.op) (τ.app pq x)) := by
  refine NatTrans.ext (funext fun rs ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  let s := y.val.down.1 ≫ a
  let t := y.val.down.2 ≫ b
  have e : ((homEquiv m n).symm (corners x a b)).app rs y =
      (compactificationBisimplex.obj ⦋n⦌).map (s.op ×ₘ t.op) x := by
    apply objEquiv.injective
    apply Subtype.ext
    rw [objEquiv_homEquiv_symm_app_coe, objEquiv_map_coe]
    rfl
  rw [NatTrans.comp_app, types_comp_apply, e, τ.naturality_apply]
  erw [cartesianNerveToRestrictedDiagonal_app_apply, ← restrictedDiagonalMap_app_apply]
  apply Subtype.ext
  exact (cartesianNerveIsoDiagonal_restrictedDiagonalMap_app_app_coe
    ((cartesianBiNerve C E₁ E₂).map (a.op ×ₘ b.op) (τ.app pq x)) y).symm

private lemma chain_corners :
    chain τ (corners x a b) =
      a.toOrderHom.monotone.functor.prod' b.toOrderHom.monotone.functor ⋙ (τ.app pq x).val := by
  unfold chain
  rw [corners_eq]
  have e := NatTrans.congr_app
    (cartesianNerveToRestrictedDiagonal_comp_restrictedCartesianNerveToNerve C E₁ E₂) (op ⦋m⦌)
  exact (ConcreteCategory.congr_hom e
    ((cartesianBiNerve C E₁ E₂).map (a.op ×ₘ b.op) (τ.app pq x))).trans
    (cartesianNerveToNerve_app_apply _)

private lemma recover (F : Index n ⥤ C)
    (hF : ∀ {k : ℕ} (f : Fin (k + 1) →o Index n), f.monotone.functor ⋙ F = chain τ f) :
    rectangle x ⋙ F = (τ.app pq x).val := by
  have e {k : ℕ} (a : ⦋k⦌ ⟶ pq.1.unop) (b : ⦋k⦌ ⟶ pq.2.unop) :
      a.toOrderHom.monotone.functor.prod' b.toOrderHom.monotone.functor ⋙ rectangle x ⋙ F =
      a.toOrderHom.monotone.functor.prod' b.toOrderHom.monotone.functor ⋙ (τ.app pq x).val :=
    (hF (corners x a b)).trans (chain_corners τ x a b)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j g ↦ ?_)
  · exact Functor.congr_obj (e (⦋0⦌.const _ i.1) (⦋0⦌.const _ i.2)) 0
  · have he := congrArg (fun H : ComposableArrows C 1 ↦ Arrow.mk H.hom)
      (e (SimplexCategory.mkOfLe i.1 j.1 (leOfHom g.1))
        (SimplexCategory.mkOfLe i.2 j.2 (leOfHom g.2)))
    obtain ⟨_, _, hw⟩ := (Arrow.mk_eq_mk_iff _ _).mp he
    exact hw

/-- Any compatible family of rectangular grids is induced by one functor on the
entire upper triangle. -/
public theorem exists_diagram :
    ∃ F : Index n ⥤ C, ∀ ⦃pq⦄ (x : (compactificationBisimplex.obj ⦋n⦌).obj pq),
      rectangle x ⋙ F = (τ.app pq x).val := by
  obtain ⟨F, hF, _⟩ := nerve.existsUnique_orderDiagram (chain τ) (chain_comp τ)
  exact ⟨F, fun _ x ↦ recover τ x F hF⟩

end TauCeti.cartesianBiNerve

namespace TauCeti

/-- A compatible family of rectangles comes from a cartesian triangular diagram. -/
public theorem upperCartesianNerveToRestricted_app_surjective
    (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((upperCartesianNerveToRestricted C E₁ E₂).app n) := by
  intro τ
  obtain ⟨F, hF⟩ := cartesianBiNerve.exists_diagram (n := n.unop.len) τ
  have h : IsUpperCartesianGrid E₁ E₂ F := by
    intro pq x
    let y : (compactificationBisimplex.{max u v}.obj n.unop).obj pq :=
      ⟨⟨x.val.down⟩, x.property⟩
    change IsCartesianGrid E₁ E₂ (cartesianBiNerve.rectangle y ⋙ F)
    rw [hF y]
    exact (τ.app pq y).property
  refine ⟨⟨F, h⟩, NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)⟩
  exact Subtype.ext (hF x)

end TauCeti
