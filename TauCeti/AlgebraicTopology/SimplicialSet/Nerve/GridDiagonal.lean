/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridInterpolation

/-!
# Recovering the original grid by diagonal interpolation

Putting a chain of indices on both axes and taking the principal upper sets
of the diagonal points recovers precisely the original grid, even when the
choice of cartesianization varies along the chain.
-/

@[expose] public section

open CategoryTheory Cartesianization Cartesianization.Shape Simplicial MonoidalCategory
  CartesianMonoidalCategory

universe u v w

namespace TauCeti.GridParameters

variable {P : Type} [LinearOrder P] [OrderTop P] {m n : ℕ}

/-- The diagonal parameters associated to a chain. -/
def diag (d : Fin (m + 1) →o P) : GridParameters P m :=
  ⟨d, d, ⟨fun i ↦ principal _ (d i, d i),
    fun _ _ h ↦ (principal _).monotone ⟨d.monotone h, d.monotone h⟩⟩⟩

/-- The simplex of diagonal parameters. -/
def diagonal (n : ℕ) : Δ[n] ⟶ space.{w} (Fin (n + 1)) where
  app _ := TypeCat.ofHom fun d ↦ ⟨diag d.down.toOrderHom⟩
  naturality _ _ _ := rfl

variable [OrderBot P] [Finite P]

lemma interpolate_principal (i j : P) :
    interpolate j i (principal _ (i, i)) (principal _ (j, j)) = principal _ (i, j) := by
  rcases le_total i j with h | h
  · have e : principal _ (i, j) ≤ principal _ (j, j) := (principal _).monotone ⟨h, le_rfl⟩
    simp only [interpolate, π_principal, ← principal_sup, Prod.sup_def, sup_bot_eq,
      sup_eq_right.mpr h, sup_eq_left.mpr h, sup_idem, inf_eq_left.mpr e]
  · have e : principal _ (i, j) ≤ principal _ (i, i) := (principal _).monotone ⟨le_rfl, h⟩
    simp only [interpolate, π_principal, ← principal_sup, Prod.sup_def, sup_bot_eq,
      sup_eq_right.mpr h, sup_eq_left.mpr h, sup_idem, inf_eq_right.mpr e, inf_eq_left.mpr e]

variable {C : Type u} [Category.{v} C] {F : P × P ⥤ C}

private lemma obj_principal {S : Type} [PartialOrder S] [OrderTop S]
    {D : S ⥤ C} (A : Kart D) (x : S) : A.diagram.obj (principal S x) = D.obj x :=
  Functor.congr_obj A.restrict x

private lemma principal_map {S : Type} [PartialOrder S] [OrderTop S] {D : S ⥤ C}
    {A B : Kart D} (a : A ⟶ B) {x y : S}
    (h : x ≤ y) :
    ((Kart.forget D).map a).app (principal _ x) ≫
      B.diagram.map (homOfLE ((principal _).monotone h)) =
      eqToHom (Functor.congr_obj (Kart.restrict A) x) ≫ D.map (homOfLE h) ≫
        eqToHom (Functor.congr_obj (Kart.restrict B) y).symm := by
  have he : B.diagram.map (homOfLE ((principal _).monotone h)) =
      eqToHom (Functor.congr_obj (Kart.restrict B) x) ≫ D.map (homOfLE h) ≫
        eqToHom (Functor.congr_obj (Kart.restrict B) y).symm :=
    Functor.congr_hom (Kart.restrict B) (homOfLE h)
  rw [Kart.forget_map_app, he]
  exact eqToHom_trans_assoc _ _ _

/-- Evaluating the diagonal gives a strict restriction of the original grid. -/
lemma familyGrid_diag (k : Fin (m + 1) ⥤ GridKart F) (d : Fin (m + 1) →o P) :
    familyGrid k (diag d).grid = d.monotone.functor.prod d.monotone.functor ⋙ F := by
  let Z : Fin (m + 1) × Fin (m + 1) ⥤ Shape (P × P) :=
    { obj a := principal _ (d a.1, d a.2)
      map f := homOfLE ((principal _).monotone
        ⟨d.monotone (leOfHom f.1), d.monotone (leOfHom f.2)⟩) }
  have e : (diag d).grid = Z :=
    CategoryTheory.Functor.ext (fun a ↦ interpolate_principal (d a.1) (d a.2))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [e]
  exact CategoryTheory.Functor.ext
    (fun x ↦ obj_principal (k.obj x.1) (d x.1, d x.2))
    (fun x y f ↦ principal_map (k.map f.1) (x := (d x.1, d x.2)) (y := (d y.1, d y.2))
      ⟨d.monotone (leOfHom f.1), d.monotone (leOfHom f.2)⟩)

variable {E₁ E₂ : MorphismProperty C}
    [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))

/-- On the diagonal parameters the interpolated map is constant in the
cartesianization variable and agrees with the given simplex. -/
theorem interpolate_diagonal (s : (commutingGridNerve C E₁ E₂) _⦋n⦌) :
    nerve (GridKart s.val) ◁ diagonal n ≫ s.property.interpolate h₁ h₂ =
      snd _ Δ[n] ≫ SSet.yonedaEquiv.symm s := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  apply Subtype.ext
  exact familyGrid_diag (F := s.val) a.1 a.2.down.toOrderHom

end TauCeti.GridParameters
