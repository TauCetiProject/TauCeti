/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridNaturality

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

/-- The two coordinate chains obtained by projection of the diagonal. -/
noncomputable def axes (z : GridParameters P m) :
    Fin (m + 1) × Fin (m + 1) ⥤ P × P :=
  (OrderHom.fst.comp ((π _).comp z.x)).monotone.functor.prod
    (OrderHom.snd.comp ((π _).comp z.x)).monotone.functor

/-- Projection of an interpolated grid depends only on its diagonal chain. -/
lemma grid_projection (z : GridParameters P m) :
    z.grid ⋙ gridProjection P P = z.axes := by
  refine CategoryTheory.Functor.ext (fun a ↦ z.π_grid a.1 a.2) (fun _ _ _ ↦ ?_)
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A cartesian grid produces cartesian grids on the entire parameter space by projection. -/
noncomputable def projectedGrid (h : IsCartesianGrid E₁ E₂ F) :
    space P ⟶ cartesianNerve C E₁ E₂ where
  app _ := TypeCat.ofHom fun a ↦ ⟨a.down.axes ⋙ F, h.prod_comp
    (OrderHom.fst.comp ((π _).comp a.down.x)).monotone
    (OrderHom.snd.comp ((π _).comp a.down.x)).monotone⟩
  naturality _ _ _ := rfl

/-- At a constant family, evaluation agrees with composition. -/
lemma familyGrid_const (A : GridKart F) (z : GridParameters P m) :
    familyGrid ((Functor.const _).obj A) z.grid = z.grid ⋙ A.diagram := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  change 𝟙 _ ≫ A.diagram.map (z.grid.map f) = 𝟙 _ ≫ A.diagram.map (z.grid.map f) ≫ 𝟙 _
  rw [Category.comp_id]

/-- At the canonical choice interpolation is the projected grid, on all parameters. -/
lemma familyGrid_canonical (h : IsExact (gridProjection P P ⋙ F)) (z : GridParameters P m) :
    familyGrid ((Functor.const _).obj (GridKart.canonical h)) z.grid = z.axes ⋙ F := by
  rw [familyGrid_const, ← grid_projection, Functor.assoc]
  rfl

/-- On the canonical cartesianization the two maps agree on the entire space,
before restriction to the box. -/
theorem interpolate_canonical (h : IsCartesianGrid E₁ E₂ F) :
    lift (SSet.const (Y := nerve (GridKart F)) (nerveEquiv.symm (GridKart.canonical
      ((isExact_gridProjection_iff F).mpr fun _ _ _ _ hi hj ↦ h.isPullback hi hj))))
      (𝟙 (space P)) ≫ h.isMarkedGrid.interpolate h₁ h₂ =
      projectedGrid h ≫ cartesianNerveToCommutingGridNerve C E₁ E₂ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  exact Subtype.ext (familyGrid_canonical ((isExact_gridProjection_iff F).mpr
    fun _ _ _ _ hi hj ↦ h.isPullback hi hj) a.down)

/-- The diagonal parameters commute with simplex operators. -/
lemma diagonal_naturality (d : ⦋m⦌ ⟶ ⦋n⦌) :
    diagonal.{w} m ≫ spaceMap d.toOrderHom = SSet.stdSimplex.map d ≫ diagonal n := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  let f := a.down.toOrderHom
  have e : (diag f).map d.toOrderHom = diag (d.toOrderHom.comp f) := by
    unfold GridParameters.map
    congr 1
    exact OrderHom.ext _ _ (funext fun i ↦ Shape.map_principal
      (d.toOrderHom.prodMap d.toOrderHom) (f i, f i))
  exact congrArg ULift.up e

end TauCeti.GridParameters
