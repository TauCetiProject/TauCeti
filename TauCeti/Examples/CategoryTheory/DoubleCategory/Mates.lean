/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Coherence
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Concatenation
public import TauCeti.Examples.CategoryTheory.Bicategory.Free

/-!
# Non-strict mates double isomorphism checks

This file collects worked checks of `TauCeti.Bicategory.representedMatesDoubleIso` and the
coherence results in `TauCeti.CategoryTheory.DoubleCategory.Adjunction.Coherence` without
assuming `CategoryTheory.Bicategory.Strict`.

* Singleton horizontal globular squares and their evaluation under `representedMatesDoubleIso`
  via `mateEquiv_adjunction_id`, as well as singleton vertical globular squares and conjugate
  recovery with explicit right-adjoint unitors in an arbitrary bicategory.
* Non-strict length-three horizontal associator compatibility, arbitrary formal boundary
  rebracketing via `Prefunctor.rebracketIso`, and length-three vertical associator compatibility
  in `FreeBicategory (Quiver.SingleObj Unit)`, where neither horizontal composition nor vertical
  adjunction composition is strictly associative.
* Triple horizontal pasting associativity and `2 × 2` middle-four interchange grids in the
  free loop bicategory.
* Arbitrary-path concatenation comparisons `repCompIso` (horizontally and vertically) and
  non-strict four-sided pasting reduction under taking mates in the free loop bicategory.
-/

public section

namespace TauCeti.Examples.MatesDoubleCategory

open CategoryTheory StrictDoubleCategory TauCeti.Bicategory TauCeti.Examples.FreeLoopBicategory
open CategoryTheory.Bicategory (Adj conjugateEquiv)
open scoped Bicategory

section GeneralBicategory

universe w v u

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Construct a horizontal globular square in `leftAdjointDoubleCategory B` between two
singleton arrows from an ambient 2-cell `σ : S ⟶ T`. -/
def singletonHorizontalSquare {a b : B} {S T : a ⟶ b} (σ : S ⟶ T) :
    (leftAdjointDoubleCategory B).Cell S.toPath T.toPath
      (@Quiver.Path.nil B (adjunctionQuiver B) a)
      (@Quiver.Path.nil B (adjunctionQuiver B) b) :=
  (leftAdjointDoubleCategory.horizontalCellEquiv S.toPath T.toPath).symm σ

/-- Stripping the vertical unitors from `singletonHorizontalSquare σ` recovers `σ`, using
`Quiver.Path.eval_toPath` for the singleton endpoints `S.toPath.eval = S` and
`T.toPath.eval = T`. -/
-- Not `@[simp]`: `Quiver.Path.eval_toPath` simplifies the codomain of `horizontalCellEquiv`.
theorem horizontalCellEquiv_singletonHorizontalSquare {a b : B} {S T : a ⟶ b} (σ : S ⟶ T) :
    (leftAdjointDoubleCategory.horizontalCellEquiv S.toPath T.toPath
      (singletonHorizontalSquare σ) : S ⟶ T) = σ :=
  Equiv.apply_symm_apply _ σ

/-- Evaluating a singleton horizontal globular left-adjoint square gives
`(ρ_ S).hom ≫ σ ≫ (λ_ T).inv`. -/
theorem cellEquiv_singletonHorizontalSquare {a b : B} {S T : a ⟶ b} (σ : S ⟶ T) :
    leftAdjointDoubleCategory.cellEquiv S.toPath T.toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) b)
        (singletonHorizontalSquare σ) =
      (ρ_ S).hom ≫ σ ≫ (λ_ T).inv :=
  leftAdjointDoubleCategory.cellEquiv_horizontalCellEquiv_symm S.toPath T.toPath σ

/-- Under `representedMatesDoubleIso`, a singleton horizontal globular left-adjoint square
maps to the horizontal globular right-adjoint cell `(λ_ S).hom ≫ σ ≫ (ρ_ T).inv`. -/
theorem representedMates_singletonHorizontalSquare {a b : B} {S T : a ⟶ b} (σ : S ⟶ T) :
    (representedMatesDoubleIso B).hom.map (singletonHorizontalSquare σ) =
      (λ_ S).hom ≫ σ ≫ (ρ_ T).inv := by
  rw [representedMatesDoubleIso_hom_map, singletonHorizontalSquare]
  -- `Quiver.Path.eval_toPath` identifies `S.toPath.eval = S` and `T.toPath.eval = T`.
  exact (rightAdjointDoubleCategory.mates_map_horizontalCellEquiv_symm S.toPath T.toPath σ).trans
    (rightAdjointDoubleCategory.horizontalCellEquiv_symm_apply S.toPath T.toPath σ)

/-- On an identity 2-cell and empty vertical boundaries, `representedMatesDoubleIso` sends the
horizontal globular `L`-cell of `𝟙 S` to `(λ_ S).hom ≫ (ρ_ S).inv`. -/
theorem representedMates_singletonHorizontalSquare_id {a b : B} (S : a ⟶ b) :
    (representedMatesDoubleIso B).hom.map (singletonHorizontalSquare (𝟙 S)) =
      (λ_ S).hom ≫ (ρ_ S).inv := by
  rw [representedMates_singletonHorizontalSquare, Category.id_comp]

/-- Construct a vertical globular square in `leftAdjointDoubleCategory B` between two
singleton adjunctions from a 2-cell `τ : F'.l ⟶ F.l` between their left adjoints. -/
noncomputable def singletonConjugateSquare {a b : B} (F F' : Adj.Hom a b) (τ : F'.l ⟶ F.l) :
    (leftAdjointDoubleCategory B).Cell
      (@Quiver.Path.nil B _ a) (@Quiver.Path.nil B _ b)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F') :=
  (leftAdjointDoubleCategory.verticalCellEquiv
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F')).symm τ

@[simp]
theorem verticalCellEquiv_singletonConjugateSquare {a b : B} (F F' : Adj.Hom a b) (τ : F'.l ⟶ F.l) :
    leftAdjointDoubleCategory.verticalCellEquiv
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F')
      (singletonConjugateSquare F F' τ) = τ :=
  Equiv.apply_symm_apply _ τ

/-- Under `representedMatesDoubleIso`, a singleton vertical globular left-adjoint square recovers
the conjugate of the reversed left component, flanked by the explicit right-adjoint unitors. -/
theorem representedMates_singletonConjugateSquare {a b : B} (F F' : Adj.Hom a b) (τ : F'.l ⟶ F.l) :
    (representedMatesDoubleIso B).hom.map (singletonConjugateSquare F F' τ) =
      (ρ_ F.r).hom ≫ conjugateEquiv F.adj F'.adj τ ≫ (λ_ F'.r).inv := by
  rw [representedMatesDoubleIso_hom_map]
  apply (rightAdjointDoubleCategory.verticalCellEquiv
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F')).injective
  erw [rightAdjointDoubleCategory.verticalCellEquiv_mates_map,
    verticalCellEquiv_singletonConjugateSquare, rightAdjointDoubleCategory.verticalCellEquiv_apply]
  -- Rewriting evalAdjunction_toPath would abstract the adjunction while the square
  -- still depends on its left/right adjoints; compute these dependent endpoints together.
  change conjugateEquiv F.adj F'.adj τ =
    (ρ_ F.r).inv ≫ ((ρ_ F.r).hom ≫ conjugateEquiv F.adj F'.adj τ ≫
      (λ_ F'.r).inv) ≫ (λ_ F'.r).hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- On identical singleton adjunctions and empty horizontal boundaries, `representedMatesDoubleIso`
sends the identity left component to the composite of right-adjoint unitors. -/
theorem representedMates_singletonConjugateSquare_id {a b : B} (F : Adj.Hom a b) :
    (representedMatesDoubleIso B).hom.map (singletonConjugateSquare F F (𝟙 F.l)) =
      (ρ_ F.r).hom ≫ (λ_ F.r).inv := by
  rw [representedMates_singletonConjugateSquare]
  simp only [CategoryTheory.Bicategory.conjugateEquiv_id, Category.id_comp]
  -- The identity conjugate has the original singleton adjunction endpoints.
  rfl

end GeneralBicategory

section FreeLoopChecks

/-- The free bicategory on a single object and a single endoarrow is our running non-strict test
bicategory. -/
abbrev FreeLoop := FreeBicategory (Quiver.SingleObj Unit)

/-- The identity adjunction on the unique object `point` of `FreeLoop`. -/
noncomputable def idAdj : Adj.Hom point point :=
  Adj.Hom.mk (CategoryTheory.Bicategory.Adjunction.id point)

/-- Vertical composition of adjunctions in `FreeLoop` is not strictly associative even on
identity adjunctions, so length-three vertical associators cannot degenerate to `𝟙`. -/
theorem idAdj_comp_comp_ne_comp_comp :
    ((idAdj ≫ idAdj) ≫ idAdj : (⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) ≠
      idAdj ≫ (idAdj ≫ idAdj) := by
  intro h
  have hl := congrArg Adj.Hom.l h
  rw [Adj.comp_l, Adj.comp_l, Adj.comp_l, Adj.comp_l] at hl
  cases hl

/-- In `FreeLoop`, taking mates along `representedMatesDoubleIso` maps the length-three horizontal
associator of `loop` from `L(FreeLoop)` to that of `R(FreeLoop)`. -/
theorem freeLoop_horizontalAssociator_mates :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
          (@CategoryTheory.Bicategory.associator
            (leftAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
            ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ loop loop loop).hom).cell =
      (((rightAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ loop loop loop).hom).cell :=
  rightAdjointDoubleCategory.mates_map_horizontalAssociator_hom loop loop loop

/-- The length-three horizontal associator cell in `R(FreeLoop)` evaluates to the genuine
non-strict associator `(α_ loop loop loop).hom` flanked by its unitors. -/
theorem freeLoop_horizontalAssociator_hom_eq :
    (((rightAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ loop loop loop).hom).cell =
      (λ_ ((loop ≫ loop) ≫ loop)).hom ≫
        (α_ loop loop loop).hom ≫ (ρ_ (loop ≫ loop ≫ loop)).inv :=
  rightAdjointDoubleCategory.horizontalAssociator_hom_eq loop loop loop

/-- Changing a length-three formal top boundary in `FreeLoop` via `Prefunctor.rebracketIso`
commutes with taking mates, introducing the genuine associator inverse on `loop`. -/
theorem freeLoop_changeTop_rebracket_mates
    {q : Quiver.Path point point}
    {l r : @Quiver.Path FreeLoop (adjunctionQuiver FreeLoop) point point}
    (α : (leftAdjointDoubleCategory FreeLoop).Cell
      (FreeBicategory.liftHom (Prefunctor.id FreeLoop)
        ((FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop) ≫
          FreeBicategory.Hom.of loop)).toPath q l r) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory FreeLoop).changeTop
          (leftAdjointDoubleCategory.rebracketHorizontalIso
            (B := FreeLoop) (a := FreeBicategory.of.obj point)
            (b := FreeBicategory.of.obj point)
            (f := (FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop) ≫
              FreeBicategory.Hom.of loop)
            (f' := FreeBicategory.Hom.of loop ≫
              (FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop))
            rfl) α) =
      l.evalAdjunction.r ◁
          (Prefunctor.rebracketIso (Prefunctor.id FreeLoop)
            (f := (FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop) ≫
              FreeBicategory.Hom.of loop)
            (g := FreeBicategory.Hom.of loop ≫
              (FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop))
            rfl).inv ≫
        (representedMatesDoubleIso FreeLoop).hom.map α := by
  exact rightAdjointDoubleCategory.mates_map_changeTop_rebracketHorizontalIso
    (B := FreeLoop) (a := FreeBicategory.of.obj point) (b := FreeBicategory.of.obj point)
    (f := (FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop) ≫ FreeBicategory.Hom.of loop)
    (f' := FreeBicategory.Hom.of loop ≫ (FreeBicategory.Hom.of loop ≫ FreeBicategory.Hom.of loop))
    rfl α

/-- Taking mates carries the length-three vertical associator of `idAdj` in `L(FreeLoop)` to
that of `R(FreeLoop)`. -/
theorem freeLoop_verticalAssociator_mates :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
          (@CategoryTheory.Bicategory.associator
            (leftAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
            ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ idAdj idAdj idAdj).hom).cell =
      (((rightAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ idAdj idAdj idAdj).hom).cell :=
  rightAdjointDoubleCategory.mates_map_verticalAssociator_hom idAdj idAdj idAdj

/-- The length-three vertical associator cell of `idAdj` in `R(FreeLoop)` evaluates to the
inverse ambient associator of `idAdj.r`, flanked by the vertical globular unitors. -/
theorem freeLoop_verticalAssociator_hom_eq :
    (((rightAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ idAdj idAdj idAdj).hom).cell =
      (ρ_ ((idAdj ≫ idAdj) ≫ idAdj : (⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩).r).hom ≫
        (α_ idAdj.r idAdj.r idAdj.r).inv ≫
        (λ_ (idAdj ≫ (idAdj ≫ idAdj) : (⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩).r).inv :=
  rightAdjointDoubleCategory.verticalAssociator_hom_eq idAdj idAdj idAdj

/-- Triple horizontal pasting of singleton squares on `loop` in `FreeLoop` respects path
associativity under taking mates. -/
theorem freeLoop_tripleHComp_mates
    (α β γ : (leftAdjointDoubleCategory FreeLoop).Cell
      loop.toPath loop.toPath
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)) :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).hComp
          ((leftAdjointDoubleCategory FreeLoop).hComp α β) γ).cast
            (Quiver.Path.comp_assoc _ _ _) (Quiver.Path.comp_assoc _ _ _) rfl rfl) =
      (rightAdjointDoubleCategory FreeLoop).hComp
        ((representedMatesDoubleIso FreeLoop).hom.map α)
        ((rightAdjointDoubleCategory FreeLoop).hComp
          ((representedMatesDoubleIso FreeLoop).hom.map β)
          ((representedMatesDoubleIso FreeLoop).hom.map γ)) := by
  have ha := (leftAdjointDoubleCategory FreeLoop).hComp_assoc α β γ
  have hc :
      (((leftAdjointDoubleCategory FreeLoop).hComp
        ((leftAdjointDoubleCategory FreeLoop).hComp α β) γ).cast
        (Quiver.Path.comp_assoc _ _ _) (Quiver.Path.comp_assoc _ _ _) rfl rfl) =
      (leftAdjointDoubleCategory FreeLoop).hComp α
        ((leftAdjointDoubleCategory FreeLoop).hComp β γ) :=
    eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
      ((heq_of_eq ha).trans (DoubleCategoryStruct.Cell.cast_heq ..)))
  simp only [representedMatesDoubleIso_hom_map]
  rw [hc]
  -- Semireducible matching identifies the fixed path boundaries in the functor laws.
  erw [(matesDoubleIso FreeLoop).hom.map_hComp, (matesDoubleIso FreeLoop).hom.map_hComp]
  -- Mates fixes all path boundaries, so the functor-law casts are reflexive.
  rfl

/-- A `2 × 2` middle-four interchange grid of squares on `loop` and `idAdj` commutes with taking
mates in the non-strict bicategory `FreeLoop`. -/
theorem freeLoop_grid_mates
    (α β γ δ : (leftAdjointDoubleCategory FreeLoop).Cell
      loop.toPath loop.toPath
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory FreeLoop).vComp
          ((leftAdjointDoubleCategory FreeLoop).hComp α β)
          ((leftAdjointDoubleCategory FreeLoop).hComp γ δ)) =
      (rightAdjointDoubleCategory FreeLoop).hComp
        ((rightAdjointDoubleCategory FreeLoop).vComp
          ((representedMatesDoubleIso FreeLoop).hom.map α)
          ((representedMatesDoubleIso FreeLoop).hom.map γ))
        ((rightAdjointDoubleCategory FreeLoop).vComp
          ((representedMatesDoubleIso FreeLoop).hom.map β)
          ((representedMatesDoubleIso FreeLoop).hom.map δ)) := by
  simp only [representedMatesDoubleIso_hom_map]
  rw [(leftAdjointDoubleCategory FreeLoop).interchange]
  -- Semireducible matching identifies the fixed path boundaries in the functor laws.
  erw [(matesDoubleIso FreeLoop).hom.map_hComp,
    (matesDoubleIso FreeLoop).hom.map_vComp, (matesDoubleIso FreeLoop).hom.map_vComp]
  -- Mates fixes all path boundaries, so the functor-law casts are reflexive.
  rfl

/-- Associativity of the horizontal concatenation comparison `repCompIso` holds for non-strict
composite `loop` paths in `R(FreeLoop)`. -/
theorem freeLoop_horizontalRepCompIso_assoc :
    let R := rightAdjointDoubleCategory.horizontalRepresentation FreeLoop
    let p : (rightAdjointDoubleCategory FreeLoop).HorizontalGlobular point point :=
      ⟨loop.toPath.cons loop⟩
    let q : (rightAdjointDoubleCategory FreeLoop).HorizontalGlobular point point :=
      ⟨loop.toPath⟩
    R.repCompIso ⟨p.edge.comp q.edge⟩ q ≪≫
        CategoryTheory.Bicategory.whiskerRightIso (B := R.GeneratorBicategory)
          (a := ⟨point⟩) (b := ⟨point⟩) (c := ⟨point⟩) (R.repCompIso p q) (R.rep q.edge) ≪≫
        (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ ⟨point⟩ ⟨point⟩ (R.rep p.edge) (R.rep q.edge) (R.rep q.edge)) =
      @eqToIso ((rightAdjointDoubleCategory FreeLoop).HorizontalGenerator point point) _ _ _
          (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge q.edge)) ≪≫
        R.repCompIso p ⟨q.edge.comp q.edge⟩ ≪≫
        CategoryTheory.Bicategory.whiskerLeftIso (B := R.GeneratorBicategory)
          (a := ⟨point⟩) (b := ⟨point⟩) (c := ⟨point⟩) (R.rep p.edge) (R.repCompIso q q) := by
  intro R p q
  exact R.repCompIso_assoc p q q

/-- Vertical globular evaluation sends `repCompIso` of non-strict length-two and singleton
`idAdj` paths in `R(FreeLoop)` to the reversed opposite of `Path.evalAdjunctionComp`. -/
theorem freeLoop_verticalRepCompIso_eval :
    let p : @Quiver.Path FreeLoop (adjunctionQuiver FreeLoop) point point :=
      @Quiver.Path.cons FreeLoop (adjunctionQuiver FreeLoop) _ _ _
        (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj) idAdj
    let q : @Quiver.Path FreeLoop (adjunctionQuiver FreeLoop) point point :=
      @Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj
    (rightAdjointDoubleCategory.verticalEvaluation FreeLoop point point).map
        (((rightAdjointDoubleCategory.verticalRepresentation FreeLoop).repCompIso
          ⟨p⟩ ⟨q⟩).hom.hom) =
      eqToHom (congrArg
          (Opposite.op : ((⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) → _)
          (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop
            (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _ p q))) ≫
        (Quiver.Path.evalAdjunctionComp p q).symm.op.hom ≫
        eqToHom (congrArg
          (Opposite.op : ((⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) → _)
          (congrArg₂ (· ≫ ·)
            (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop p).symm
            (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop q).symm)) :=
  rightAdjointDoubleCategory.verticalEvaluation_repCompIso_hom _ _

/-- Non-strict horizontal pasting of reduced `FreeLoop` squares commutes with taking mates via
`repCompIso` on composite horizontal boundaries. -/
theorem freeLoop_reduceCellEquiv_hComp_mates
    (α β : (leftAdjointDoubleCategory FreeLoop).Cell
      (loop.toPath.cons loop) (loop.toPath.cons loop)
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)) :
    (rightAdjointDoubleCategory FreeLoop).changeBottom
        (((rightAdjointDoubleCategory FreeLoop).singletonFunctor point point).mapIso
          ((rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
            ⟨loop.toPath.cons loop⟩ ⟨loop.toPath.cons loop⟩))
        ((rightAdjointDoubleCategory FreeLoop).changeTop
          (((rightAdjointDoubleCategory FreeLoop).singletonFunctor point point).mapIso
            ((rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
              ⟨loop.toPath.cons loop⟩ ⟨loop.toPath.cons loop⟩))
          ((rightAdjointDoubleCategory.representation FreeLoop).reduceCellEquiv
            ((loop.toPath.cons loop).comp (loop.toPath.cons loop))
            ((loop.toPath.cons loop).comp (loop.toPath.cons loop))
            (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
            (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
            ((matesDoubleIso FreeLoop).hom.map ((leftAdjointDoubleCategory FreeLoop).hComp α β)))) =
      (rightAdjointDoubleCategory.representation FreeLoop).hComp
        ((rightAdjointDoubleCategory.representation FreeLoop).reduceCellEquiv
          (loop.toPath.cons loop) (loop.toPath.cons loop)
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
          ((matesDoubleIso FreeLoop).hom.map α))
        ((rightAdjointDoubleCategory.representation FreeLoop).reduceCellEquiv
          (loop.toPath.cons loop) (loop.toPath.cons loop)
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
          ((matesDoubleIso FreeLoop).hom.map β)) := by
  have hm : (matesDoubleIso FreeLoop).hom.map ((leftAdjointDoubleCategory FreeLoop).hComp α β) =
      (rightAdjointDoubleCategory FreeLoop).hComp
        ((matesDoubleIso FreeLoop).hom.map α) ((matesDoubleIso FreeLoop).hom.map β) :=
    eq_of_heq ((heq_of_eq ((matesDoubleIso FreeLoop).hom.map_hComp α β)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..))
  erw [hm]
  exact (rightAdjointDoubleCategory.representation FreeLoop).reduceCellEquiv_hComp_repCompIso
    ((matesDoubleIso FreeLoop).hom.map α) ((matesDoubleIso FreeLoop).hom.map β)

end FreeLoopChecks

end TauCeti.Examples.MatesDoubleCategory
