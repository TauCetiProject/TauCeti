/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Coherence
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.TriplePasting
public import TauCeti.Examples.CategoryTheory.Bicategory.Free

/-!
# Non-strict mates double isomorphism checks

This file collects worked checks of `TauCeti.Bicategory.representedMatesDoubleIso`, the coherence
results in `TauCeti.CategoryTheory.DoubleCategory.Adjunction.Coherence`, the boundary-reduction
and mates-preservation results in
`TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation`, and the path concatenation
evaluation results in `TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Bicategory` and
`TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Right`
without assuming `CategoryTheory.Bicategory.Strict`.

* Singleton horizontal globular squares and their evaluation under `representedMatesDoubleIso`
  via `mateEquiv_adjunction_id`, singleton vertical globular squares and conjugate
  recovery with explicit right-adjoint unitors, singleton-boundary mate reductions, arbitrary-path
  identity, pasting, middle-four interchange, and two-sided inverse round-trip checks in an
  arbitrary bicategory.
* Non-strict length-three horizontal associator compatibility, horizontal and vertical unitor
  coherence compatibility, arbitrary formal boundary rebracketing via `Prefunctor.rebracketIso`,
  and length-three vertical associator compatibility in `FreeBicategory (Quiver.SingleObj Unit)`,
  where neither horizontal composition nor vertical adjunction composition is strictly
  associative or unital.
* Triple horizontal pasting associativity, triple horizontal and vertical pasting with explicit
  concatenation comparisons, `2 × 2` middle-four interchange grids, arbitrary-path horizontal
  and vertical concatenation comparison evaluation and mates preservation, four-sided boundary
  reduction, and length-three cell round-trips under mates in the free loop bicategory.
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

-- On singleton boundaries, `representedMatesDoubleIso` reduces to `Bicategory.mateEquiv`.
example {a b c d : B} (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (α : (leftAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (representedMatesDoubleIso B).hom.map α = CategoryTheory.Bicategory.mateEquiv l.adj r.adj
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath _ _ α) :=
  rightAdjointDoubleCategory.mates_map_singletons p q l r α

-- On singleton boundaries, the inverse of `representedMatesDoubleIso` reduces to the inverse mate.
example {a b c d : B} (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (β : (rightAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (representedMatesDoubleIso B).inv.map β =
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)).symm
        ((CategoryTheory.Bicategory.mateEquiv l.adj r.adj).symm β) :=
  rightAdjointDoubleCategory.mates_inv_map_singletons p q l r β

-- `representedMatesDoubleIso` sends every horizontal identity cell (including empty vertical paths)
-- to `(ρ_ _).hom ≫ (λ_ _).inv`.
example {a b : B} (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hId l) =
      (ρ_ l.evalAdjunction.r).hom ≫ (λ_ l.evalAdjunction.r).inv := by
  rw [representedMatesDoubleIso_hom_map, rightAdjointDoubleCategory.mates_map_hId,
    rightAdjointDoubleCategory.hId]

-- On an empty vertical path, the horizontal identity cell maps to
-- `(ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv`.
example (a : B) :
    (representedMatesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).hId (@Quiver.Path.nil B (adjunctionQuiver B) a)) =
      (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv := by
  rw [representedMatesDoubleIso_hom_map, rightAdjointDoubleCategory.mates_map_hId,
    rightAdjointDoubleCategory.hId]
  -- `(@Quiver.Path.nil B (adjunctionQuiver B) a).evalAdjunction.r` is definitionally `𝟙 a`.
  rfl

-- `representedMatesDoubleIso` sends every vertical identity cell (including empty horizontal paths)
-- to `(λ_ _).hom ≫ (ρ_ _).inv`.
example {a b : B} (p : Quiver.Path a b) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vId p) =
      (λ_ p.eval).hom ≫ (ρ_ p.eval).inv := by
  rw [representedMatesDoubleIso_hom_map, rightAdjointDoubleCategory.mates_map_vId,
    rightAdjointDoubleCategory.vId]

-- On an empty horizontal path, the vertical identity cell maps to
-- `(λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv`.
example (a : B) :
    (representedMatesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vId (@Quiver.Path.nil B _ a)) =
      (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  rw [representedMatesDoubleIso_hom_map, rightAdjointDoubleCategory.mates_map_vId,
    rightAdjointDoubleCategory.vId]
  -- `(@Quiver.Path.nil B _ a).eval` is definitionally `𝟙 a`.
  rfl

-- `representedMatesDoubleIso` preserves horizontal pasting on arbitrary path boundaries.
example {a b c d e f : B} {p : Quiver.Path a b} {q : Quiver.Path b c}
    {r : Quiver.Path d e} {t : Quiver.Path e f}
    {l : @Quiver.Path B (adjunctionQuiver B) a d}
    {m : @Quiver.Path B (adjunctionQuiver B) b e}
    {n : @Quiver.Path B (adjunctionQuiver B) c f}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hComp α β) =
      (rightAdjointDoubleCategory B).hComp
        ((representedMatesDoubleIso B).hom.map α)
        ((representedMatesDoubleIso B).hom.map β) :=
  rightAdjointDoubleCategory.mates_map_hComp α β

-- `representedMatesDoubleIso` preserves vertical pasting on arbitrary path boundaries.
example {a b c d e f : B} {p : Quiver.Path a b} {q : Quiver.Path c d} {r : Quiver.Path e f}
    {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {m : @Quiver.Path B (adjunctionQuiver B) b d}
    {n : @Quiver.Path B (adjunctionQuiver B) c e}
    {t : @Quiver.Path B (adjunctionQuiver B) d f}
    (α : (leftAdjointDoubleCategory B).Cell p q l m)
    (β : (leftAdjointDoubleCategory B).Cell q r n t) :
    (representedMatesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vComp α β) =
      (rightAdjointDoubleCategory B).vComp
        ((representedMatesDoubleIso B).hom.map α)
        ((representedMatesDoubleIso B).hom.map β) :=
  rightAdjointDoubleCategory.mates_map_vComp α β

-- Taking mates commutes with middle-four interchange on any `2 × 2` grid in an arbitrary
-- bicategory.
example {a b c d e f g k i : B}
    {p : Quiver.Path a b} {q : Quiver.Path b c} {r : Quiver.Path d e}
    {t : Quiver.Path e f} {x : Quiver.Path g k} {y : Quiver.Path k i}
    {l : @Quiver.Path B (adjunctionQuiver B) a d}
    {m : @Quiver.Path B (adjunctionQuiver B) b e}
    {n : @Quiver.Path B (adjunctionQuiver B) c f}
    {l' : @Quiver.Path B (adjunctionQuiver B) d g}
    {m' : @Quiver.Path B (adjunctionQuiver B) e k}
    {n' : @Quiver.Path B (adjunctionQuiver B) f i}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n)
    (γ : (leftAdjointDoubleCategory B).Cell r x l' m')
    (δ : (leftAdjointDoubleCategory B).Cell t y m' n') :
    (representedMatesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory B).hComp α β)
          ((leftAdjointDoubleCategory B).hComp γ δ)) =
      (rightAdjointDoubleCategory B).hComp
        ((rightAdjointDoubleCategory B).vComp
          ((representedMatesDoubleIso B).hom.map α)
          ((representedMatesDoubleIso B).hom.map γ))
        ((rightAdjointDoubleCategory B).vComp
          ((representedMatesDoubleIso B).hom.map β)
          ((representedMatesDoubleIso B).hom.map δ)) :=
  rightAdjointDoubleCategory.mates_map_interchange α β γ δ

-- The inverse mates functor after the forward mates functor fixes every path cell.
example {a b c d : B} {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (representedMatesDoubleIso B).inv.map ((representedMatesDoubleIso B).hom.map α) = α :=
  rightAdjointDoubleCategory.mates_inv_map_map α

-- The forward mates functor after the inverse mates functor fixes every right-adjoint path cell.
example {a b c d : B} {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Quiver.Path B (adjunctionQuiver B) a c}
    {r : @Quiver.Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (representedMatesDoubleIso B).hom.map ((representedMatesDoubleIso B).inv.map β) = β :=
  rightAdjointDoubleCategory.mates_map_inv_map β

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

private noncomputable def homSize {a b : FreeLoop} : (a ⟶ b) → ℕ :=
  FreeBicategory.Hom.rec (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ m n ↦ m + n + 1)

private theorem homSize_comp {a b c : FreeLoop} (f : a ⟶ b) (g : b ⟶ c) :
    homSize (f ≫ g) = homSize f + homSize g + 1 := rfl

/-- Horizontal left composition with `𝟙 point` in `FreeLoop` is distinct from `loop`, so the
horizontal left unitor cannot degenerate to `𝟙`. -/
theorem loop_id_comp_ne : (𝟙 point ≫ loop : point ⟶ point) ≠ loop := fun h ↦ by
  have hs := (homSize_comp (𝟙 point) loop).symm.trans (congrArg homSize h)
  omega

/-- Horizontal right composition with `𝟙 point` in `FreeLoop` is distinct from `loop`, so the
horizontal right unitor cannot degenerate to `𝟙`. -/
theorem loop_comp_id_ne : (loop ≫ 𝟙 point : point ⟶ point) ≠ loop := fun h ↦ by
  have hs := (homSize_comp loop (𝟙 point)).symm.trans (congrArg homSize h)
  omega

/-- Taking mates carries the horizontal left unitor cell of `loop` in `L(FreeLoop)` to that of
`R(FreeLoop)`. -/
theorem freeLoop_horizontalLeftUnitor_mates :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
          (@CategoryTheory.Bicategory.leftUnitor
            (leftAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
            ⟨point⟩ ⟨point⟩ loop).hom).cell =
      (((rightAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
        (@CategoryTheory.Bicategory.leftUnitor
          (rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ loop).hom).cell :=
  rightAdjointDoubleCategory.mates_map_horizontalLeftUnitor_hom loop

/-- Taking mates carries the horizontal right unitor cell of `loop` in `L(FreeLoop)` to that of
`R(FreeLoop)`. -/
theorem freeLoop_horizontalRightUnitor_mates :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
          (@CategoryTheory.Bicategory.rightUnitor
            (leftAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
            ⟨point⟩ ⟨point⟩ loop).hom).cell =
      (((rightAdjointDoubleCategory FreeLoop).singletonFunctor point point).map
        (@CategoryTheory.Bicategory.rightUnitor
          (rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ loop).hom).cell :=
  rightAdjointDoubleCategory.mates_map_horizontalRightUnitor_hom loop

/-- Taking mates carries the vertical left unitor cell of `idAdj` in `L(FreeLoop)` to that of
`R(FreeLoop)`. -/
theorem freeLoop_verticalLeftUnitor_mates :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
          (@CategoryTheory.Bicategory.leftUnitor
            (leftAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
            ⟨point⟩ ⟨point⟩ idAdj).hom).cell =
      (((rightAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
        (@CategoryTheory.Bicategory.leftUnitor
          (rightAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ idAdj).hom).cell :=
  rightAdjointDoubleCategory.mates_map_verticalLeftUnitor_hom idAdj

/-- Taking mates carries the vertical right unitor cell of `idAdj` in `L(FreeLoop)` to that of
`R(FreeLoop)`. -/
theorem freeLoop_verticalRightUnitor_mates :
    (representedMatesDoubleIso FreeLoop).hom.map
        (((leftAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
          (@CategoryTheory.Bicategory.rightUnitor
            (leftAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
            ⟨point⟩ ⟨point⟩ idAdj).hom).cell =
      (((rightAdjointDoubleCategory FreeLoop).transpose.singletonFunctor point point).map
        (@CategoryTheory.Bicategory.rightUnitor
          (rightAdjointDoubleCategory.verticalRepresentation FreeLoop).GeneratorBicategory _
          ⟨point⟩ ⟨point⟩ idAdj).hom).cell :=
  rightAdjointDoubleCategory.mates_map_verticalRightUnitor_hom idAdj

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
  rw [hc, rightAdjointDoubleCategory.mates_map_hComp, rightAdjointDoubleCategory.mates_map_hComp]
  -- `representedMatesDoubleIso` and `matesDoubleIso` share the same boundary maps definitionally.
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
          ((representedMatesDoubleIso FreeLoop).hom.map δ)) :=
  rightAdjointDoubleCategory.mates_map_interchange α β γ δ

-- Evaluating the right-adjoint horizontal concatenation comparison of `loop.toPath` and
-- `loop.toPath.cons loop` in `FreeLoop` recovers `Path.evalComp` on the non-strict length-three
-- loop path.
example :
    (rightAdjointDoubleCategory.horizontalEvaluation FreeLoop point point).map
        ((rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
          ⟨loop.toPath⟩ ⟨loop.toPath.cons loop⟩).hom.hom =
      eqToHom (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop
          (loop.toPath.comp (loop.toPath.cons loop))) ≫
        (Quiver.Path.evalComp loop.toPath (loop.toPath.cons loop)).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop loop.toPath).symm
          (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop
            (loop.toPath.cons loop)).symm) :=
  rightAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom
    loop.toPath (loop.toPath.cons loop)

-- Evaluating the right-adjoint horizontal concatenation comparison with an empty left path
-- in `FreeLoop` recovers the empty-path `Path.evalComp` comparison.
example :
    (rightAdjointDoubleCategory.horizontalEvaluation FreeLoop point point).map
        ((rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
          ⟨@Quiver.Path.nil FreeLoop _ point⟩ ⟨loop.toPath⟩).hom.hom =
      eqToHom (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop
          ((@Quiver.Path.nil FreeLoop _ point).comp loop.toPath)) ≫
        (Quiver.Path.evalComp (@Quiver.Path.nil FreeLoop _ point) loop.toPath).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop
            (@Quiver.Path.nil FreeLoop _ point)).symm
          (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop loop.toPath).symm) :=
  rightAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom
    (@Quiver.Path.nil FreeLoop _ point) loop.toPath

-- Evaluating the right-adjoint horizontal concatenation comparison with an empty right path
-- in `FreeLoop` recovers the empty-path `Path.evalComp` comparison.
example :
    (rightAdjointDoubleCategory.horizontalEvaluation FreeLoop point point).map
        ((rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
          ⟨loop.toPath⟩ ⟨@Quiver.Path.nil FreeLoop _ point⟩).hom.hom =
      eqToHom (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop
          (loop.toPath.comp (@Quiver.Path.nil FreeLoop _ point))) ≫
        (Quiver.Path.evalComp loop.toPath (@Quiver.Path.nil FreeLoop _ point)).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop loop.toPath).symm
          (rightAdjointDoubleCategory.horizontalRepresentation_rep FreeLoop
            (@Quiver.Path.nil FreeLoop _ point)).symm) :=
  rightAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom
    loop.toPath (@Quiver.Path.nil FreeLoop _ point)

-- Singleton vertical path on `idAdj` in `FreeLoop`.
private noncomputable abbrev idAdjPath :
    @Quiver.Path FreeLoop (adjunctionQuiver FreeLoop) point point :=
  @Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj

-- Length-two vertical path `[idAdj, idAdj]` in `FreeLoop`.
private noncomputable abbrev idAdjPath₂ :
    @Quiver.Path FreeLoop (adjunctionQuiver FreeLoop) point point :=
  @Quiver.Path.cons FreeLoop (adjunctionQuiver FreeLoop) _ _ _ idAdjPath idAdj

-- Evaluating the right-adjoint vertical concatenation comparison of `[idAdj]` and
-- `[idAdj, idAdj]` in `FreeLoop` recovers the reversed opposite of `Path.evalAdjunctionComp` on
-- length-three non-strict adjunction composition.
example :
    (rightAdjointDoubleCategory.verticalEvaluation FreeLoop point point).map
        ((rightAdjointDoubleCategory.verticalRepresentation FreeLoop).repCompIso
          ⟨idAdjPath⟩ ⟨idAdjPath₂⟩).hom.hom =
      eqToHom (congrArg (Opposite.op : ((⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) → _)
          (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop
            (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _
              idAdjPath idAdjPath₂))) ≫
        (Quiver.Path.evalAdjunctionComp idAdjPath idAdjPath₂).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj FreeLoop))
            (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop idAdjPath).symm
            (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop idAdjPath₂).symm)) :=
  rightAdjointDoubleCategory.verticalEvaluation_repCompIso_hom idAdjPath idAdjPath₂

-- Evaluating the right-adjoint vertical concatenation comparison with an empty left vertical
-- path in `FreeLoop` recovers the reversed opposite of `Path.evalAdjunctionComp`.
example :
    (rightAdjointDoubleCategory.verticalEvaluation FreeLoop point point).map
        ((rightAdjointDoubleCategory.verticalRepresentation FreeLoop).repCompIso
          ⟨@Quiver.Path.nil FreeLoop (adjunctionQuiver FreeLoop) point⟩ ⟨idAdjPath⟩).hom.hom =
      eqToHom (congrArg (Opposite.op : ((⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) → _)
          (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop
            (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _
              (@Quiver.Path.nil FreeLoop (adjunctionQuiver FreeLoop) point) idAdjPath))) ≫
        (Quiver.Path.evalAdjunctionComp
          (@Quiver.Path.nil FreeLoop (adjunctionQuiver FreeLoop) point)
          idAdjPath).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨point⟩ : Adj FreeLoop) ⟶ ⟨point⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj FreeLoop))
            (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop
              (@Quiver.Path.nil FreeLoop (adjunctionQuiver FreeLoop) point)).symm
            (rightAdjointDoubleCategory.verticalRepresentation_rep FreeLoop idAdjPath).symm)) :=
  rightAdjointDoubleCategory.verticalEvaluation_repCompIso_hom
    (@Quiver.Path.nil FreeLoop (adjunctionQuiver FreeLoop) point) idAdjPath

-- Taking mates preserves the horizontal concatenation comparison on `[loop]` and `[loop, loop]`
-- in `FreeLoop`.
example :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
          ⟨loop.toPath⟩ ⟨loop.toPath.cons loop⟩).hom.hom.cell ≍
      ((rightAdjointDoubleCategory.horizontalRepresentation FreeLoop).repCompIso
        ⟨loop.toPath⟩ ⟨loop.toPath.cons loop⟩).hom.hom.cell :=
  rightAdjointDoubleCategory.mates_map_horizontalRepresentation_repCompIso_hom_heq
    loop.toPath (loop.toPath.cons loop)

-- Taking mates preserves the vertical concatenation comparison on `[idAdj]` and
-- `[idAdj, idAdj]` in `FreeLoop`.
example :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation FreeLoop).repCompIso
          ⟨idAdjPath⟩ ⟨idAdjPath₂⟩).hom.hom.cell ≍
      ((rightAdjointDoubleCategory.verticalRepresentation FreeLoop).repCompIso
        ⟨idAdjPath⟩ ⟨idAdjPath₂⟩).hom.hom.cell :=
  rightAdjointDoubleCategory.mates_map_verticalRepresentation_repCompIso_hom_heq
    idAdjPath idAdjPath₂

-- Taking mates commutes with four-sided boundary reduction `reduceCellEquiv` on length-three
-- non-strict horizontal and vertical paths in `FreeLoop`.
example
    (α : (leftAdjointDoubleCategory FreeLoop).Cell
      (loop.toPath.comp (loop.toPath.cons loop))
      (loop.toPath.comp (loop.toPath.cons loop))
      (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _ idAdjPath idAdjPath₂)
      (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _ idAdjPath idAdjPath₂)) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory.representation FreeLoop).reduceCellEquiv _ _ _ _ α) ≍
      (rightAdjointDoubleCategory.representation FreeLoop).reduceCellEquiv _ _ _ _
        ((representedMatesDoubleIso FreeLoop).hom.map α) :=
  rightAdjointDoubleCategory.mates_map_reduceCellEquiv_heq α

/-- Applying the inverse represented mates functor after the forward one fixes a cell with
length-three non-strict horizontal and vertical boundaries in `FreeLoop`. -/
theorem freeLoop_triple_inv_hom
    (α : (leftAdjointDoubleCategory FreeLoop).Cell
      (loop.toPath.comp (loop.toPath.cons loop))
      (loop.toPath.comp (loop.toPath.cons loop))
      (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _
        (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
        (@Quiver.Path.cons FreeLoop (adjunctionQuiver FreeLoop) _ _ _
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj) idAdj))
      (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _
        (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
        (@Quiver.Path.cons FreeLoop (adjunctionQuiver FreeLoop) _ _ _
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj) idAdj))) :
    (representedMatesDoubleIso FreeLoop).inv.map
        ((representedMatesDoubleIso FreeLoop).hom.map α) = α :=
  rightAdjointDoubleCategory.mates_inv_map_map α

/-- Applying the forward represented mates functor after its inverse fixes a right-adjoint cell
with length-three non-strict horizontal and vertical boundaries in `FreeLoop`. -/
theorem freeLoop_triple_hom_inv
    (β : (rightAdjointDoubleCategory FreeLoop).Cell
      (loop.toPath.comp (loop.toPath.cons loop))
      (loop.toPath.comp (loop.toPath.cons loop))
      (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _
        (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
        (@Quiver.Path.cons FreeLoop (adjunctionQuiver FreeLoop) _ _ _
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj) idAdj))
      (@Quiver.Path.comp FreeLoop (adjunctionQuiver FreeLoop) _ _ _
        (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
        (@Quiver.Path.cons FreeLoop (adjunctionQuiver FreeLoop) _ _ _
          (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj) idAdj))) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((representedMatesDoubleIso FreeLoop).inv.map β) = β :=
  rightAdjointDoubleCategory.mates_map_inv_map β

/-- Right-associated triple horizontal pasting on `[loop]` in `FreeLoop` respects the non-strict
concatenation comparison `(α_ loop loop loop)` under taking mates. -/
theorem freeLoop_tripleHComp_concatenation_mates
    (α β γ : (leftAdjointDoubleCategory FreeLoop).Cell
      loop.toPath loop.toPath
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory FreeLoop).hComp α
          ((leftAdjointDoubleCategory FreeLoop).hComp β γ)) =
      idAdj.r ◁ (α_ loop loop loop).hom ≫
        CategoryTheory.Bicategory.rightAdjointSquare.vcomp
          ((representedMatesDoubleIso FreeLoop).hom.map α)
          (CategoryTheory.Bicategory.rightAdjointSquare.vcomp
            ((representedMatesDoubleIso FreeLoop).hom.map β)
            ((representedMatesDoubleIso FreeLoop).hom.map γ)) ≫
        (α_ loop loop loop).inv ▷ idAdj.r := by
  simp only [representedMatesDoubleIso_hom_map]
  rw [rightAdjointDoubleCategory.mates_map_hComp_hComp_right]
  have he : Quiver.Path.evalComp loop.toPath (loop.toPath.cons loop) =
      α_ loop loop loop :=
    Quiver.Path.evalComp_cons_toPath_cons Quiver.Path.nil loop loop loop
  have he' : Quiver.Path.evalComp loop.toPath loop.toPath = Iso.refl (loop ≫ loop) :=
    (Quiver.Path.evalComp_toPath loop.toPath loop).trans
      (Quiver.Path.evalCons_cons Quiver.Path.nil loop loop)
  -- Normalize the two `evalComp` comparisons on `[loop]` and `[loop, loop]`.
  erw [he, he']
  let δ : idAdj.r ≫ (loop ≫ loop ≫ loop) ⟶ (loop ≫ loop ≫ loop) ≫ idAdj.r :=
    CategoryTheory.Bicategory.rightAdjointSquare.vcomp
      ((matesDoubleIso FreeLoop).hom.map α)
      (CategoryTheory.Bicategory.rightAdjointSquare.vcomp
        ((matesDoubleIso FreeLoop).hom.map β) ((matesDoubleIso FreeLoop).hom.map γ))
  -- Singleton path evaluations compute to `loop` and `idAdj`; expose these endpoints
  -- together so simplification need not transport the intervening dependent cells.
  change idAdj.r ◁ ((α_ loop loop loop).hom ≫ loop ◁ 𝟙 (loop ≫ loop)) ≫
    δ ≫ (loop ◁ 𝟙 (loop ≫ loop) ≫ (α_ loop loop loop).inv) ▷ idAdj.r =
      idAdj.r ◁ (α_ loop loop loop).hom ≫ δ ≫ (α_ loop loop loop).inv ▷ idAdj.r
  simp only [CategoryTheory.Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Right-associated triple vertical pasting on `[idAdj]` in `FreeLoop` respects the non-strict
reversed right-adjoint concatenation comparison under taking mates. -/
theorem freeLoop_tripleVComp_concatenation_mates
    (α β γ : (leftAdjointDoubleCategory FreeLoop).Cell
      loop.toPath loop.toPath
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)
      (@Quiver.Hom.toPath FreeLoop (adjunctionQuiver FreeLoop) _ _ idAdj)) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory FreeLoop).vComp α
          ((leftAdjointDoubleCategory FreeLoop).vComp β γ)) =
      (α_ idAdj.r idAdj.r idAdj.r).inv ▷ loop ≫
        CategoryTheory.Bicategory.rightAdjointSquare.hcomp
          ((representedMatesDoubleIso FreeLoop).hom.map α)
          (CategoryTheory.Bicategory.rightAdjointSquare.hcomp
            ((representedMatesDoubleIso FreeLoop).hom.map β)
            ((representedMatesDoubleIso FreeLoop).hom.map γ)) ≫
        loop ◁ (α_ idAdj.r idAdj.r idAdj.r).hom := by
  simp only [representedMatesDoubleIso_hom_map]
  rw [rightAdjointDoubleCategory.mates_map_vComp_vComp_right]
  have ha := Quiver.Path.evalAdjunctionComp_toPath_cons_toPath idAdj idAdj idAdj
  have hhom : (Adj.rIso (Quiver.Path.evalAdjunctionComp idAdjPath idAdjPath₂)).hom =
      (α_ idAdj.r idAdj.r idAdj.r).inv := by
    erw [ha]
    exact Adj.associator_inv_τr idAdj idAdj idAdj
  have hinv : (Adj.rIso (Quiver.Path.evalAdjunctionComp idAdjPath idAdjPath₂)).inv =
      (α_ idAdj.r idAdj.r idAdj.r).hom := by
    erw [ha]
    exact Adj.associator_hom_τr idAdj idAdj idAdj
  -- Rewrite the `[idAdj, idAdj]` comparison via `evalAdjunctionComp_toPath_toPath` first.
  erw [Quiver.Path.evalAdjunctionComp_toPath_toPath, hhom, hinv]
  dsimp only [Adj.rIso, Iso.refl_hom, Iso.refl_inv]
  simp only [Adj.id_τr]
  let δ : ((idAdj.r ≫ idAdj.r) ≫ idAdj.r) ≫ loop ⟶
      loop ≫ ((idAdj.r ≫ idAdj.r) ≫ idAdj.r) :=
    CategoryTheory.Bicategory.rightAdjointSquare.hcomp
      ((matesDoubleIso FreeLoop).hom.map α)
      (CategoryTheory.Bicategory.rightAdjointSquare.hcomp
        ((matesDoubleIso FreeLoop).hom.map β) ((matesDoubleIso FreeLoop).hom.map γ))
  -- Normalize singleton evaluations together: rewriting just one endpoint would require
  -- transporting the intervening dependent cells. The composite evaluates to `idAdj.r ≫ idAdj.r`.
  change ((α_ idAdj.r idAdj.r idAdj.r).inv ≫ 𝟙 (idAdj.r ≫ idAdj.r) ▷ idAdj.r) ▷ loop ≫
    δ ≫ loop ◁ (𝟙 (idAdj.r ≫ idAdj.r) ▷ idAdj.r ≫ (α_ idAdj.r idAdj.r idAdj.r).hom) =
      (α_ idAdj.r idAdj.r idAdj.r).inv ▷ loop ≫ δ ≫ loop ◁ (α_ idAdj.r idAdj.r idAdj.r).hom
  simp only [CategoryTheory.Bicategory.id_whiskerRight, Category.comp_id, Category.id_comp]

-- Taking mates sends left-associated represented triple horizontal pasting on `loop` to the
-- ambient-associator-conjugated right-associated represented triple pasting in `FreeLoop`.
example
    (α β γ : (leftAdjointDoubleCategory FreeLoop).Square loop loop idAdj idAdj) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory.representation FreeLoop).hComp
          ((leftAdjointDoubleCategory.representation FreeLoop).hComp α β) γ) =
      idAdj.r ◁ (α_ loop loop loop).hom ≫
        (rightAdjointDoubleCategory.representation FreeLoop).hComp
          ((representedMatesDoubleIso FreeLoop).hom.map α)
          ((rightAdjointDoubleCategory.representation FreeLoop).hComp
            ((representedMatesDoubleIso FreeLoop).hom.map β)
            ((representedMatesDoubleIso FreeLoop).hom.map γ)) ≫
        (α_ loop loop loop).inv ▷ idAdj.r :=
  rightAdjointDoubleCategory.mates_map_representation_hComp_assoc α β γ

-- Taking mates sends left-associated represented triple vertical pasting on `idAdj` to the
-- right-adjoint-associator-conjugated right-associated represented triple pasting in `FreeLoop`.
example
    (α β γ : (leftAdjointDoubleCategory FreeLoop).Square loop loop idAdj idAdj) :
    (representedMatesDoubleIso FreeLoop).hom.map
        ((leftAdjointDoubleCategory.representation FreeLoop).vComp
          ((leftAdjointDoubleCategory.representation FreeLoop).vComp α β) γ) =
      (α_ idAdj.r idAdj.r idAdj.r).inv ▷ loop ≫
        (rightAdjointDoubleCategory.representation FreeLoop).vComp
          ((representedMatesDoubleIso FreeLoop).hom.map α)
          ((rightAdjointDoubleCategory.representation FreeLoop).vComp
            ((representedMatesDoubleIso FreeLoop).hom.map β)
            ((representedMatesDoubleIso FreeLoop).hom.map γ)) ≫
        loop ◁ (α_ idAdj.r idAdj.r idAdj.r).hom :=
  rightAdjointDoubleCategory.mates_map_representation_vComp_assoc α β γ

end FreeLoopChecks

end TauCeti.Examples.MatesDoubleCategory
