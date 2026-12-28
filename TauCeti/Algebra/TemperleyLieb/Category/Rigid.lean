/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.Combinatorics.PlanarMatching.Rigid

/-!
# The rigid structure of the linear Temperley–Lieb category

Every object of the linear Temperley–Lieb category `TauCeti.TLCat R δ` is its own dual, so
`TLCat R δ` is a rigid monoidal `R`-linear category, for every commutative ring `R` and every loop
value `δ : R`.

The self-duality of `TLCat.of n` is the image, under the strict monoidal linearization functor
`TauCeti.TLCat.linearize R δ : TLDiagCat ⥤ TLCat R δ`, of the self-duality of `TLDiagCat.of n` in
the Temperley–Lieb diagram category. Its coevaluation is the basis morphism of `n` nested cups and
its evaluation the basis morphism of `n` nested caps (`TauCeti.TLCat.coevaluation_eq_diagBasis`,
`TauCeti.TLCat.evaluation_eq_diagBasis`). On the generating object `TLCat.of 1` they are the cup
and the cap, and closing the strand gives the loop value: `η ≫ ε = δ • 𝟙 (𝟙_ (TLCat R δ))`
(`TauCeti.TLCat.coevaluation_comp_evaluation_one`). So the generating object of `TLCat R δ` is a
self-duality with circle value `δ`, the input of the `R`-linear universal property of `TLCat R δ`.

Linearization is compatible with the rigid structures: it sends coevaluations, evaluations and
right adjoint mates in `TLDiagCat` to those in `TLCat R δ`, and it sends the self-duality of each
object of `TLDiagCat` to that of its image along the identity
(`TauCeti.TLCat.linearize_sendsSelfDuality`).

## Main definitions

* `TauCeti.TLCat.instExactPairing`: every object of `TLCat R δ` is self-dual.
* `TauCeti.TLCat.instRigidCategory`: `TLCat R δ` is rigid, with every object its own left and
  right dual.

## Main results

* `TauCeti.TLCat.coevaluation_eq_diagBasis`, `TauCeti.TLCat.evaluation_eq_diagBasis`: the
  coevaluation and evaluation of `X` are the basis morphisms of `X.as` nested cups and caps.
* `TauCeti.TLCat.coevaluation_one`, `TauCeti.TLCat.evaluation_one`: on `of 1` they are `cup` and
  `cap`.
* `TauCeti.TLCat.coevaluation_comp_evaluation_one`: the closed circle on the generating object is
  `δ` times the identity of the unit.
* `TauCeti.TLCat.whiskerLeft_cup_comp_cap_whiskerRight`,
  `TauCeti.TLCat.cup_whiskerRight_comp_whiskerLeft_cap`: the zigzag identities of the generating
  object, with the identity structural isomorphisms of `TLCat R δ` removed.
* `TauCeti.TLCat.linearize_map_coevaluation`, `TauCeti.TLCat.linearize_map_evaluation`,
  `TauCeti.TLCat.linearize_map_rightAdjointMate`: linearization preserves the rigid structure.
* `TauCeti.TLCat.linearize_mapRightDualIso`: the dual comparison isomorphism of linearization is
  the identity.
* `TauCeti.TLCat.linearize_sendsSelfDuality`: linearization sends each self-duality of
  `TLDiagCat` to the corresponding one of `TLCat R δ`.
* `TauCeti.TLCat.liftDiag_sendsSelfDuality`: the `R`-linear extension of a monoidal functor out of
  `TLDiagCat` sends the self-duality of `of n` to the same self-duality as the functor sends that
  of `TLDiagCat.of n`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- **Every object of `TLCat R δ` is self-dual**: the self-duality of `of n` is the image under
`linearize R δ` of that of `TLDiagCat.of n`, with coevaluation `n` nested cups and evaluation `n`
nested caps. The zigzag identities are the images of those in `TLDiagCat`. -/
noncomputable instance instExactPairing (X : TLCat R δ) : ExactPairing X X where
  coevaluation' := (linearize R δ).map (η_ (TLDiagCat.of X.as) (TLDiagCat.of X.as))
  evaluation' := (linearize R δ).map (ε_ (TLDiagCat.of X.as) (TLDiagCat.of X.as))
  coevaluation_evaluation' := by
    -- `linearize R δ` is strict monoidal, so it sends the zigzag identities of `TLDiagCat.of X.as`
    -- to those of its image `of X.as = X`.
    have h := congrArg (linearize R δ).map
      (ExactPairing.coevaluation_evaluation (TLDiagCat.of X.as) (TLDiagCat.of X.as))
    simp only [Functor.map_comp, linearize_map_whiskerLeft, linearize_map_whiskerRight,
      linearize_map_associator_inv, linearize_map_rightUnitor_hom,
      linearize_map_leftUnitor_inv] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg (linearize R δ).map
      (ExactPairing.evaluation_coevaluation (TLDiagCat.of X.as) (TLDiagCat.of X.as))
    simp only [Functor.map_comp, linearize_map_whiskerLeft, linearize_map_whiskerRight,
      linearize_map_associator_hom, linearize_map_leftUnitor_hom,
      linearize_map_rightUnitor_inv] at h
    exact h

/-- Linearization sends the coevaluation of an object of `TLDiagCat` to the coevaluation of its
image. -/
@[simp]
theorem linearize_map_coevaluation (X : TLDiagCat) :
    (linearize R δ).map (η_ X X) = η_ ((linearize R δ).obj X) ((linearize R δ).obj X) :=
  -- The coevaluation of `(linearize R δ).obj X = of X.as` is by definition the image of the one of
  -- `TLDiagCat.of X.as`, which is `X` up to structure eta.
  (rfl)

/-- Linearization sends the evaluation of an object of `TLDiagCat` to the evaluation of its
image. -/
@[simp]
theorem linearize_map_evaluation (X : TLDiagCat) :
    (linearize R δ).map (ε_ X X) = ε_ ((linearize R δ).obj X) ((linearize R δ).obj X) :=
  -- The evaluation of `(linearize R δ).obj X = of X.as` is by definition the image of the one of
  -- `TLDiagCat.of X.as`, which is `X` up to structure eta.
  (rfl)

/-- **The coevaluation of `X` is `X.as` nested cups**: the basis morphism of the matching joining
the top points `i` and `2 * X.as - 1 - i`. -/
theorem coevaluation_eq_diagBasis (X : TLCat R δ) :
    η_ X X = diagBasis (of 0) (X ⊗ X)
      (PlanarMatching.cast (Nat.zero_add _).symm (PlanarMatching.nested X.as)) := by
  rw [← of_as X, ← linearize_obj_of, ← linearize_map_coevaluation, linearize_map,
    TLDiagCat.diagram_coevaluation, pow_zero, one_smul]
  -- What remains is the projection of the matching from the anonymous diagram, with the objects
  -- `of (𝟙_ TLDiagCat).as = of 0` and `(linearize R δ).obj (TLDiagCat.of X.as) = of X.as`.
  rfl

/-- **The evaluation of `X` is `X.as` nested caps**: the basis morphism of the matching joining
the bottom points `i` and `2 * X.as - 1 - i`. -/
theorem evaluation_eq_diagBasis (X : TLCat R δ) :
    ε_ X X = diagBasis (X ⊗ X) (of 0)
      (PlanarMatching.cast (Nat.add_zero _).symm (PlanarMatching.nested X.as)) := by
  rw [← of_as X, ← linearize_obj_of, ← linearize_map_evaluation, linearize_map,
    TLDiagCat.diagram_evaluation, pow_zero, one_smul]
  -- What remains is the projection of the matching from the anonymous diagram, with the objects
  -- `of (𝟙_ TLDiagCat).as = of 0` and `(linearize R δ).obj (TLDiagCat.of X.as) = of X.as`.
  rfl

/-- The coevaluation of the generating object `of 1` is the cup. -/
@[simp]
theorem coevaluation_one : η_ (of 1 : TLCat R δ) (of 1) = cup := by
  refine (linearize_map_coevaluation (TLDiagCat.of 1)).symm.trans ?_
  rw [TLDiagCat.coevaluation_one, linearize_map_cup]

/-- The evaluation of the generating object `of 1` is the cap. -/
@[simp]
theorem evaluation_one : ε_ (of 1 : TLCat R δ) (of 1) = cap := by
  refine (linearize_map_evaluation (TLDiagCat.of 1)).symm.trans ?_
  rw [TLDiagCat.evaluation_one, linearize_map_cap]

/-- **The circle value of the generating self-duality**: closing the strand of `of 1` is `δ` times
the identity of the monoidal unit. -/
@[reassoc]
theorem coevaluation_comp_evaluation_one :
    η_ (of 1 : TLCat R δ) (of 1) ≫ ε_ (of 1) (of 1) = δ • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [coevaluation_one, evaluation_one, cup_comp_cap]
  -- The monoidal unit of `TLCat R δ` is `of 0` by definition.
  rfl

/-- **The first zigzag identity for one strand**: a cup on the right of a strand followed by a cap
on the left is a straight strand. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_cup_comp_cap_whiskerRight :
    (of 1 : TLCat R δ) ◁ cup ≫ cap ▷ of 1 = 𝟙 (of 1) := by
  -- Normalizing the objects makes the structural isomorphisms transports along `rfl`.
  simpa only [associator_inv, rightUnitor_hom, leftUnitor_inv, coevaluation_one, evaluation_one,
    tensorObj_of, tensorUnit_eq, Nat.add_zero, Nat.zero_add, eqToHom_refl, Category.id_comp,
    Category.comp_id] using ExactPairing.coevaluation_evaluation (of 1 : TLCat R δ) (of 1)

/-- **The second zigzag identity for one strand**: a cup on the left of a strand followed by a cap
on the right is a straight strand. -/
@[reassoc (attr := simp)]
theorem cup_whiskerRight_comp_whiskerLeft_cap :
    cup ▷ (of 1 : TLCat R δ) ≫ of 1 ◁ cap = 𝟙 (of 1) := by
  -- Normalizing the objects makes the structural isomorphisms transports along `rfl`.
  simpa only [associator_hom, rightUnitor_inv, leftUnitor_hom, coevaluation_one, evaluation_one,
    tensorObj_of, tensorUnit_eq, Nat.add_zero, Nat.zero_add, eqToHom_refl, Category.id_comp,
    Category.comp_id] using ExactPairing.evaluation_coevaluation (of 1 : TLCat R δ) (of 1)

/-- **The linear Temperley–Lieb category is rigid**: every object is its own left and right
dual. -/
noncomputable instance instRigidCategory : RigidCategory (TLCat R δ) where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

/-- Every object is its own right dual. -/
@[simp]
theorem rightDual_eq (X : TLCat R δ) : Xᘁ = X := (rfl)

/-- Every object is its own left dual. -/
@[simp]
theorem leftDual_eq (X : TLCat R δ) : (ᘁX : TLCat R δ) = X := (rfl)

/-- The dual comparison for linearization is the identity: both right duals of
`(linearize R δ).obj X` are given by the same exact pairing. -/
theorem linearize_mapRightDualIso (X : TLDiagCat) :
    (linearize R δ).mapRightDualIso X = Iso.refl _ := by
  refine Iso.ext (ExactPairing.rightHom_ext (X := (linearize R δ).obj X)
    (Y := ((linearize R δ).obj X)ᘁ)
    ((Functor.mapRightDualIso_hom_whiskerRight_evaluation X).trans ?_))
  simp only [linearize_μ, linearize_η, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  -- `simp` cannot apply `Category.comp_id`: the composite passes through
  -- `(linearize R δ).obj (𝟙_ TLDiagCat)`, while the identity is that of `𝟙_ (TLCat R δ)`. These
  -- objects agree only after unfolding `linearize` on objects, which `exact` does.
  exact (Category.comp_id _).trans (linearize_map_evaluation X)

/-- The forward dual comparison for linearization is the identity. -/
@[simp]
theorem linearize_mapRightDualIso_hom (X : TLDiagCat) :
    ((linearize R δ).mapRightDualIso X).hom = 𝟙 ((linearize R δ).obj Xᘁ) := by
  rw [linearize_mapRightDualIso, Iso.refl_hom]

/-- The inverse dual comparison for linearization is the identity. -/
@[simp]
theorem linearize_mapRightDualIso_inv (X : TLDiagCat) :
    ((linearize R δ).mapRightDualIso X).inv = 𝟙 ((linearize R δ).obj X)ᘁ :=
  -- `Iso.refl_inv` gives the identity of the image of the dual, which is the dual of the image
  -- up to unfolding the rigid structure of `TLCat R δ`.
  congrArg Iso.inv (linearize_mapRightDualIso X)

/-- Linearization sends the right adjoint mate of a morphism of `TLDiagCat` to the right adjoint
mate of its image. -/
@[simp]
theorem linearize_map_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) :
    (linearize R δ).map (fᘁ) = ((linearize R δ).map f)ᘁ := by
  simpa only [linearize_mapRightDualIso_hom, linearize_mapRightDualIso_inv, Category.comp_id,
    Category.id_comp] using Functor.mapRightDualIso_hom_naturality (F := linearize R δ) f

/-- **Linearization sends self-dualities to self-dualities**: it sends the self-duality of an
object `X` of `TLDiagCat` to the self-duality of its image, along the identity. -/
theorem linearize_sendsSelfDuality (X : TLDiagCat) :
    SendsSelfDuality (linearize R δ) ((linearize R δ).obj X) (Iso.refl _) where
  coevaluation := by
    simp only [linearize_ε, linearize_μ, linearize_map_coevaluation, Iso.refl_inv,
      id_tensorHom_id, Category.id_comp, Category.comp_id]
  evaluation := by
    simp only [linearize_η, linearize_μ, linearize_map_evaluation, Iso.refl_inv,
      id_tensorHom_id, Category.id_comp]
    -- As in `linearize_mapRightDualIso`, `simp` cannot apply `Category.comp_id`: the composite
    -- passes through `(linearize R δ).obj (𝟙_ TLDiagCat)`, while the identity is that of
    -- `𝟙_ (TLCat R δ)`. These agree only after unfolding `linearize` on objects.
    exact Category.comp_id _

/-- **Linear extension preserves sending self-dualities**: the `R`-linear extension
`liftDiag F hF` of a monoidal functor `F` out of `TLDiagCat` sends the self-duality of `of n` to
the self-duality of `W`, if `F` sends the self-duality of `TLDiagCat.of n` to it. -/
theorem liftDiag_sendsSelfDuality {D : Type*} [Category D] [Preadditive D]
    [CategoryTheory.Linear R D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear R D]
    (F : TLDiagCat ⥤ D) [F.Monoidal]
    (hF : ∀ {n m : ℕ} (x : PlanarMatching (n + m)) (c : ℕ),
      F.map (TLDiagCat.Hom.mk ⟨x, c + 1⟩ : .of n ⟶ .of m) =
        δ • F.map (TLDiagCat.Hom.mk ⟨x, c⟩ : .of n ⟶ .of m))
    {n : ℕ} {W : D} [ExactPairing W W] {e : F.obj (TLDiagCat.of n) ≅ W}
    (he : SendsSelfDuality F W e) :
    SendsSelfDuality (g := (of n : TLCat R δ)) (liftDiag F hF) W e where
  coevaluation := by
    -- The coevaluation of `of n` is by definition the image of that of `TLDiagCat.of n` under
    -- linearization.
    have h : (liftDiag F hF).map (η_ (of n : TLCat R δ) (of n)) =
        F.map (η_ (TLDiagCat.of n) (TLDiagCat.of n)) :=
      liftDiag_map_linearize_map F hF _
    rw [liftDiag_ε, liftDiag_μ, h]
    -- The objects `(liftDiag F hF).obj (of n)` and `(liftDiag F hF).obj (of n ⊗ of n)` are by
    -- definition `F.obj (TLDiagCat.of n)` and `F.obj (TLDiagCat.of n ⊗ TLDiagCat.of n)`, so the
    -- goal is the corresponding field of `he` up to unfolding `liftDiag` on objects.
    exact he.coevaluation
  evaluation := by
    -- The evaluation of `of n` is likewise the image of that of `TLDiagCat.of n`.
    have h : (liftDiag F hF).map (ε_ (of n : TLCat R δ) (of n)) =
        F.map (ε_ (TLDiagCat.of n) (TLDiagCat.of n)) :=
      liftDiag_map_linearize_map F hF _
    rw [liftDiag_μ, h]
    -- As for the coevaluation, the goal is `he.evaluation` up to unfolding `liftDiag` on objects.
    exact he.evaluation

end TLCat

end TauCeti
