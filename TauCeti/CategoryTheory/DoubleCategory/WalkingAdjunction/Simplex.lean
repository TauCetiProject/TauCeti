/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented

/-!
# Simplex maps as cells of the walking adjunction

The augmented simplex category acts on the powers of the generating monad
`f ≫ g` in the walking adjunction. The ordinal with `n` elements is sent to
`(fg)ⁿ`; cofaces insert the generating unit and codegeneracies apply the
generating counit between two adjacent pairs.

The construction uses the ordinary adjunction on hom-categories induced by
postcomposition. Its opposite induces a comonad, whose augmented simplicial
resolution supplies the functor. Thus the simplicial identities follow from
the specified adjunction triangles, without adding relations to the cell
presentation. This is the simplex-to-cells direction of the hom-category
comparison; no faithfulness or inverse comparison is asserted here.

Reuse `CategoryTheory.Comonad.augmentedSimplicialResolution` and Robin Carlier's
`AugmentedSimplexCategory.equivAugmentedSimplicialObject` in Mathlib.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial

/-- The comonad on the opposite endomorphism category at `plus` obtained from
the generating adjunction. Its underlying operation appends `f,g`; the body is
exposed so the dependent cell types of its operators compute. -/
@[expose]
def plusComonad : CategoryTheory.Comonad (plus ⟶ plus)ᵒᵖ :=
  (adjunction.postcomp plus).op.toComonad

/-- Appending the generating adjunction once adds one pair of arrows. -/
@[simp]
theorem plusComonad_obj (p : plus ⟶ plus) :
    (plusComonad.obj (op p)).unop = (p ≫ f) ≫ g := (rfl)

/-- The opposite comonad acts on a cell by appending the identity cells of `f,g`. -/
@[simp]
theorem plusComonad_map {p q : plus ⟶ plus} (α : p ⟶ q) :
    (plusComonad.map α.op).unop = (α ▷ f) ▷ g := (rfl)

/-- The opposite comonad counit is the unit of the postcomposition adjunction. -/
theorem plusComonad_ε_app_eq_unit (p : plus ⟶ plus) :
    (plusComonad.ε.app (op p)).unop =
      (adjunction.postcomp plus).unit.app p := (rfl)

/-- The opposite comonad comultiplication is the postcomposition counit whiskered by `g`. -/
theorem plusComonad_δ_app_eq_counit (p : plus ⟶ plus) :
    (plusComonad.δ.app (op p)).unop =
      ((adjunction.postcomp plus).counit.app (p ≫ f)) ▷ g := (rfl)

/-- Its counit is insertion of the generating adjunction unit. -/
@[simp]
theorem plusComonad_ε_app (p : plus ⟶ plus) :
    (plusComonad.ε.app (op p)).unop =
      (ρ_ p).inv ≫ p ◁ unit ≫ (α_ p f g).inv := by
  rw [plusComonad_ε_app_eq_unit,
    CategoryTheory.Bicategory.Adjunction.postcomp_unit_app, adjunction_unit]

/-- Its comultiplication removes a middle `g,f` using the generating counit. -/
@[simp]
theorem plusComonad_δ_app (p : plus ⟶ plus) :
    (plusComonad.δ.app (op p)).unop =
      ((α_ (p ≫ f) g f).hom ≫ (p ≫ f) ◁ counit ≫ (ρ_ (p ≫ f)).hom) ▷ g := by
  rw [plusComonad_δ_app_eq_counit,
    CategoryTheory.Bicategory.Adjunction.postcomp_counit_app, adjunction_counit]
  rfl

/-- Iterating the comonad at the empty path gives the alternating endopath. -/
@[simp]
theorem plusComonad_resolutionStage_obj (n : ℕ) :
    ((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop =
      (f ≫ g).loopPow n := by
  induction n with
  | zero =>
    rw [CategoryTheory.Comonad.resolutionStage_zero]
    -- Paths and objects retain the presentation wrapper.
    erw [Quiver.Path.loopPow_zero]
    rfl
  | succ n ih =>
    rw [CategoryTheory.Comonad.resolutionStage_succ]
    -- The functor iterates have opposite path object types.
    erw [Functor.comp_obj, plusComonad_obj, ih, Quiver.Path.loopPow_succ]
    exact Quiver.Path.comp_assoc _ _ _

/-- Realize an augmented simplex map as a cell between powers of `f,g`.
The empty ordinal is sent to the empty path. The body is exposed so the
dependent source and target of realized cells compute. -/
@[expose]
def plusSimplex : AugmentedSimplexCategory ⥤ (plus ⟶ plus) :=
  (_root_.AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.obj
    (plusComonad.augmentedSimplicialResolution.obj (op (𝟙 plus)))).unop

/-- The empty ordinal realizes to the empty path. -/
@[simp]
theorem plusSimplex_obj_star : plusSimplex.obj .star = 𝟙 plus := (rfl)

/-- The ordinal `[n]`, with `n+1` elements, realizes to `(fg)ⁿ⁺¹`. -/
@[simp]
theorem plusSimplex_obj_of (n : ℕ) :
    plusSimplex.obj (.of ⦋n⦌) = (f ≫ g).loopPow (n + 1) := by
  exact plusComonad_resolutionStage_obj (n + 1)

/-- The ordinal with `n` elements realizes to exactly `n` pairs. -/
@[simp]
theorem plusSimplex_obj_ofCard (n : ℕ) :
    plusSimplex.obj (TauCeti.AugmentedSimplexCategory.ofCard n) =
      (f ≫ g).loopPow n := by
  cases n with
  | zero =>
    rw [TauCeti.AugmentedSimplexCategory.ofCard_zero, plusSimplex_obj_star]
    erw [Quiver.Path.loopPow_zero]
    rfl
  | succ n => exact plusSimplex_obj_of n

/-- Nonempty cofaces realize to the iterated insertions of the generating unit. -/
@[simp]
theorem plusSimplex_map_δ {n : ℕ} (i : Fin (n + 2)) :
    plusSimplex.map (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌)
      (_root_.SimplexCategory.δ i) =
      ((plusComonad.resolutionFace (n + 1) i).app (op (𝟙 plus))).unop := by
  exact congrArg Quiver.Hom.unop
    (plusComonad.simplicialResolution_δ (op (𝟙 plus)) i)

/-- Nonempty codegeneracies realize to the iterated applications of the generating counit. -/
@[simp]
theorem plusSimplex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    plusSimplex.map (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌)
      (_root_.SimplexCategory.σ i) =
      ((plusComonad.resolutionDegeneracy n i).app (op (𝟙 plus))).unop := by
  exact congrArg Quiver.Hom.unop
    (plusComonad.simplicialResolution_σ (op (𝟙 plus)) i)

/-- The augmentation inserts the unit repeatedly, including the empty source path. -/
@[simp]
theorem plusSimplex_map_homTo (n : ℕ) :
    plusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋n⦌)) =
      ((plusComonad.resolutionCounit (n + 1)).app (op (𝟙 plus))).unop := by
  simp only [plusSimplex, Functor.unop_map, WithInitial.incl,
    _root_.AugmentedSimplexCategory.equivAugmentedSimplicialObject_inverse_obj_map,
    CategoryTheory.Comonad.augmentedSimplicialResolution_obj_hom,
    CategoryTheory.Comonad.simplicialResolutionAugmentation_app]
  rfl

/-- The first augmentation is the generating unit with the strict path
unitor and associator transports for its boundary. -/
theorem plusSimplex_map_unit :
    plusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)) =
      (ρ_ (𝟙 plus)).inv ≫ (𝟙 plus) ◁ unit ≫ (α_ (𝟙 plus) f g).inv := by
  rw [plusSimplex_map_homTo, CategoryTheory.Comonad.resolutionCounit_succ_app,
    CategoryTheory.Comonad.resolutionCounit_zero_app]
  -- Remove opposite composition before computing the adjunction component.
  erw [CategoryTheory.unop_comp, CategoryTheory.unop_id, Category.id_comp]
  exact plusComonad_ε_app (𝟙 plus)

/-- The first codegeneracy removes the middle `g,f` with the generating
counit, retaining the strict path coherence at its endpoints. -/
theorem plusSimplex_map_counit :
    plusSimplex.map (X := .of ⦋1⦌) (Y := .of ⦋0⦌)
      (_root_.SimplexCategory.σ (0 : Fin 1)) =
      ((α_ ((𝟙 plus) ≫ f) g f).hom ≫ ((𝟙 plus) ≫ f) ◁ counit ≫
        (ρ_ ((𝟙 plus) ≫ f)).hom) ▷ g := by
  rw [plusSimplex_map_σ, CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
  exact plusComonad_δ_app (𝟙 plus)

/-- The path length records exactly twice the cardinality of the ordinal. -/
@[simp]
theorem length_plusSimplex_obj (X : AugmentedSimplexCategory) :
    (plusSimplex.obj X).length = 2 * X.card := by
  have hfg : (f ≫ g).length = 2 := (rfl)
  cases X with
  | star => rw [plusSimplex_obj_star]; rfl
  | of X =>
    obtain ⟨n⟩ := X
    rw [plusSimplex_obj_of]
    erw [Quiver.Path.length_loopPow, hfg]
    simp [Nat.mul_comm]

/-- The simplex realization is bijective on objects: every endopath at `plus`
is a unique power of the generating monad. -/
theorem plusSimplex_obj_bijective : Function.Bijective plusSimplex.obj := by
  constructor
  · intro X Y h
    have hcard : X.card = Y.card := by
      have := congrArg Quiver.Path.length h
      rw [length_plusSimplex_obj, length_plusSimplex_obj] at this
      omega
    exact (_root_.AugmentedSimplexCategory.ofCard_card X).symm.trans
      ((congrArg TauCeti.AugmentedSimplexCategory.ofCard hcard).trans
        (_root_.AugmentedSimplexCategory.ofCard_card Y))
  · intro p
    refine ⟨TauCeti.AugmentedSimplexCategory.ofCard (p.length / 2), ?_⟩
    apply WalkingAdjunctionQuiver.length_injective
    rw [length_plusSimplex_obj, TauCeti.AugmentedSimplexCategory.card_ofCard]
    have h := p.walkingAdjunction_length_mod_two
    erw [ite_eq_left rfl] at h
    omega

end TauCeti.WalkingAdjunction
