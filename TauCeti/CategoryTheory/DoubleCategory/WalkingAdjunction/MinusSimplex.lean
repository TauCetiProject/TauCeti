/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality

/-!
# Opposite simplex maps at the negative object of the walking adjunction

`minusSimplex` realizes the opposite augmented simplex category in the
endomorphism category at `minus`. The ordinal with `n` elements goes to `(gf)ⁿ`.
It is obtained from `plusSimplex` by exchanging the objects and reversing cells,
so every opposite augmentation has the empty path as target; the one-pair
case is the generating counit up to boundary transports. Cofaces remove a
`g,f` pair, and codegeneracies insert the generating unit between the `g` and
`f` of a selected pair, turning `gf` into `gfgf`.

The object map is bijective, including the empty ordinal and empty path.
The map formulas give the duals of every resolution operator and identify the
images of all opposite simplex generators. Fullness and faithfulness transfer from
the positive realization through cell reversal, so every negative cell is realized
by a unique opposite augmented simplex map, including empty ordinal boundaries.
Hence `minusSimplexIso` is an isomorphism of categories with a strict inverse on
objects and cells. Its inverse sends `(gf)ⁿ` to the opposite ordinal with `n`
elements, including the empty path and empty ordinal.

Use Mathlib's `Functor.asIsomorphism` and `Functor.strictInv`, by Fernando Chu,
to package the inverse from full faithfulness and the object bijection.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the positive simplex realization and the cell-reversal isomorphism
`homDuality`, rather than a second construction of the simplicial identities.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial

/-- Realize opposite augmented simplex maps as cells between powers of `g,f`.
The object equations supply the boundary transports for realized cells. -/
def minusSimplex : AugmentedSimplexCategoryᵒᵖ ⥤ (minus ⟶ minus) :=
  (plusSimplex.op ⋙ (dualHom plus plus).leftOp).copyObj
    (fun X ↦ swapPath (plusSimplex.obj X.unop))
    (fun X ↦ eqToIso (by simp [Functor.comp_obj]))

/-- The object-copy comparison between the reversed positive realization and `minusSimplex`. -/
def minusSimplexCopyIso : plusSimplex.op ⋙ (dualHom plus plus).leftOp ≅ minusSimplex :=
  Functor.isoCopyObj _ _ _

/-- Every cell between negative endopaths is realized by an opposite augmented simplex map. -/
instance : minusSimplex.Full :=
  Functor.Full.of_iso (F := plusSimplex.op ⋙ (dualHom plus plus).leftOp) minusSimplexCopyIso

/-- Distinct opposite simplex maps give distinct negative walking-adjunction cells. -/
instance : minusSimplex.Faithful :=
  Functor.Faithful.of_iso (F := plusSimplex.op ⋙ (dualHom plus plus).leftOp)
    minusSimplexCopyIso

/-- The negative realization exchanges the arrows of the positive realization. -/
theorem minusSimplex_obj (X : AugmentedSimplexCategoryᵒᵖ) :
    minusSimplex.obj X = swapPath (plusSimplex.obj X.unop) := (rfl)

/-- The forward comparison component is the transport along the object formula. -/
@[simp]
theorem minusSimplexCopyIso_hom_app (X : AugmentedSimplexCategoryᵒᵖ) :
    minusSimplexCopyIso.hom.app X =
      eqToHom (by simp [Functor.comp_obj, minusSimplex_obj]) := (rfl)

/-- The inverse comparison component is the reverse transport along the object formula. -/
@[simp]
theorem minusSimplexCopyIso_inv_app (X : AugmentedSimplexCategoryᵒᵖ) :
    minusSimplexCopyIso.inv.app X =
      eqToHom (by simp [Functor.comp_obj, minusSimplex_obj]) := (rfl)

/-- A negative realized cell is the reversed positive realized cell. -/
theorem minusSimplex_map {X Y : AugmentedSimplexCategoryᵒᵖ} (α : X ⟶ Y) :
    minusSimplex.map α = eqToHom (minusSimplex_obj X) ≫
      dualCell (plusSimplex.map α.unop) ≫ eqToHom (minusSimplex_obj Y).symm := by
  simp only [minusSimplex, Functor.copyObj, Functor.comp_map, Functor.op_map,
    Functor.leftOp_map, dualHom_map]
  simp only [Functor.comp_obj, Functor.op_obj, Functor.leftOp_obj, eqToIso.inv,
    Quiver.Hom.unop_op, unop_comp, eqToHom_unop, Category.assoc, eqToIso.hom,
    eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  -- Unfold only the object-copy boundary equations so their transports are identities.
  erw [eqToHom_refl, eqToHom_refl]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Cell reversal intertwines `minusSimplex` with the opposite of `plusSimplex`. -/
theorem minusSimplex_comp_dualHom :
    minusSimplex ⋙ dualHom minus minus = plusSimplex.op := by
  have hcopy : minusSimplex = plusSimplex.op ⋙ (dualHom plus plus).leftOp := by
    symm
    exact Functor.ext_of_iso minusSimplexCopyIso
      (fun X ↦ (minusSimplex_obj X).symm) (by simp)
  have hinv : (dualHom plus plus).leftOp = dualHomInverse minus minus := by
    refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun p q α ↦ ?_)
    · -- Unfold `swap minus` and `swap plus` before rewriting `dualHomInverse_obj`.
      erw [dualHomInverse_obj]
      exact (Quiver.Path.cast_rfl_rfl _).symm
    · -- Unfold `swap minus` and `swap plus` before rewriting `dualHomInverse_map`.
      erw [dualHomInverse_map]
      simp only [Functor.leftOp_map, dualHom_map, unop_comp, eqToHom_unop,
        Quiver.Hom.unop_op, Category.assoc]
      apply eq_of_heq
      simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff]
      -- Strip the remaining `dualHomInverse_map` transports and `cast` across `swap_swap`.
      erw [heq_comp_eqToHom_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      exact (cast_heq _ _).symm
  rw [hcopy, hinv]
  -- Reassociate across the `swap minus = plus` endpoint equality.
  erw [Functor.assoc, ← homDuality_inverse, ← homDuality_functor,
    (homDuality minus minus).counit_eq, Functor.comp_id]

/-- The empty opposite ordinal realizes to the empty negative endopath. -/
@[simp]
theorem minusSimplex_obj_star : minusSimplex.obj (op .star) = 𝟙 minus := by
  rw [minusSimplex_obj, plusSimplex_obj_star]
  exact swapPath_id plus

/-- The ordinal with `n` elements gives `n` negative alternating pairs. -/
@[simp]
theorem minusSimplex_obj_ofCard (n : ℕ) :
    minusSimplex.obj (op (TauCeti.AugmentedSimplexCategory.ofCard n)) =
      (g ≫ f).loopPow n := by
  rw [minusSimplex_obj, plusSimplex_obj_ofCard, swapPath_loopPow, swapPath_comp,
    swapPath_f, swapPath_g]
  -- swap_plus identifies the exchanged endpoint with minus.
  rfl

/-- The nonempty ordinal `[n]` realizes to `n+1` negative pairs. -/
@[simp]
theorem minusSimplex_obj_of (n : ℕ) :
    minusSimplex.obj (op (.of ⦋n⦌)) = (g ≫ f).loopPow (n + 1) := by
  rw [← TauCeti.AugmentedSimplexCategory.ofCard_succ]
  exact minusSimplex_obj_ofCard (n + 1)

/-- The negative realization preserves the same cardinality-to-path-length convention. -/
@[simp]
theorem length_minusSimplex_obj (X : AugmentedSimplexCategoryᵒᵖ) :
    (minusSimplex.obj X).length = 2 * X.unop.card := by
  rw [minusSimplex_obj]
  exact (length_swapPath _).trans (length_plusSimplex_obj X.unop)

/-- Every negative endopath is the realization of a unique opposite augmented ordinal. -/
theorem minusSimplex_obj_bijective : Function.Bijective minusSimplex.obj := by
  have h := (Opposite.equivToOpposite.symm.bijective).comp
    ((homDuality plus plus).objEquiv.bijective.comp
      (plusSimplex_obj_bijective.comp Opposite.equivToOpposite.symm.bijective))
  have hobj : minusSimplex.obj = fun X : AugmentedSimplexCategoryᵒᵖ ↦
      swapPath (plusSimplex.obj X.unop) := funext minusSimplex_obj
  rw [hobj]
  simp only [Function.comp_def, IsoCat.objEquiv_apply, homDuality_functor,
    dualHom_obj, Opposite.equivToOpposite_symm_coe] at h
  -- The exchanged endpoint is swap plus, which computes to minus.
  exact h

/-- Every negative endopath and every cell are uniquely represented by an opposite
augmented simplex object and map. -/
instance : minusSimplex.IsIso where
  bijective_obj := minusSimplex_obj_bijective

/-- The opposite augmented simplex category is isomorphic to the negative
endomorphism category of the walking adjunction, with strict inverse functor laws. -/
def minusSimplexIso : IsoCat AugmentedSimplexCategoryᵒᵖ (minus ⟶ minus) :=
  minusSimplex.asIsomorphism

@[simp]
theorem minusSimplexIso_functor : minusSimplexIso.functor = minusSimplex := (rfl)

/-- The inverse counts alternating pairs, so an empty negative endopath gives
an empty opposite ordinal. -/
theorem minusSimplexIso_inverse_obj (p : minus ⟶ minus) :
    minusSimplexIso.inverse.obj p =
      op (TauCeti.AugmentedSimplexCategory.ofCard (p.length / 2)) := by
  obtain ⟨X, rfl⟩ := minusSimplex_obj_bijective.surjective p
  rw [length_minusSimplex_obj, Nat.mul_div_right _ (by decide : 0 < 2),
    _root_.AugmentedSimplexCategory.ofCard_card, op_unop]
  exact minusSimplexIso.objEquiv.left_inv X

/-- The inverse of negative realization sends `n` alternating pairs to an
opposite ordinal with exactly `n` elements. -/
@[simp]
theorem minusSimplexIso_inverse_obj_loopPow (n : ℕ) :
    minusSimplexIso.inverse.obj ((g ≫ f).loopPow n) =
      op (TauCeti.AugmentedSimplexCategory.ofCard n) := by
  rw [← minusSimplex_obj_ofCard]
  exact minusSimplexIso.objEquiv.left_inv _

/-- The inverse sends the empty negative endopath to the empty opposite ordinal. -/
@[simp]
theorem minusSimplexIso_inverse_obj_id :
    minusSimplexIso.inverse.obj (𝟙 minus) = op (.star : AugmentedSimplexCategory) := by
  rw [← minusSimplex_obj_star]
  exact minusSimplexIso.objEquiv.left_inv (op (.star : AugmentedSimplexCategory))

/-- Opposite cofaces remove pairs by the duals of the positive resolution faces. -/
@[simp]
theorem minusSimplex_map_δ {n : ℕ} (i : Fin (n + 2)) :
    minusSimplex.map (X := op (.of ⦋n + 1⦌)) (Y := op (.of ⦋n⦌))
      (Quiver.Hom.op (_root_.SimplexCategory.δ i)) =
      eqToHom (minusSimplex_obj _) ≫
      dualCell (((plusComonad.resolutionFace (n + 1) i).app (op (𝟙 plus))).unop) ≫
        eqToHom (minusSimplex_obj _).symm := by
  rw [minusSimplex_map, Quiver.Hom.unop_op]
  exact congrArg (fun α ↦ eqToHom (minusSimplex_obj _) ≫ dualCell α ≫
    eqToHom (minusSimplex_obj _).symm) (plusSimplex_map_δ i)

/-- Opposite codegeneracies insert units by the duals of the positive resolution degeneracies. -/
@[simp]
theorem minusSimplex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    minusSimplex.map (X := op (.of ⦋n⦌)) (Y := op (.of ⦋n + 1⦌))
      (Quiver.Hom.op (_root_.SimplexCategory.σ i)) =
      eqToHom (minusSimplex_obj _) ≫
      dualCell (((plusComonad.resolutionDegeneracy n i).app (op (𝟙 plus))).unop) ≫
        eqToHom (minusSimplex_obj _).symm := by
  rw [minusSimplex_map, Quiver.Hom.unop_op]
  exact congrArg (fun α ↦ eqToHom (minusSimplex_obj _) ≫ dualCell α ≫
    eqToHom (minusSimplex_obj _).symm) (plusSimplex_map_σ i)

/-- The opposite augmentation removes all pairs and has the empty path as target. -/
@[simp]
theorem minusSimplex_map_homTo (n : ℕ) :
    minusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋n⦌)).op =
      eqToHom (minusSimplex_obj _) ≫
      dualCell (((plusComonad.resolutionCounit (n + 1)).app (op (𝟙 plus))).unop) ≫
        eqToHom (minusSimplex_obj _).symm := by
  rw [minusSimplex_map, Quiver.Hom.unop_op]
  exact congrArg (fun α ↦ eqToHom (minusSimplex_obj _) ≫ dualCell α ≫
    eqToHom (minusSimplex_obj _).symm) (plusSimplex_map_homTo n)

/-- The first opposite augmentation is the generating counit, with its path transports. -/
theorem minusSimplex_map_counit :
    minusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)).op =
      eqToHom (by
        -- Normalize the named inclusion and the length-one loop power.
        erw [minusSimplex_obj_of, Quiver.Path.loopPow_succ,
          Quiver.Path.loopPow_zero, Quiver.Path.nil_comp]) ≫ counit ≫
        eqToHom minusSimplex_obj_star.symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (heq_of_eq (minusSimplex_map _)).trans ?_
  refine (eqToHom_comp_heq _ _).trans ?_
  refine (comp_eqToHom_heq _ _).trans ?_
  refine (heq_of_eq (congrArg dualCell plusSimplex_map_unit)).trans ?_
  have h : (ρ_ (𝟙 plus)).inv ≫ (𝟙 plus) ◁ unit ≫
      (α_ (𝟙 plus) f g).inv = unit := by
    simp only [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc]
    -- These fixed free-path transports compute to identities. Explicit composition
    -- laws avoid rewriting their dependent endpoints under implicit transparency.
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((congrArg (unit ≫ ·) (Category.id_comp (𝟙 (f ≫ g)))).trans
        (Category.comp_id unit)))
  exact (heq_of_eq (congrArg dualCell h)).trans (heq_of_eq dualCell_unit)

end TauCeti.WalkingAdjunction
