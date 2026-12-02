/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality

/-!
# Opposite simplex maps at the negative object of the walking adjunction

`minusSimplex` realizes the opposite augmented simplex category in the
endomorphism category at `minus`. The ordinal with `n` elements goes to `(gf)ⁿ`.
It is obtained from `plusSimplex` by exchanging the objects and reversing cells,
so the augmentation becomes the generating counit, cofaces remove a `g,f`
pair, and codegeneracies insert the generating unit between adjacent pairs.

The object map is bijective, including the empty ordinal and empty path.
The map formulas give the duals of every resolution operator and identify the
images of all opposite simplex generators. This constructs one direction
of the negative hom-category comparison; no full or faithful instance is asserted.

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
The body is exposed so the dependent boundaries of its cell formulas compute. -/
@[expose]
def minusSimplex : AugmentedSimplexCategoryᵒᵖ ⥤ (minus ⟶ minus) :=
  (plusSimplex.op ⋙ (dualHom plus plus).leftOp).copyObj
    (fun X ↦ swapPath (plusSimplex.obj X.unop))
    (fun X ↦ eqToIso (by simp [Functor.comp_obj]))

/-- The negative realization exchanges the arrows of the positive realization. -/
theorem minusSimplex_obj (X : AugmentedSimplexCategoryᵒᵖ) :
    minusSimplex.obj X = swapPath (plusSimplex.obj X.unop) := (rfl)

/-- A negative realized cell is the reversed positive realized cell. -/
theorem minusSimplex_map {X Y : AugmentedSimplexCategoryᵒᵖ} (α : X ⟶ Y) :
    minusSimplex.map α = dualCell (plusSimplex.map α.unop) := by
  simp only [minusSimplex, Functor.copyObj, Functor.comp_map, Functor.op_map,
    Functor.leftOp_map, dualHom_map]
  simp
  -- The remaining opposite wrappers and transported object types compute.
  rfl

/-- The empty opposite ordinal realizes to the empty negative endopath. -/
@[simp]
theorem minusSimplex_obj_star : minusSimplex.obj (op .star) = 𝟙 minus :=
  swapPath_id plus

/-- The ordinal with `n` elements gives `n` negative alternating pairs. -/
@[simp]
theorem minusSimplex_obj_ofCard (n : ℕ) :
    minusSimplex.obj (op (TauCeti.AugmentedSimplexCategory.ofCard n)) =
      (g ≫ f).loopPow n := by
  rw [minusSimplex_obj, plusSimplex_obj_ofCard]
  apply WalkingAdjunctionQuiver.length_injective
  refine (Prefunctor.length_mapPath swapQuiver _).trans ?_
  -- Normalize the free-path object wrappers in the two loop-power lengths.
  erw [Quiver.Path.length_loopPow, Quiver.Path.length_loopPow]
  rfl

/-- The nonempty ordinal `[n]` realizes to `n+1` negative pairs. -/
@[simp]
theorem minusSimplex_obj_of (n : ℕ) :
    minusSimplex.obj (op (.of ⦋n⦌)) = (g ≫ f).loopPow (n + 1) :=
  minusSimplex_obj_ofCard (n + 1)

/-- The negative realization preserves the same cardinality-to-path-length convention. -/
@[simp]
theorem length_minusSimplex_obj (X : AugmentedSimplexCategoryᵒᵖ) :
    (minusSimplex.obj X).length = 2 * X.unop.card := by
  rw [minusSimplex_obj]
  exact (Prefunctor.length_mapPath swapQuiver _).trans (length_plusSimplex_obj X.unop)

/-- Every negative endopath realizes a unique opposite augmented ordinal. -/
theorem minusSimplex_obj_bijective : Function.Bijective minusSimplex.obj := by
  constructor
  · intro X Y h
    apply Opposite.unop_injective
    apply plusSimplex_obj_bijective.injective
    apply WalkingAdjunctionQuiver.length_injective
    have hlen := congrArg Quiver.Path.length h
    rw [length_minusSimplex_obj, length_minusSimplex_obj] at hlen
    rw [length_plusSimplex_obj, length_plusSimplex_obj]
    exact hlen
  · intro p
    obtain ⟨X, hX⟩ := plusSimplex_obj_bijective.surjective (swapPath p)
    refine ⟨op X, ?_⟩
    apply WalkingAdjunctionQuiver.length_injective
    rw [length_minusSimplex_obj]
    exact (length_plusSimplex_obj X).symm.trans
      ((congrArg Quiver.Path.length hX).trans (Prefunctor.length_mapPath swapQuiver p))

/-- Opposite cofaces remove pairs by the duals of the positive resolution faces. -/
@[simp]
theorem minusSimplex_map_δ {n : ℕ} (i : Fin (n + 2)) :
    minusSimplex.map (X := op (.of ⦋n + 1⦌)) (Y := op (.of ⦋n⦌))
      (Quiver.Hom.op (_root_.SimplexCategory.δ i)) =
      dualCell (((plusComonad.resolutionFace (n + 1) i).app (op (𝟙 plus))).unop) := by
  rw [minusSimplex_map, Quiver.Hom.unop_op, plusSimplex_map_δ]
  rfl

/-- Opposite codegeneracies insert units by the duals of the positive resolution degeneracies. -/
@[simp]
theorem minusSimplex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    minusSimplex.map (X := op (.of ⦋n⦌)) (Y := op (.of ⦋n + 1⦌))
      (Quiver.Hom.op (_root_.SimplexCategory.σ i)) =
      dualCell (((plusComonad.resolutionDegeneracy n i).app (op (𝟙 plus))).unop) := by
  rw [minusSimplex_map, Quiver.Hom.unop_op, plusSimplex_map_σ]
  rfl

/-- The opposite augmentation removes all pairs, including the empty target path. -/
@[simp]
theorem minusSimplex_map_homTo (n : ℕ) :
    minusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋n⦌)).op =
      dualCell (((plusComonad.resolutionCounit (n + 1)).app (op (𝟙 plus))).unop) := by
  rw [minusSimplex_map, Quiver.Hom.unop_op, plusSimplex_map_homTo]
  rfl

/-- The first opposite augmentation is the generating counit, with its path transports. -/
theorem minusSimplex_map_counit :
    minusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)).op =
      eqToHom (by
        -- Normalize the named inclusion and the length-one loop power.
        erw [minusSimplex_obj_of, Quiver.Path.loopPow_succ,
          Quiver.Path.loopPow_zero, Quiver.Path.nil_comp]) ≫ counit ≫
        eqToHom (by exact (swapPath_id plus).symm) := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (heq_of_eq (minusSimplex_map _)).trans ?_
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
