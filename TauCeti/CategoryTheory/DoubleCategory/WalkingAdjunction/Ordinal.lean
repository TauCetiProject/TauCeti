/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Universal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# Walking adjunction cells as finite ordinal maps

Interpret the generating adjunction by freely adjoining a bottom vertex to a finite
ordinal, with the forgetful functor as right adjoint. Evaluating the resulting
endomorphism functors at the empty ordinal gives `plusOrdinal`, from the endomorphism
category at `plus` to the augmented simplex category. In particular, the path `(fg)ⁿ`
is sent to the ordinal with `n` elements, including the empty path and empty ordinal.

This supplies the cells-to-ordinals direction of the simplex description of the walking
adjunction. The interpretation retains the specified unit and counit, rather than only
the two generating functors.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the universal extension of the walking adjunction and Mathlib's conversion of
ordinary adjunctions to adjunctions in `Cat`, by Joël Riou.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory
open TauCeti.AugmentedSimplexCategory
open _root_.AugmentedSimplexCategory
open Simplicial

/-- The finite-ordinal interpretation of the full specified generating adjunction.
Its object map is exposed because it indexes the interpreted functors and cells. -/
@[expose]
def ordinalInterpretation : StrictPseudofunctor WalkingAdjunction Cat :=
  adjoinBotAdjunction.toCat.walkingExtension

@[simp]
theorem ordinalInterpretation_obj_plus :
    ordinalInterpretation.obj plus = Cat.of AugmentedSimplexCategory := (rfl)

@[simp]
theorem ordinalInterpretation_obj_minus :
    ordinalInterpretation.obj minus = Cat.of TauCeti.SimplexCategory.BotPreserving := (rfl)

@[simp]
theorem ordinalInterpretation_map_f :
    ordinalInterpretation.map f = adjoinBot.toCatHom :=
  adjoinBotAdjunction.toCat.walkingExtension_map_f

@[simp]
theorem ordinalInterpretation_map_g :
    ordinalInterpretation.map g = forgetBot.toCatHom :=
  adjoinBotAdjunction.toCat.walkingExtension_map_g

/-- Interpretation recovers both the unit and counit of the finite-ordinal adjunction. -/
@[simp]
theorem ordinalInterpretation_mapAdjunction_heq :
    HEq (ordinalInterpretation.mapAdjunction adjunction) adjoinBotAdjunction.toCat :=
  adjoinBotAdjunction.toCat.walkingExtension_mapAdjunction_heq

/-- Interpret an endopath as a finite ordinal by applying its functor to the empty
ordinal. The object map is exposed because it occurs in the types of interpreted maps. -/
@[expose]
def plusOrdinal : (plus ⟶ plus) ⥤ AugmentedSimplexCategory where
  obj p := (ordinalInterpretation.map p).toFunctor.obj .star
  map α := (ordinalInterpretation.map₂ α).toNatTrans.app .star
  map_id p := by
    rw [ordinalInterpretation.map₂_id]
    rfl
  map_comp α β := by
    rw [ordinalInterpretation.map₂_comp]
    rfl

/-- The object is the value of the interpreted path functor at the empty ordinal. -/
theorem plusOrdinal_obj (p : plus ⟶ plus) :
    plusOrdinal.obj p = (ordinalInterpretation.map p).toFunctor.obj .star := (rfl)

/-- Interpret a cell by evaluating the natural transformation supplied by the universal
extension, so equality of presented cells gives equality of actual monotone maps. -/
theorem plusOrdinal_map {p q : plus ⟶ plus} (α : p ⟶ q) :
    plusOrdinal.map α = (ordinalInterpretation.map₂ α).toNatTrans.app .star := (rfl)

/-- The empty path acts as the identity functor. -/
@[simp]
theorem plusOrdinal_obj_id : plusOrdinal.obj (𝟙 plus) = .star := by
  rw [plusOrdinal_obj, ordinalInterpretation.map_id]
  rfl

/-- Each pair `f,g` acts by adjoining one bottom vertex, at any starting ordinal. -/
theorem ordinalInterpretation_map_loopPow_obj (n : ℕ) (X : AugmentedSimplexCategory) :
    (ordinalInterpretation.map ((f ≫ g).loopPow n)).toFunctor.obj X =
      ((adjoinBot ⋙ forgetBot).obj)^[n] X := by
  induction n with
  | zero =>
    have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero (f ≫ g)
    rw [h0, ordinalInterpretation.map_id]
    rfl
  | succ n ih =>
    have hstep :=
      (congrArg (fun p : plus ⟶ plus ↦ (ordinalInterpretation.map p).toFunctor.obj X)
        (loopPow_comp_self (f ≫ g) n)).symm
    have hcomp := congrArg
      (fun F : ordinalInterpretation.obj plus ⟶ ordinalInterpretation.obj plus ↦
        F.toFunctor.obj X)
      (ordinalInterpretation.map_comp ((f ≫ g).loopPow n) (f ≫ g))
    have hfg := congrArg (fun F : ordinalInterpretation.obj plus ⟶ ordinalInterpretation.obj plus ↦
      F.toFunctor.obj (((adjoinBot ⋙ forgetBot).obj)^[n] X))
      (ordinalInterpretation.map_comp f g)
    have h1 := Cat.Hom.comp_obj (ordinalInterpretation.map ((f ≫ g).loopPow n))
      (ordinalInterpretation.map (f ≫ g)) X
    have h2 := Cat.Hom.comp_obj (ordinalInterpretation.map f) (ordinalInterpretation.map g)
      (((adjoinBot ⋙ forgetBot).obj)^[n] X)
    refine hstep.trans (hcomp.trans (h1.trans ?_))
    rw [ih]
    refine hfg.trans (h2.trans ?_)
    rw [ordinalInterpretation_map_f, ordinalInterpretation_map_g, Function.iterate_succ_apply']
    rfl

/-- An alternating endopath with `n` pairs becomes the ordinal with `n` elements. -/
@[simp]
theorem plusOrdinal_obj_loopPow (n : ℕ) :
    plusOrdinal.obj ((f ≫ g).loopPow n) = ofCard n := by
  rw [plusOrdinal_obj, ordinalInterpretation_map_loopPow_obj,
    iterate_adjoinBot_forgetBot_obj_star]

/-- Realizing an ordinal as a path and interpreting it back recovers the ordinal. -/
@[simp]
theorem plusOrdinal_obj_plusSimplex_obj (X : AugmentedSimplexCategory) :
    plusOrdinal.obj (plusSimplex.obj X) = X := by
  rw [← ofCard_card X, plusSimplex_obj_ofCard, plusOrdinal_obj_loopPow]

/-- Interpreting a path and realizing its ordinal recovers the original path. -/
@[simp]
theorem plusSimplex_obj_plusOrdinal_obj (p : plus ⟶ plus) :
    plusSimplex.obj (plusOrdinal.obj p) = p := by
  obtain ⟨X, rfl⟩ := plusSimplex_obj_bijective.surjective p
  rw [plusOrdinal_obj_plusSimplex_obj]

/-- Path length is determined by the size of its plus ordinal interpretation. -/
theorem length_eq_plusOrdinal_obj (p : plus ⟶ plus) :
    p.length = 2 * (plusOrdinal.obj p).card := by
  have h := congrArg Quiver.Path.length (plusSimplex_obj_plusOrdinal_obj p)
  rw [length_plusSimplex_obj] at h
  exact h.symm

/-- The cardinality of the augmented ordinal of a positive endopath is half its path length. -/
theorem plusOrdinal_obj_eq (p : plus ⟶ plus) :
    plusOrdinal.obj p = TauCeti.AugmentedSimplexCategory.ofCard (p.length / 2) := by
  have hlen : (plusOrdinal.obj p).card = p.length / 2 := by
    have h := congrArg Quiver.Path.length (plusSimplex_obj_plusOrdinal_obj p)
    rw [length_plusSimplex_obj] at h
    omega
  rw [← hlen, _root_.AugmentedSimplexCategory.ofCard_card]

/-- A positive endopath of length `2 * (k + 1)` represents the nonempty ordinal `[k]`. -/
theorem plusOrdinal_obj_eq_of_length {p : plus ⟶ plus} {k : ℕ}
    (h : p.length = 2 * (k + 1)) : plusOrdinal.obj p = inclusion.obj ⦋k⦌ := by
  rw [plusOrdinal_obj_eq, h, inclusion_obj, ← ofCard_succ]
  congr 1
  omega

/-- Every plus endopath is the alternating loop indexed by half its length. -/
@[simp]
theorem fg_loopPow_length_div_two (p : plus ⟶ plus) :
    (f ≫ g).loopPow (p.length / 2) = p := by
  conv_rhs => rw [← plusSimplex_obj_plusOrdinal_obj p, plusOrdinal_obj_eq, plusSimplex_obj_ofCard]

/-- The generating unit is the unique map from the empty ordinal to a singleton. -/
@[simp]
theorem plusOrdinal_map_unit :
    plusOrdinal.map unit = WithInitial.starInitial.to (.of ⦋0⦌) :=
  WithInitial.starInitial.hom_ext _ _

/-- Evaluating the interpreted unit gives the unit of the bottom-vertex adjunction. -/
@[simp]
theorem ordinalInterpretation_map₂_unit_app (X : AugmentedSimplexCategory) :
    (ordinalInterpretation.map₂ unit).toNatTrans.app X = adjoinBotAdjunction.unit.app X :=
  adjoinBotAdjunction.toCat_walkingExtension_map₂_unit_app X

/-- Evaluating the interpreted counit gives the counit of the bottom-vertex adjunction. -/
@[simp]
theorem ordinalInterpretation_map₂_counit_app (Y : TauCeti.SimplexCategory.BotPreserving) :
    (ordinalInterpretation.map₂ counit).toNatTrans.app Y = adjoinBotAdjunction.counit.app Y :=
  adjoinBotAdjunction.toCat_walkingExtension_map₂_counit_app Y

/-- Inserting the unit after one pair is the coface taking the old vertex to `1`. -/
-- Use explicitly: bicategory simp rules expand these pastings into coherence factors.
theorem plusOrdinal_map_whiskerLeft_unit :
    plusOrdinal.map ((f ≫ g) ◁ unit) = inclusion.map (SimplexCategory.δ 0) := by
  apply eq_of_heq
  rw [plusOrdinal_map]
  refine (ordinalInterpretation.map₂_whiskerLeft_app_heq (f ≫ g) unit .star).trans ?_
  have h1 : (f ≫ g) = (f ≫ g).loopPow 1 := by
    rw [← loopPow_comp_self (f ≫ g) 0, Quiver.Path.loopPow_zero]
    exact (Strict.id_comp (f ≫ g)).symm
  have hfg : (ordinalInterpretation.map (f ≫ g)).toFunctor.obj .star = .of ⦋0⦌ :=
    (congrArg (fun p : plus ⟶ plus ↦ (ordinalInterpretation.map p).toFunctor.obj .star) h1).trans
      ((ordinalInterpretation_map_loopPow_obj 1 .star).trans
        (iterate_adjoinBot_forgetBot_obj_star 1))
  refine (congr_arg_heq
    (fun X : AugmentedSimplexCategory ↦ (ordinalInterpretation.map₂ unit).toNatTrans.app X)
    hfg).trans ?_
  rw [ordinalInterpretation_map₂_unit_app]
  exact heq_of_eq (adjoinBotAdjunction_unit_app_of 0)

/-- Inserting the unit before one pair is the other coface, taking the old vertex to `0`. -/
theorem plusOrdinal_map_unit_whiskerRight :
    plusOrdinal.map (unit ▷ (f ≫ g)) = inclusion.map (SimplexCategory.δ 1) := by
  apply eq_of_heq
  rw [plusOrdinal_map]
  have hfg : (ordinalInterpretation.map (f ≫ g)).toFunctor = adjoinBot ⋙ forgetBot := by
    rw [ordinalInterpretation.map_comp, ordinalInterpretation_map_f, ordinalInterpretation_map_g]
    rfl
  refine (ordinalInterpretation.map₂_whiskerRight_app_heq unit (f ≫ g)
    (adjoinBot ⋙ forgetBot) hfg .star).trans ?_
  rw [ordinalInterpretation_map₂_unit_app]
  exact heq_of_eq adjoinBot_forgetBot_map_unit_app_star

/-- Removing the middle `g,f` is the degeneracy identifying the two vertices. -/
theorem plusOrdinal_map_counit :
    plusOrdinal.map ((f ◁ counit) ▷ g) = inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  ext i : 2
  have hcard : (plusOrdinal.obj ((f ≫ 𝟙 minus) ≫ g)).card = 1 := by
    rw [plusOrdinal_obj_eq_of_length (k := 0)]
    · rfl
    · simp only [length_comp, length_id, length_f, length_g]
  have hlt1 := (toOrderHom (plusOrdinal.map ((f ◁ counit) ▷ g)) i).isLt
  have hlt2 := (toOrderHom (inclusion.map (SimplexCategory.σ (0 : Fin 1))) i).isLt
  exact Fin.ext
    ((Nat.lt_one_iff.mp (lt_of_lt_of_eq hlt1 hcard)).trans (Nat.lt_one_iff.mp hlt2).symm)

/-- The two unit insertions are distinct cells of the presented walking adjunction. -/
theorem unit_whiskerRight_ne_whiskerLeft_unit :
    unit ▷ (f ≫ g) ≠ (f ≫ g) ◁ unit := by
  intro h
  have h' : inclusion.map (SimplexCategory.δ (1 : Fin 2)) =
      inclusion.map (SimplexCategory.δ (0 : Fin 2)) :=
    plusOrdinal_map_unit_whiskerRight.symm.trans
      ((congrArg plusOrdinal.map h).trans plusOrdinal_map_whiskerLeft_unit)
  rw [← adjoinBot_forgetBot_map_unit_app_star, ← adjoinBotAdjunction_unit_app_of 0] at h'
  exact adjoinBotAdjunction_unit_app_ne_map_unit h'.symm

private theorem plusOrdinal_map_toOrderHom_zero_of_eq_coface
    (α : (f ≫ g) ⟶ (f ≫ g) ≫ (f ≫ g)) (i : Fin 2)
    (h : plusOrdinal.map α = inclusion.map (SimplexCategory.δ i)) :
    toOrderHom (plusOrdinal.map α) (0 : Fin 1) = i.rev := by
  apply Fin.ext
  have hval := congrArg (fun β : (.of ⦋0⦌ : _root_.AugmentedSimplexCategory) ⟶ .of ⦋1⦌ ↦
    (toOrderHom β (0 : Fin 1)).val) h
  refine hval.trans ?_
  have hincl : (toOrderHom (inclusion.map (SimplexCategory.δ i)) (0 : Fin 1)).val =
      ((SimplexCategory.δ i).toOrderHom (0 : Fin 1)).val :=
    congrArg (fun m ↦ (m (0 : Fin 1)).val) (toOrderHom_inclusion_map (SimplexCategory.δ i))
  refine hincl.trans ?_
  refine (congrArg Fin.val (SimplexCategory.δ_apply i (0 : Fin 1))).trans ?_
  fin_cases i <;> decide

/-- Inserting the unit after one pair sends the sole vertex of `[0]` to `1`. -/
theorem plusOrdinal_map_whiskerLeft_unit_toOrderHom_apply :
    toOrderHom (plusOrdinal.map ((f ≫ g) ◁ unit)) (0 : Fin 1) = (1 : Fin 2) :=
  plusOrdinal_map_toOrderHom_zero_of_eq_coface _ 0 plusOrdinal_map_whiskerLeft_unit

/-- Inserting the unit before one pair sends the sole vertex of `[0]` to `0`. -/
theorem plusOrdinal_map_unit_whiskerRight_toOrderHom_apply :
    toOrderHom (plusOrdinal.map (unit ▷ (f ≫ g))) (0 : Fin 1) = (0 : Fin 2) :=
  plusOrdinal_map_toOrderHom_zero_of_eq_coface _ 1 plusOrdinal_map_unit_whiskerRight

/-- Every map `[0] ⟶ [1]` in the augmented simplex category is one of the two
interpreted unit insertions `(f ≫ g) ⟶ (f ≫ g) ≫ (f ≫ g)`. -/
theorem eq_map_unit_whiskerRight_or_eq_map_whiskerLeft_unit
    (α : (.of ⦋0⦌ : _root_.AugmentedSimplexCategory) ⟶ .of ⦋1⦌) :
    α = plusOrdinal.map (unit ▷ (f ≫ g)) ∨ α = plusOrdinal.map ((f ≫ g) ◁ unit) := by
  have hlt : (toOrderHom α (0 : Fin 1)).val < 2 := (toOrderHom α (0 : Fin 1)).isLt
  have hval : (toOrderHom α (0 : Fin 1)).val = 0 ∨ (toOrderHom α (0 : Fin 1)).val = 1 := by omega
  rcases hval with h | h
  · left
    refine Eq.trans (b := inclusion.map (SimplexCategory.δ (1 : Fin 2))) ?_
      plusOrdinal_map_unit_whiskerRight.symm
    apply _root_.AugmentedSimplexCategory.hom_ext
    ext i : 2
    fin_cases i
    have hincl : (toOrderHom (inclusion.map (SimplexCategory.δ (1 : Fin 2))) (0 : Fin 1)).val =
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1)).val :=
      congrArg (fun m ↦ (m (0 : Fin 1)).val)
        (toOrderHom_inclusion_map (SimplexCategory.δ (1 : Fin 2)))
    exact Fin.ext (h.trans ((hincl.trans
      ((congrArg Fin.val (SimplexCategory.δ_apply (1 : Fin 2) (0 : Fin 1))).trans
        (by decide))).symm))
  · right
    refine Eq.trans (b := inclusion.map (SimplexCategory.δ (0 : Fin 2))) ?_
      plusOrdinal_map_whiskerLeft_unit.symm
    apply _root_.AugmentedSimplexCategory.hom_ext
    ext i : 2
    fin_cases i
    have hincl : (toOrderHom (inclusion.map (SimplexCategory.δ (0 : Fin 2))) (0 : Fin 1)).val =
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1)).val :=
      congrArg (fun m ↦ (m (0 : Fin 1)).val)
        (toOrderHom_inclusion_map (SimplexCategory.δ (0 : Fin 2)))
    exact Fin.ext (h.trans ((hincl.trans
      ((congrArg Fin.val (SimplexCategory.δ_apply (0 : Fin 2) (0 : Fin 1))).trans
        (by decide))).symm))

end TauCeti.WalkingAdjunction
