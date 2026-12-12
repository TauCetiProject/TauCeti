/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Full
public import TauCeti.AlgebraicTopology.SimplexCategory.Rigidity
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import TauCeti.CategoryTheory.EqToHom

/-!
# The positive hom-category of the walking adjunction

The realization `plusSimplex` is an isomorphism from the augmented simplex category
to the endomorphism category at `plus`. Faithfulness follows by distinguishing the
two cofaces of the interval: they realize to the two distinct insertions of the
generating unit. Fullness and bijectivity on objects then give a strict inverse.

The ordinal with `n` elements corresponds to `(fg)ⁿ`, including the empty ordinal
and the empty path. The inverse uses the unique preimage of each presented cell,
so both round trips are equalities of functors. It agrees with the concrete ordinal
interpretation `plusOrdinal` on both objects and cells: realizing and interpreting
back fixes the two interval vertices, which determine an object-preserving simplex
endofunctor.

Use Mathlib's `Functor.asIsomorphism` and `Functor.strictInv`, by Fernando Chu,
to package the strict inverse from fullness, faithfulness and the object bijection.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial

private theorem plusSimplex_map_δ_zero_heq :
    plusSimplex.map (X := .of ⦋0⦌) (Y := .of ⦋1⦌)
      (SimplexCategory.δ (0 : Fin 2)) ≍ (f ≫ g) ◁ unit := by
  rw [plusSimplex_map_δ]
  refine (resolutionFace_heq_unit 1 0).trans ?_
  -- Basic.lean defines the identity 1-cell as Path.nil and composition as Path.comp.
  -- State the zero power with that identity to preserve the bicategory instance in rewrites.
  have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero _
  rw [h0, Quiver.Path.loopPow_one]
  simp only [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

private theorem plusSimplex_map_δ_one_heq :
    plusSimplex.map (X := .of ⦋0⦌) (Y := .of ⦋1⦌)
      (SimplexCategory.δ (1 : Fin 2)) ≍ unit ▷ (f ≫ g) := by
  rw [plusSimplex_map_δ]
  refine (resolutionFace_heq_unit 0 1).trans ?_
  -- As above, Path.nil is the identity 1-cell by the CategoryStruct definition.
  have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero _
  rw [h0, Quiver.Path.loopPow_one, id_whiskerLeft]
  simp only [comp_whiskerRight, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Distinct augmented simplex maps give distinct presented cells of the walking
adjunction, including maps with empty source. -/
instance : plusSimplex.Faithful := by
  apply (Functor.faithful_iff_map_augmented_δ_zero_ne_map_augmented_δ_one _).2
  intro h
  exact unit_whiskerRight_ne_whiskerLeft_unit
    (eq_of_heq (plusSimplex_map_δ_one_heq.symm.trans
      ((heq_of_eq h.symm).trans plusSimplex_map_δ_zero_heq)))

/-- Every positive endopath and every cell are uniquely represented by an augmented
simplex object and map. -/
instance : plusSimplex.IsIso where
  bijective_obj := plusSimplex_obj_bijective

/-- The empty positive endopath is initial in its hom-category. -/
def isInitialIdPlus : Limits.IsInitial (𝟙 plus : plus ⟶ plus) :=
  (WithInitial.starInitial.isInitialObj plusSimplex .star).ofIso
    (eqToIso plusSimplex_obj_star)

/-- The augmented simplex category is isomorphic to the positive endomorphism
category of the walking adjunction, with strict inverse functor laws. -/
def plusSimplexIso : IsoCat AugmentedSimplexCategory (plus ⟶ plus) :=
  plusSimplex.asIsomorphism

@[simp]
theorem plusSimplexIso_functor : plusSimplexIso.functor = plusSimplex := (rfl)

/-- Interpreting a realized augmented simplex map recovers that map, as an equality
of functors including the empty ordinal. -/
@[simp]
theorem plusSimplex_comp_plusOrdinal :
    plusSimplex ⋙ plusOrdinal = 𝟭 AugmentedSimplexCategory := by
  apply Functor.eq_id_of_obj_eq_of_map_augmented_δ _ plusOrdinal_obj_plusSimplex_obj
  all_goals
    apply eq_of_heq
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  · exact HEq.trans (heq_of_eq (congrArg plusOrdinal.map
      (eq_of_heq plusSimplex_map_δ_zero_heq))) (heq_of_eq plusOrdinal_map_whiskerLeft_unit)
  · exact HEq.trans (heq_of_eq (congrArg plusOrdinal.map
      (eq_of_heq plusSimplex_map_δ_one_heq))) (heq_of_eq plusOrdinal_map_unit_whiskerRight)

/-- The strict inverse of positive realization is the concrete ordinal interpretation,
including its action on arbitrary presented cells. -/
@[simp]
theorem plusSimplexIso_inverse_eq_plusOrdinal :
    plusSimplexIso.inverse = plusOrdinal := by
  apply plusSimplexIso.functor_comp_injective
  rw [← plusSimplexIso.unit_eq]
  exact plusSimplex_comp_plusOrdinal.symm

/-- Realization after concrete ordinal interpretation fixes every positive path
and every cell, as an equality of functors. -/
@[simp]
theorem plusOrdinal_comp_plusSimplex :
    plusOrdinal ⋙ plusSimplex = 𝟭 (plus ⟶ plus) := by
  rw [← plusSimplexIso_inverse_eq_plusOrdinal, ← plusSimplexIso_functor]
  exact plusSimplexIso.counit_eq

/-- Concrete ordinal interpretation is an isomorphism of categories, so it is full
and faithful as well as bijective on positive endopaths. -/
instance : plusOrdinal.IsIso := by
  rw [← plusSimplexIso_inverse_eq_plusOrdinal]
  exact plusSimplexIso.symm.isIso_functor

/-- The source boundary of a doubly whiskered unit under `plusOrdinal`. -/
theorem plusOrdinal_obj_unit_whiskered_src {a b k : ℕ} (h : a + b = k + 1) :
    plusOrdinal.obj (((f ≫ g).loopPow a ≫ 𝟙 plus) ≫ (f ≫ g).loopPow b) =
      _root_.AugmentedSimplexCategory.inclusion.obj ⦋k⦌ := by
  apply plusOrdinal_obj_eq_of_length
  simp only [length_comp, length_id, length_fg_loopPow]
  omega

/-- The target boundary of a doubly whiskered unit under `plusOrdinal`. -/
theorem plusOrdinal_obj_unit_whiskered_tgt {a b k : ℕ} (h : a + b = k + 1) :
    plusOrdinal.obj (((f ≫ g).loopPow a ≫ (f ≫ g)) ≫ (f ≫ g).loopPow b) =
      _root_.AugmentedSimplexCategory.inclusion.obj ⦋k + 1⦌ := by
  apply plusOrdinal_obj_eq_of_length
  simp only [length_comp, length_f, length_g, length_fg_loopPow]
  omega

/-- The source boundary of a doubly whiskered counit under `plusOrdinal`. -/
theorem plusOrdinal_obj_counit_whiskered_src (a b : ℕ) :
    plusOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ (g ≫ f)) ≫ (g ≫ (f ≫ g).loopPow b)) =
      _root_.AugmentedSimplexCategory.inclusion.obj ⦋a + b + 1⦌ := by
  apply plusOrdinal_obj_eq_of_length
  simp only [length_comp, length_f, length_g, length_fg_loopPow]
  omega

/-- The target boundary of a doubly whiskered counit under `plusOrdinal`. -/
theorem plusOrdinal_obj_counit_whiskered_tgt (a b : ℕ) :
    plusOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ 𝟙 minus) ≫ (g ≫ (f ≫ g).loopPow b)) =
      _root_.AugmentedSimplexCategory.inclusion.obj ⦋a + b⦌ := by
  apply plusOrdinal_obj_eq_of_length
  simp only [length_comp, length_id, length_f, length_g, length_fg_loopPow]
  omega

/-- Any doubly whiskered generating unit acts under `plusOrdinal` as the corresponding
coface map in `AugmentedSimplexCategory`, provided the total loop count is positive. -/
theorem plusOrdinal_map_unit_whiskered {n m k : ℕ} (h : n + m = k + 1) :
    plusOrdinal.map (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) ≍
      _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (n := k) ⟨m, by omega⟩) := by
  have hres : ((plusComonad.resolutionFace (k + 1) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop :=
    TauCeti.unop_heq (by rw [h]) (by rw [h])
      (plusComonad.resolutionFace_app_heq h.symm rfl (op (𝟙 plus)))
  have hδ : plusSimplex.map (X := .of ⦋k⦌) (Y := .of ⦋k + 1⦌)
      (_root_.SimplexCategory.δ (n := k) ⟨m, by omega⟩) ≍
      ((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m := by
    rw [plusSimplex_map_δ]
    exact hres.trans (resolutionFace_heq_unit n m)
  have hmap := plusOrdinal.map_heq
    (by rw [plusSimplex_obj_of, Strict.comp_id, loopPow_comp_loopPow, h])
    (by
      rw [plusSimplex_obj_of, loopPow_comp_self, loopPow_comp_loopPow]
      congr 1; omega) hδ
  have hid := Functor.hcongr_hom plusSimplex_comp_plusOrdinal
    (X := .of ⦋k⦌) (Y := .of ⦋k + 1⦌) (_root_.SimplexCategory.δ (n := k) ⟨m, by omega⟩)
  exact hmap.symm.trans hid

/-- Any doubly whiskered generating counit acts under `plusOrdinal` as the corresponding
codegeneracy map in `AugmentedSimplexCategory`. -/
theorem plusOrdinal_map_counit_whiskered (n m : ℕ) :
    plusOrdinal.map ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) ≍
      _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ (n := n + m) ⟨m, by omega⟩) := by
  have hσ : plusSimplex.map (X := .of ⦋n + m + 1⦌) (Y := .of ⦋n + m⦌)
      (_root_.SimplexCategory.σ (n := n + m) ⟨m, by omega⟩) ≍
      (((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m) := by
    rw [plusSimplex_map_σ]
    exact resolutionDegeneracy_heq_counit n m
  have hmap := plusOrdinal.map_heq
    (by
      rw [plusSimplex_obj_of, fg_loopPow_comp_f_comp_gf,
        fg_loopPow_comp_f_comp_g_comp_fg_loopPow]
      congr 1; omega)
    (by rw [plusSimplex_obj_of, Strict.comp_id, fg_loopPow_comp_f_comp_g_comp_fg_loopPow])
    hσ
  have hid := Functor.hcongr_hom plusSimplex_comp_plusOrdinal
    (X := .of ⦋n + m + 1⦌) (Y := .of ⦋n + m⦌)
    (_root_.SimplexCategory.σ (n := n + m) ⟨m, by omega⟩)
  exact hmap.symm.trans hid

/-- The doubly whiskered unit on empty paths maps under `plusOrdinal` to `∅ → [0]`. -/
theorem plusOrdinal_map_unit_whiskered_zero :
    plusOrdinal.map (((𝟙 plus) ◁ unit) ▷ 𝟙 plus) ≍
      WithInitial.starInitial.to (.of ⦋0⦌) := by
  have hcell : ((𝟙 plus) ◁ unit) ▷ 𝟙 plus ≍ unit := by
    simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    -- The strict unitors are equality transports; their remaining identity cell is unit.
    rfl
  exact (plusOrdinal.map_heq (by simp) (by simp) hcell).trans (heq_of_eq plusOrdinal_map_unit)

end TauCeti.WalkingAdjunction
