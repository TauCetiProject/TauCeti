/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation

/-!
# Fullness of the simplex realization in the walking adjunction

Every cell between endopaths at `plus` is realized by an augmented simplex map.
The `Functor.Full` instance for `plusSimplex` makes the usual preimage API available:
for ordinals `X,Y`, each cell from `plusSimplex.obj X` to `plusSimplex.obj Y` has
an augmented simplex preimage. This proves surjectivity on cells; it does not
assert their unique normal form or faithfulness.

The proof identifies arbitrary whiskered unit insertions and counit deletions
with the cofaces and codegeneracies of the existing comonad resolution. These
cells generate the hom-category under composition. The empty ordinal and empty
paths are included, with the first unit insertion supplied by the augmentation.

Reuse Mathlib's `MorphismProperty.strictMap` and equality transport, and the
existing simplex realization and hom-category generation theorem. The path and
cell presentation is unchanged.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial

private theorem stage_add (n m k : ℕ) :
    ((plusComonad.resolutionStage (n + m + k)).obj (op (𝟙 plus))).unop =
      ((f ≫ g).loopPow (n + k) : plus ⟶ plus) ≫ (f ≫ g).loopPow m := by
  rw [plusComonad_resolutionStage_obj]
  exact (congrArg (fun i ↦ (f ≫ g).loopPow i) (by omega : n + m + k = n + k + m)).trans
    (Quiver.Path.loopPow_add _ _ _)

private theorem face_zero_heq (n : ℕ) :
    HEq ((plusComonad.resolutionFace n 0).app (op (𝟙 plus))).unop
      (((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop ◁ unit) := by
  rw [Comonad.resolutionFace_zero_app]
  -- Normalize the recursive stage endpoints before abstracting the stage object.
  change HEq (plusComonad.ε.app ((plusComonad.resolutionStage n).obj (op (𝟙 plus)))).unop _
  -- The opposite object must be written as op of its underlying path.
  rw [← op_unop ((plusComonad.resolutionStage n).obj (op (𝟙 plus)))]
  rw [plusComonad_ε_app]
  simp only [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem append_pair_heq {p p' q q' : plus ⟶ plus}
    {α : p ⟶ q} {β : p' ⟶ q'} (hp : p = p') (hq : q = q') (h : HEq α β) :
    HEq ((α ▷ f) ▷ g) ((β ▷ f) ▷ g) := by
  subst hp hq
  exact heq_of_eq (congrArg (fun t ↦ (t ▷ f) ▷ g) (eq_of_heq h))

private theorem face_heq (n m : ℕ) :
    HEq ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop
      ((((f ≫ g).loopPow n : plus ⟶ plus) ◁ unit) ▷ ((f ≫ g).loopPow m : plus ⟶ plus)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Fin.mk_zero]
    have h := face_zero_heq n
    apply (h.trans (congr_arg_heq (fun p ↦ p ◁ unit)
      (plusComonad_resolutionStage_obj n))).trans
    erw [Quiver.Path.loopPow_zero]
    erw [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  | succ m ih =>
    have hi : (⟨m + 1, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m, by omega⟩ : Fin (n + m + 1)).succ := rfl
    simp only [Nat.add_succ, hi, Comonad.resolutionFace_succ_app]
    apply (heq_of_eq (plusComonad_map
      ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop)).trans
    have hs : ((plusComonad.resolutionStage (n + m)).obj (op (𝟙 plus))).unop =
        (((f ≫ g).loopPow n) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow m := by
      exact stage_add n m 0
    have ht : ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
        (((f ≫ g).loopPow n) ≫ (f ≫ g)) ≫ (f ≫ g).loopPow m := by
      have h := stage_add n m 1
      erw [Quiver.Path.loopPow_succ] at h
      exact h
    apply (append_pair_heq hs ht ih).trans
    -- Work through the path wrapper to identify appending a pair with recursive whiskering.
    erw [Quiver.Path.loopPow_succ]
    erw [whiskerRight_comp, whiskerRight_comp, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    -- Reassociation only changes the path boundaries.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

private theorem degeneracy_zero_heq (n : ℕ) :
    HEq ((plusComonad.resolutionDegeneracy n 0).app (op (𝟙 plus))).unop
      (((((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop ≫ f) ◁ counit) ▷ g) := by
  rw [Comonad.resolutionDegeneracy_zero_app]
  -- Normalize the recursive stage endpoints before abstracting the stage object.
  change HEq (plusComonad.δ.app ((plusComonad.resolutionStage n).obj (op (𝟙 plus)))).unop _
  rw [← op_unop ((plusComonad.resolutionStage n).obj (op (𝟙 plus)))]
  rw [plusComonad_δ_app]
  simp only [comp_whiskerRight, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso,
    eqToIso.hom, eqToHom_whiskerRight]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem degeneracy_heq (n m : ℕ) :
    HEq ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop
      ((((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ◁ counit) ▷ g) ▷
        ((f ≫ g).loopPow m : plus ⟶ plus)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Fin.mk_zero]
    have h := degeneracy_zero_heq n
    apply (h.trans (congr_arg_heq (fun p : plus ⟶ plus ↦ ((p ≫ f) ◁ counit) ▷ g)
      (plusComonad_resolutionStage_obj n))).trans
    erw [Quiver.Path.loopPow_zero]
    erw [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  | succ m ih =>
    have hi : (⟨m + 1, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m, by omega⟩ : Fin (n + m + 1)).succ := rfl
    simp only [Nat.add_succ, hi, Comonad.resolutionDegeneracy_succ_app]
    apply (heq_of_eq (plusComonad_map
      ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop)).trans
    have hs : ((plusComonad.resolutionStage (n + m + 2)).obj (op (𝟙 plus))).unop =
        (((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ≫ (g ≫ f)) ≫ g) ≫
          (f ≫ g).loopPow m := by
      -- A stage with two additional pairs is the source of this counit deletion.
      have h := stage_add n m 2
      erw [Quiver.Path.loopPow_succ, Quiver.Path.loopPow_succ] at h
      exact h
    have ht : ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
        (((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ≫ 𝟙 minus) ≫ g) ≫
          (f ≫ g).loopPow m := by
      have h := stage_add n m 1
      erw [Quiver.Path.loopPow_succ] at h
      exact h
    apply (append_pair_heq hs ht ih).trans
    -- Work through the path wrapper to identify appending a pair with recursive whiskering.
    erw [Quiver.Path.loopPow_succ]
    erw [whiskerRight_comp, whiskerRight_comp, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

private abbrev simplexImage : MorphismProperty (plus ⟶ plus) :=
  (⊤ : MorphismProperty AugmentedSimplexCategory).strictMap plusSimplex

private theorem preimage_of_mem {p q : plus ⟶ plus} {α : p ⟶ q}
    (h : simplexImage α) (X Y : AugmentedSimplexCategory)
    (hp : plusSimplex.obj X = p) (hq : plusSimplex.obj Y = q) :
    ∃ f : X ⟶ Y, HEq (plusSimplex.map f) α := by
  cases h with
  | @map X' Y' f hf =>
    have hx := plusSimplex_obj_bijective.injective hp
    have hy := plusSimplex_obj_bijective.injective hq
    subst X Y
    exact ⟨f, HEq.rfl⟩

private instance : simplexImage.IsMultiplicative where
  id_mem p := by
    obtain ⟨X, rfl⟩ := plusSimplex_obj_bijective.surjective p
    simpa only [← plusSimplex.map_id] using
      (MorphismProperty.strictMap.map (F := plusSimplex) (MorphismProperty.top_apply (𝟙 X)))
  comp_mem {p q r} α β hα hβ := by
    obtain ⟨X, rfl⟩ := plusSimplex_obj_bijective.surjective p
    obtain ⟨Y, rfl⟩ := plusSimplex_obj_bijective.surjective q
    obtain ⟨Z, rfl⟩ := plusSimplex_obj_bijective.surjective r
    obtain ⟨f, hf⟩ := preimage_of_mem hα X Y rfl rfl
    obtain ⟨g, hg⟩ := preimage_of_mem hβ Y Z rfl rfl
    cases eq_of_heq hf
    cases eq_of_heq hg
    simpa only [← plusSimplex.map_comp] using
      (MorphismProperty.strictMap.map (F := plusSimplex) (MorphismProperty.top_apply (f ≫ g)))

private theorem face_mem (n : ℕ) (i : Fin (n + 1)) :
    simplexImage ((plusComonad.resolutionFace n i).app (op (𝟙 plus))).unop := by
  cases n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    erw [Comonad.resolutionFace_zero_app, plusComonad_ε_app]
    rw [← plusSimplex_map_unit]
    exact .map (MorphismProperty.top_apply _)
  | succ n =>
    rw [← plusSimplex_map_δ]
    exact .map (MorphismProperty.top_apply _)

private theorem degeneracy_mem (n : ℕ) (i : Fin (n + 1)) :
    simplexImage ((plusComonad.resolutionDegeneracy n i).app (op (𝟙 plus))).unop := by
  rw [← plusSimplex_map_σ]
  exact .map (MorphismProperty.top_apply _)

private theorem unit_mem (p r : plus ⟶ plus) : simplexImage ((p ◁ unit) ▷ r) := by
  obtain ⟨X, hX⟩ := plusSimplex_obj_bijective.surjective p
  obtain ⟨Y, hY⟩ := plusSimplex_obj_bijective.surjective r
  obtain ⟨n, rfl⟩ : ∃ n, (f ≫ g).loopPow n = p := ⟨X.card,
    (plusSimplex_obj_ofCard X.card).symm.trans
      ((congrArg plusSimplex.obj (_root_.AugmentedSimplexCategory.ofCard_card X)).trans hX)⟩
  obtain ⟨m, rfl⟩ : ∃ m, (f ≫ g).loopPow m = r := ⟨Y.card,
    (plusSimplex_obj_ofCard Y.card).symm.trans
      ((congrArg plusSimplex.obj (_root_.AugmentedSimplexCategory.ofCard_card Y)).trans hY)⟩
  have hs : ((plusComonad.resolutionStage (n + m)).obj (op (𝟙 plus))).unop =
      (((f ≫ g).loopPow n : plus ⟶ plus) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow m := by
    exact stage_add n m 0
  have ht : ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
      (((f ≫ g).loopPow n : plus ⟶ plus) ≫ (f ≫ g)) ≫ (f ≫ g).loopPow m := by
    have h := stage_add n m 1
    erw [Quiver.Path.loopPow_succ] at h
    exact h
  exact simplexImage.of_eq (face_mem (n + m) ⟨m, by omega⟩) hs ht
    ((conj_eqToHom_iff_heq' _ _ hs.symm ht).2 (face_heq n m).symm)

private theorem counit_mem (p : plus ⟶ minus) (r : minus ⟶ plus) :
    simplexImage ((p ◁ counit) ▷ r) := by
  have hp : ((f ≫ g).loopPow (p.length / 2) : plus ⟶ plus) ≫ f = p := by
    apply WalkingAdjunctionQuiver.length_injective
    -- The parity constraint and path length determine this odd path.
    erw [Quiver.Path.length_comp]
    rw [Quiver.Path.length_loopPow, length_f]
    have hfg : (f ≫ g).length = 2 := (rfl)
    have hpar : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
    rw [hfg]
    omega
  have hr : g ≫ ((f ≫ g).loopPow (r.length / 2) : plus ⟶ plus) = r := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Concatenation in the presentation is concatenation of its underlying free paths.
    erw [Quiver.Path.length_comp]
    rw [length_g, Quiver.Path.length_loopPow]
    have hfg : (f ≫ g).length = 2 := (rfl)
    have hpar : r.length % 2 = 1 := r.walkingAdjunction_length_mod_two
    rw [hfg]
    omega
  obtain ⟨n, rfl⟩ : ∃ n, ((f ≫ g).loopPow n : plus ⟶ plus) ≫ f = p := ⟨_, hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, g ≫ ((f ≫ g).loopPow m : plus ⟶ plus) = r := ⟨_, hr⟩
  have hs : ((plusComonad.resolutionStage (n + m + 2)).obj (op (𝟙 plus))).unop =
      ((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ≫ (g ≫ f)) ≫
        (g ≫ ((f ≫ g).loopPow m : plus ⟶ plus)) := by
    have h := stage_add n m 2
    erw [Quiver.Path.loopPow_succ, Quiver.Path.loopPow_succ] at h
    exact h.trans
      (Strict.assoc ((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ≫ (g ≫ f)) g
        ((f ≫ g).loopPow m : plus ⟶ plus))
  have ht : ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
      ((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ≫ 𝟙 minus) ≫
        (g ≫ ((f ≫ g).loopPow m : plus ⟶ plus)) := by
    have h := stage_add n m 1
    erw [Quiver.Path.loopPow_succ] at h
    exact h.trans
      (Strict.assoc ((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ≫ 𝟙 minus) g
        ((f ≫ g).loopPow m : plus ⟶ plus))
  have h := degeneracy_heq n m
  have h' : HEq
      ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop
      (((((f ≫ g).loopPow n : plus ⟶ plus) ≫ f) ◁ counit) ▷
        (g ≫ ((f ≫ g).loopPow m : plus ⟶ plus))) := by
    apply h.trans
    erw [whiskerRight_comp, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact simplexImage.of_eq (degeneracy_mem (n + m) ⟨m, by omega⟩) hs ht
    ((conj_eqToHom_iff_heq' _ _ hs.symm ht).2 h'.symm)

/-- Every cell between the realized augmented ordinals is itself the realization
of an augmented simplex map. -/
instance : plusSimplex.Full where
  map_surjective {X Y} α := by
    have htop : simplexImage = ⊤ :=
      MorphismProperty.eq_top_of_walkingAdjunction_generators simplexImage unit_mem counit_mem
    obtain ⟨f, hf⟩ := preimage_of_mem (MorphismProperty.of_eq_top htop α) X Y rfl rfl
    exact ⟨f, eq_of_heq hf⟩

end TauCeti.WalkingAdjunction
