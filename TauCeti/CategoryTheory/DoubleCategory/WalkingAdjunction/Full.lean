/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation

/-!
# Fullness of the simplex realization

Every cell between endopaths at `plus` is the realization of an augmented simplex map.
Whiskered units and counits are the cofaces and codegeneracies of the resolution;
the hom-category generation theorem then gives fullness. This supplies surjectivity on
morphisms for the comparison with finite ordinals.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial

/-- A resolution coface inserts the unit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionFace_heq_unit (n m : ℕ) :
    ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) := by
  induction m with
  | zero =>
    refine HEq.trans (b :=
      (((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop) ◁ unit) ?_ ?_
    · erw [CategoryTheory.Comonad.resolutionFace_zero_app, plusComonad_ε_app]
      simp only [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.inv]
      erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      rfl
    · rw [plusComonad_resolutionStage_obj]
      erw [Quiver.Path.loopPow_zero]
      erw [whiskerRight_id]
      simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
      simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      rfl
  | succ m ih =>
    -- Normalize the dependent finite index before using the recursive resolution formula.
    change ((plusComonad.resolutionFace (n + m + 1)
      (⟨m, by omega⟩ : Fin (n + m + 1)).succ).app (op (𝟙 plus))).unop ≍ _
    refine HEq.trans (b :=
      (((((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) ▷ f) ▷ g)) ?_ ?_
    · erw [CategoryTheory.Comonad.resolutionFace_succ_app, plusComonad_map]
      -- Equality of free paths is checked by length; congruence uses the cell induction hypothesis.
      congr 2
      all_goals
        apply WalkingAdjunctionQuiver.length_injective
        try simp only [Bicategory.postcomp_obj, Functor.op_obj, Opposite.unop_op]
        rw [plusComonad_resolutionStage_obj]
        dsimp only [CategoryStruct.comp, CategoryStruct.id]
        simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
            Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    · erw [Quiver.Path.loopPow_succ]
      erw [whiskerRight_comp_symm, whiskerRight_comp_symm]
      simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
      simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      rfl

/-- A resolution codegeneracy applies the counit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionDegeneracy_heq_counit (n m : ℕ) :
    ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) := by
  induction m with
  | zero =>
    refine HEq.trans (b :=
      (((((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop) ≫ f) ◁ counit) ▷ g)
      ?_ ?_
    · erw [CategoryTheory.Comonad.resolutionDegeneracy_zero_app, plusComonad_δ_app]
      simp only [comp_whiskerRight, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToHom_whiskerRight]
      erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      rfl
    · rw [plusComonad_resolutionStage_obj]
      erw [Quiver.Path.loopPow_zero]
      rfl
  | succ m ih =>
    -- Normalize the dependent finite index before using the recursive resolution formula.
    change ((plusComonad.resolutionDegeneracy (n + m + 1)
      (⟨m, by omega⟩ : Fin (n + m + 1)).succ).app (op (𝟙 plus))).unop ≍ _
    refine HEq.trans (b :=
      ((((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) ▷ f) ▷ g)) ?_ ?_
    · erw [CategoryTheory.Comonad.resolutionDegeneracy_succ_app, plusComonad_map]
      -- Equality of free paths is checked by length; congruence uses the cell induction hypothesis.
      congr 2
      all_goals
        apply WalkingAdjunctionQuiver.length_injective
        simp only [Bicategory.postcomp_obj, Functor.op_obj, Opposite.unop_op]
        rw [plusComonad_resolutionStage_obj]
        dsimp only [CategoryStruct.comp, CategoryStruct.id]
        simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
          Nat.add_mul, Nat.add_assoc, Nat.add_comm]
        omega
    · erw [Quiver.Path.loopPow_succ]
      erw [whiskerRight_comp_symm, whiskerRight_comp_symm]
      simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
      simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      congr 1

variable (W : MorphismProperty (plus ⟶ plus))
  (hW : ∀ {X Y : AugmentedSimplexCategory} (β : X ⟶ Y), W (plusSimplex.map β))

include hW

private theorem face_mem (n : ℕ) (i : Fin (n + 1)) :
    W (((plusComonad.resolutionFace n i).app (op (𝟙 plus))).unop) := by
  cases n with
  | zero =>
    have hi : i = 0 := by ext; omega
    subst i
    have h : plusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)) =
        ((plusComonad.resolutionFace 0 0).app (op (𝟙 plus))).unop := by
      rw [plusSimplex_map_homTo]
      erw [CategoryTheory.Comonad.resolutionCounit_succ_app,
        CategoryTheory.Comonad.resolutionCounit_zero_app,
        CategoryTheory.unop_comp, CategoryTheory.unop_id, Category.id_comp,
        CategoryTheory.Comonad.resolutionFace_zero_app]
    rw [← h]
    exact hW _
  | succ n =>
    rw [← plusSimplex_map_δ i]
    exact hW _

private theorem unit_mem (n m : ℕ) :
    W (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) := by
  refine W.of_eq (face_mem W hW (n + m) ⟨m, by omega⟩) ?_ ?_ ?_
  · apply WalkingAdjunctionQuiver.length_injective
    rw [plusComonad_resolutionStage_obj]
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
      Nat.add_mul]
  · apply WalkingAdjunctionQuiver.length_injective
    rw [plusComonad_resolutionStage_obj]
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
      Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    omega
  · exact (conj_eqToHom_iff_heq' _ _ _ _).2 (resolutionFace_heq_unit n m).symm

private theorem counit_mem (n m : ℕ) :
    W ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) := by
  have hmem : W (((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app
      (op (𝟙 plus))).unop) := by
    rw [← plusSimplex_map_σ]
    exact hW _
  refine W.of_eq hmem ?_ ?_ ?_
  · apply WalkingAdjunctionQuiver.length_injective
    rw [plusComonad_resolutionStage_obj]
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
      Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    omega
  · apply WalkingAdjunctionQuiver.length_injective
    rw [plusComonad_resolutionStage_obj]
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
      Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    omega
  · exact (conj_eqToHom_iff_heq' _ _ _ _).2 (resolutionDegeneracy_heq_counit n m).symm

private theorem eq_top [W.IsMultiplicative] : W = ⊤ := by
  apply MorphismProperty.eq_top_of_walkingAdjunction_generators
  · intro l r
    obtain ⟨n, hn⟩ := (WalkingAdjunctionQuiver.pathEquiv .plus .plus).symm.surjective l
    obtain ⟨m, hm⟩ := (WalkingAdjunctionQuiver.pathEquiv .plus .plus).symm.surjective r
    have hn' : (f ≫ g).loopPow n = l := by
      apply WalkingAdjunctionQuiver.length_injective
      rw [← hn, WalkingAdjunctionQuiver.pathEquiv_symm_apply,
        WalkingAdjunctionQuiver.length_normalPath]
      dsimp only [CategoryStruct.comp]
      simp [TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g, Nat.mul_comm]
    have hm' : (f ≫ g).loopPow m = r := by
      apply WalkingAdjunctionQuiver.length_injective
      rw [← hm, WalkingAdjunctionQuiver.pathEquiv_symm_apply,
        WalkingAdjunctionQuiver.length_normalPath]
      dsimp only [CategoryStruct.comp]
      simp [TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g, Nat.mul_comm]
    cases hn'
    cases hm'
    exact unit_mem W hW n m
  · intro l r
    obtain ⟨n, hn⟩ := (WalkingAdjunctionQuiver.pathEquiv .plus .minus).symm.surjective l
    obtain ⟨m, hm⟩ := (WalkingAdjunctionQuiver.pathEquiv .minus .plus).symm.surjective r
    have hn' : (f ≫ g).loopPow n ≫ f = l := by
      apply WalkingAdjunctionQuiver.length_injective
      rw [← hn, WalkingAdjunctionQuiver.pathEquiv_symm_apply,
        WalkingAdjunctionQuiver.length_normalPath]
      dsimp only [CategoryStruct.comp]
      simp [TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g, Nat.mul_comm]
    have hm' : g ≫ (f ≫ g).loopPow m = r := by
      apply WalkingAdjunctionQuiver.length_injective
      rw [← hm, WalkingAdjunctionQuiver.pathEquiv_symm_apply,
        WalkingAdjunctionQuiver.length_normalPath]
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp, TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g,
        Nat.mul_comm, Nat.add_comm]
    cases hn'
    cases hm'
    exact counit_mem W hW n m

omit hW in
/-- Every cell between endopaths at `plus` is the realization of an augmented simplex map. -/
instance : plusSimplex.Full where
  map_surjective {X Y} α := by
    let e : AugmentedSimplexCategory ≃ (plus ⟶ plus) :=
      Equiv.ofBijective plusSimplex.obj plusSimplex_obj_bijective
    have he (p : plus ⟶ plus) : plusSimplex.obj (e.symm p) = p := e.apply_symm_apply p
    let P : MorphismProperty (plus ⟶ plus) := fun p q β ↦
      ∃ γ : e.symm p ⟶ e.symm q, plusSimplex.map γ ≍ β
    have hP {S T : AugmentedSimplexCategory} (β : S ⟶ T) : P (plusSimplex.map β) := by
      refine ⟨eqToHom (e.symm_apply_apply S) ≫ β ≫
        eqToHom (e.symm_apply_apply T).symm, ?_⟩
      simp only [Functor.map_comp, eqToHom_map]
      simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      rfl
    let : P.IsMultiplicative := {
      id_mem p := by
        refine ⟨𝟙 (e.symm p), ?_⟩
        rw [plusSimplex.map_id]
        congr 1
        exact he p
      comp_mem β γ hβ hγ := by
        obtain ⟨β', hβ'⟩ := hβ
        obtain ⟨γ', hγ'⟩ := hγ
        refine ⟨β' ≫ γ', ?_⟩
        rw [plusSimplex.map_comp]
        exact heq_comp (he _) (he _) (he _) hβ' hγ' }
    obtain ⟨β, hβ⟩ := P.of_eq_top (eq_top P hP) α
    refine ⟨eqToHom (e.symm_apply_apply X).symm ≫ β ≫
      eqToHom (e.symm_apply_apply Y), ?_⟩
    simp only [Functor.map_comp, eqToHom_map]
    exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans hβ)

end TauCeti.WalkingAdjunction
