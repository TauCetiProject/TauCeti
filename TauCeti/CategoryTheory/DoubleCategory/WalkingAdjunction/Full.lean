/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.CategoryTheory.Bicategory.Basic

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

private theorem resolutionStage_eq_unit_src (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m)).obj (op (𝟙 plus))).unop =
      ((f ≫ g).loopPow n ≫ 𝟙 plus) ≫ (f ≫ g).loopPow m := by
  rw [plusComonad_resolutionStage_obj, Strict.comp_id, loopPow_comp_loopPow]

private theorem resolutionStage_eq_unit_tgt (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
      ((f ≫ g).loopPow n ≫ (f ≫ g)) ≫ (f ≫ g).loopPow m := by
  rw [plusComonad_resolutionStage_obj, loopPow_comp_self, loopPow_comp_loopPow,
    Nat.add_right_comm]

private theorem resolutionStage_eq_counit_src (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m + 2)).obj (op (𝟙 plus))).unop =
      (((f ≫ g).loopPow n ≫ f) ≫ (g ≫ f)) ≫ (g ≫ (f ≫ g).loopPow m) := by
  rw [plusComonad_resolutionStage_obj, fg_loopPow_comp_f_comp_gf,
    fg_loopPow_comp_f_comp_g_comp_fg_loopPow]
  congr 1
  omega

private theorem resolutionStage_eq_counit_tgt (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
      (((f ≫ g).loopPow n ≫ f) ≫ 𝟙 minus) ≫ (g ≫ (f ≫ g).loopPow m) := by
  rw [plusComonad_resolutionStage_obj, Strict.comp_id,
    fg_loopPow_comp_f_comp_g_comp_fg_loopPow]

/-- A resolution coface inserts the unit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionFace_heq_unit (n m : ℕ) :
    ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) := by
  induction m with
  | zero =>
    refine HEq.trans (b :=
      (((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop) ◁ unit) ?_ ?_
    · rw [Fin.mk_zero, CategoryTheory.Comonad.resolutionFace_zero_app]
      refine (heq_of_eq (plusComonad_ε_app _)).trans ?_
      simp only [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.inv]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    · rw [plusComonad_resolutionStage_obj, loopPow_zero, whiskerRight_id]
      simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      rfl
  | succ m ih =>
    refine HEq.trans (b :=
      (((((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) ▷ f) ▷ g)) ?_ ?_
    · -- `n + (m + 1)` and `⟨m + 1, _⟩` are definitionally `(n + m) + 1` and `⟨m, _⟩.succ`.
      have hface : ((plusComonad.resolutionFace (n + (m + 1)) ⟨m + 1, by omega⟩).app
          (op (𝟙 plus))).unop =
          (((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ▷ f) ▷ g :=
        (congrArg Quiver.Hom.unop
          (CategoryTheory.Comonad.resolutionFace_succ_app plusComonad (n + m) ⟨m, by omega⟩
            (op (𝟙 plus)))).trans (plusComonad_map _)
      rw [hface]
      exact whiskerRight_heq rfl rfl rfl
        (heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_unit_src n m)))
        (heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_unit_tgt n m))) HEq.rfl
        (whiskerRight_heq rfl rfl rfl
          (heq_of_eq (resolutionStage_eq_unit_src n m))
          (heq_of_eq (resolutionStage_eq_unit_tgt n m)) HEq.rfl ih)
    · refine HEq.trans ?_
        (whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl
          (heq_of_eq (loopPow_comp_self (f ≫ g) m)) HEq.rfl)
      rw [whiskerRight_comp_symm, whiskerRight_comp_symm]
      simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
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
    · rw [Fin.mk_zero, CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
      refine (heq_of_eq (plusComonad_δ_app _)).trans ?_
      simp only [comp_whiskerRight, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToHom_whiskerRight]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    · rw [plusComonad_resolutionStage_obj]
      exact whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq ((congrArg (g ≫ ·) (loopPow_zero (f ≫ g))).trans (Strict.comp_id g)).symm)
        HEq.rfl
  | succ m ih =>
    refine HEq.trans (b :=
      ((((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) ▷ f) ▷ g)) ?_ ?_
    · -- `n + (m + 1)` and `⟨m + 1, _⟩` are definitionally `(n + m) + 1` and `⟨m, _⟩.succ`.
      have hdeg : ((plusComonad.resolutionDegeneracy (n + (m + 1)) ⟨m + 1, by omega⟩).app
          (op (𝟙 plus))).unop =
          (((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app
            (op (𝟙 plus))).unop ▷ f) ▷ g :=
        (congrArg Quiver.Hom.unop
          (CategoryTheory.Comonad.resolutionDegeneracy_succ_app plusComonad (n + m) ⟨m, by omega⟩
            (op (𝟙 plus)))).trans (plusComonad_map _)
      rw [hdeg]
      exact whiskerRight_heq rfl rfl rfl
        (heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_counit_src n m)))
        (heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_counit_tgt n m))) HEq.rfl
        (whiskerRight_heq rfl rfl rfl
          (heq_of_eq (resolutionStage_eq_counit_src n m))
          (heq_of_eq (resolutionStage_eq_counit_tgt n m)) HEq.rfl ih)
    · refine HEq.trans ?_
        (whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl
          (heq_of_eq ((Strict.assoc g ((f ≫ g).loopPow m) (f ≫ g)).symm.trans
            (congrArg (g ≫ ·) (loopPow_comp_self (f ≫ g) m)))) HEq.rfl)
      rw [whiskerRight_comp_symm, whiskerRight_comp_symm]
      simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      rfl

variable (W : MorphismProperty (plus ⟶ plus))
  (hW : ∀ {X Y : AugmentedSimplexCategory} (β : X ⟶ Y), W (plusSimplex.map β))

include hW

private theorem face_mem (n : ℕ) (i : Fin (n + 1)) :
    W (((plusComonad.resolutionFace n i).app (op (𝟙 plus))).unop) := by
  cases n with
  | zero =>
    rw [Fin.eq_zero i]
    have h : plusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)) =
        ((plusComonad.resolutionFace 0 0).app (op (𝟙 plus))).unop := by
      rw [plusSimplex_map_homTo, CategoryTheory.Comonad.resolutionFace_zero_app,
        CategoryTheory.Comonad.resolutionCounit_succ_app,
        CategoryTheory.Comonad.resolutionCounit_zero_app]
      dsimp only [CategoryTheory.Comonad.resolutionStage, Functor.id_obj]
      rw [Category.comp_id]
    rw [← h]
    exact hW _
  | succ n =>
    rw [← plusSimplex_map_δ i]
    exact hW _

private theorem unit_mem (n m : ℕ) :
    W (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) :=
  W.of_eq (face_mem W hW (n + m) ⟨m, by omega⟩)
    (resolutionStage_eq_unit_src n m) (resolutionStage_eq_unit_tgt n m)
    ((conj_eqToHom_iff_heq' _ _ _ _).2 (resolutionFace_heq_unit n m).symm)

private theorem counit_mem (n m : ℕ) :
    W ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) := by
  have hmem : W (((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app
      (op (𝟙 plus))).unop) := by
    rw [← plusSimplex_map_σ]
    exact hW _
  exact W.of_eq hmem (resolutionStage_eq_counit_src n m) (resolutionStage_eq_counit_tgt n m)
    ((conj_eqToHom_iff_heq' _ _ _ _).2 (resolutionDegeneracy_heq_counit n m).symm)

private theorem eq_top [W.IsMultiplicative] : W = ⊤ := by
  apply MorphismProperty.eq_top_of_walkingAdjunction_generators
  · intro l r
    rw [← fg_loopPow_length_div_two l, ← fg_loopPow_length_div_two r]
    exact unit_mem W hW (l.length / 2) (r.length / 2)
  · intro l r
    obtain ⟨p, rfl⟩ := postcomp_f_obj_bijective.surjective l
    obtain ⟨q, rfl⟩ := precomp_g_obj_bijective.surjective r
    rw [Bicategory.postcomp_obj, Bicategory.precomp_obj,
      ← fg_loopPow_length_div_two p, ← fg_loopPow_length_div_two q]
    exact counit_mem W hW (p.length / 2) (q.length / 2)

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
