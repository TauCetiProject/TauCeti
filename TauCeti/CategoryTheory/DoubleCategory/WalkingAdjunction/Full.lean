/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.CategoryTheory.Bicategory.Strict.Basic
import TauCeti.CategoryTheory.EqToHom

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
  rw [plusComonad_resolutionStage_obj, loopPow_comp_self, loopPow_comp_loopPow, Nat.add_right_comm]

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
  rw [plusComonad_resolutionStage_obj, Strict.comp_id, fg_loopPow_comp_f_comp_g_comp_fg_loopPow]

/-- A resolution coface inserts the unit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionFace_heq_unit (n m : ℕ) :
    ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Fin.mk_zero, CategoryTheory.Comonad.resolutionFace_zero_app]
    refine (heq_of_eq (plusComonad_ε_app
      ((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop)).trans ?_
    have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero (f ≫ g)
    rw [h0, whiskerRight_id]
    simp only [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
    refine (congr_arg_heq (· ◁ unit) (plusComonad_resolutionStage_obj n)).trans ?_
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  | succ m ih =>
    simp only [Nat.add_succ]
    rw [← Fin.succ_mk (n := n + m + 1) m (by omega),
      CategoryTheory.Comonad.resolutionFace_succ_app]
    refine (heq_of_eq (plusComonad_map
      ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop)).trans ?_
    have hstep := (postcomp plus g).map_heq
      (congrArg (postcomp plus f).obj (resolutionStage_eq_unit_src n m))
      (congrArg (postcomp plus f).obj (resolutionStage_eq_unit_tgt n m))
      ((postcomp plus f).map_heq
        (resolutionStage_eq_unit_src n m) (resolutionStage_eq_unit_tgt n m) ih)
    simp only [Bicategory.postcomp_map] at hstep
    refine hstep.trans
      ((Bicategory.whiskerRight_comp_heq _ f g).trans
        ((Bicategory.whiskerRight_comp_heq _ _ (f ≫ g)).trans ?_))
    exact congr_arg_heq (((f ≫ g).loopPow n ◁ unit) ▷ ·) (loopPow_comp_self (f ≫ g) m)

/-- A resolution codegeneracy applies the counit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionDegeneracy_heq_counit (n m : ℕ) :
    ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Fin.mk_zero, CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
    refine (heq_of_eq (plusComonad_δ_app
      ((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop)).trans ?_
    simp only [comp_whiskerRight, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToHom_whiskerRight]
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
    exact (congr_arg_heq (fun p : plus ⟶ plus ↦ ((p ≫ f) ◁ counit) ▷ g)
      (plusComonad_resolutionStage_obj n)).trans
        (congr_arg_heq ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ ·)
          ((Strict.comp_id g).symm.trans
            (congrArg (g ≫ ·) (Quiver.Path.loopPow_zero (f ≫ g)).symm)))
  | succ m ih =>
    simp only [Nat.add_succ]
    rw [← Fin.succ_mk (n := n + m + 1) m (by omega),
      CategoryTheory.Comonad.resolutionDegeneracy_succ_app]
    refine (heq_of_eq (plusComonad_map
      ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop)).trans ?_
    have hstep := (postcomp plus g).map_heq
      (congrArg (postcomp plus f).obj (resolutionStage_eq_counit_src n m))
      (congrArg (postcomp plus f).obj (resolutionStage_eq_counit_tgt n m))
      ((postcomp plus f).map_heq
        (resolutionStage_eq_counit_src n m) (resolutionStage_eq_counit_tgt n m) ih)
    simp only [Bicategory.postcomp_map] at hstep
    refine hstep.trans
      ((Bicategory.whiskerRight_comp_heq _ f g).trans
        ((Bicategory.whiskerRight_comp_heq _ _ (f ≫ g)).trans ?_))
    exact congr_arg_heq ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ ·)
      ((Strict.assoc g ((f ≫ g).loopPow m) (f ≫ g)).trans
        (congrArg (g ≫ ·) (loopPow_comp_self (f ≫ g) m)))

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
      rw [plusSimplex_map_unit, CategoryTheory.Comonad.resolutionFace_zero_app]
      dsimp only [CategoryTheory.Comonad.resolutionStage, Functor.id_obj]
      rw [plusComonad_ε_app]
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
  have hplus (p : plus ⟶ plus) : ∃ n, (f ≫ g).loopPow n = p := by
    obtain ⟨X, rfl⟩ := plusSimplex_obj_bijective.2 p
    exact ⟨X.card, by rw [← plusSimplex_obj_ofCard, _root_.AugmentedSimplexCategory.ofCard_card]⟩
  apply MorphismProperty.eq_top_of_walkingAdjunction_generators
  · intro l r
    obtain ⟨n, rfl⟩ := hplus l
    obtain ⟨m, rfl⟩ := hplus r
    exact unit_mem W hW n m
  · intro l r
    obtain ⟨p, rfl⟩ := postcomp_f_obj_bijective.2 l
    obtain ⟨n, rfl⟩ := hplus p
    obtain ⟨k, hk⟩ := hplus (f ≫ r)
    cases k with
    | zero =>
      have hlen := congrArg Quiver.Path.length hk
      simp only [length_fg_loopPow, length_comp, length_f] at hlen
      omega
    | succ m =>
      rw [← f_comp_gf_loopPow_comp_g, gf_loopPow_comp_g] at hk
      obtain rfl : g ≫ (f ≫ g).loopPow m = r := Quiver.Path.comp_injective_right f hk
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
