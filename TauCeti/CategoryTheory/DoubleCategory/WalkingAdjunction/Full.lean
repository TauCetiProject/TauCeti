/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.CategoryTheory.Bicategory.Strict.Basic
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

private theorem resolutionStage_eq_fg_loopPow_id_comp (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m)).obj (op (𝟙 plus))).unop =
      ((f ≫ g).loopPow n ≫ 𝟙 plus) ≫ (f ≫ g).loopPow m := by
  rw [plusComonad_resolutionStage_obj, Strict.comp_id, loopPow_comp_loopPow]

private theorem resolutionStage_eq_fg_loopPow_comp (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
      ((f ≫ g).loopPow n ≫ (f ≫ g)) ≫ (f ≫ g).loopPow m := by
  rw [plusComonad_resolutionStage_obj, loopPow_comp_self, loopPow_comp_loopPow]
  congr 1
  omega

private theorem resolutionStage_eq_fg_loopPow_f_gf_g_comp (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m + 2)).obj (op (𝟙 plus))).unop =
      (((f ≫ g).loopPow n ≫ f) ≫ (g ≫ f)) ≫ (g ≫ (f ≫ g).loopPow m) := by
  rw [plusComonad_resolutionStage_obj, fg_loopPow_comp_f_comp_gf,
    fg_loopPow_comp_f_comp_g_comp_fg_loopPow]
  congr 1
  omega

private theorem resolutionStage_eq_fg_loopPow_f_id_g_comp (n m : ℕ) :
    ((plusComonad.resolutionStage (n + m + 1)).obj (op (𝟙 plus))).unop =
      (((f ≫ g).loopPow n ≫ f) ≫ 𝟙 minus) ≫ (g ≫ (f ≫ g).loopPow m) := by
  rw [plusComonad_resolutionStage_obj, Strict.comp_id, fg_loopPow_comp_f_comp_g_comp_fg_loopPow]

private theorem plusComonad_map_unop {X Y : (plus ⟶ plus)ᵒᵖ} (α : X ⟶ Y) :
    (plusComonad.map α).unop = (α.unop ▷ f) ▷ g :=
  (congrArg (fun β ↦ (plusComonad.map β).unop) α.op_unop.symm).trans (plusComonad_map α.unop)

/-- A resolution coface inserts the unit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionFace_heq_unit (n m : ℕ) :
    ((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) := by
  induction m with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin (n + 0 + 1)) = 0 := Fin.ext rfl
    rw [h0]
    refine HEq.trans (b :=
      (((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop) ◁ unit) ?_ ?_
    · have hε : ∀ X : (plus ⟶ plus)ᵒᵖ,
          (plusComonad.ε.app X).unop = (ρ_ X.unop).inv ≫ X.unop ◁ unit ≫ (α_ X.unop f g).inv := by
        rintro ⟨p⟩
        exact plusComonad_ε_app p
      rw [CategoryTheory.Comonad.resolutionFace_zero_app]
      refine (heq_of_eq (hε ((plusComonad.resolutionStage n).obj (op (𝟙 plus))))).trans ?_
      simp only [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.inv]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    · rw [plusComonad_resolutionStage_obj, loopPow_zero, whiskerRight_id]
      simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, heq_eq_eq]
  | succ m ih =>
    have hs : (⟨m + 1, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m, by omega⟩ : Fin (n + m + 1)).succ := Fin.ext rfl
    rw [hs]
    refine HEq.trans (b :=
      (((((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) ▷ f) ▷ g)) ?_ ?_
    · have hface : ((plusComonad.resolutionFace (n + (m + 1))
          ((⟨m, by omega⟩ : Fin (n + m + 1)).succ)).app (op (𝟙 plus))).unop =
          (((plusComonad.resolutionFace (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ▷ f) ▷ g :=
        (congrArg Quiver.Hom.unop (CategoryTheory.Comonad.resolutionFace_succ_app
          plusComonad (n + m) ⟨m, by omega⟩ (op (𝟙 plus)))).trans (plusComonad_map_unop _)
      refine (heq_of_eq hface).trans ?_
      refine Bicategory.whiskerRight_heq rfl rfl rfl ?_ ?_ HEq.rfl ?_
      · exact heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_fg_loopPow_id_comp n m))
      · exact heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_fg_loopPow_comp n m))
      · exact Bicategory.whiskerRight_heq rfl rfl rfl
          (heq_of_eq (resolutionStage_eq_fg_loopPow_id_comp n m))
          (heq_of_eq (resolutionStage_eq_fg_loopPow_comp n m)) HEq.rfl ih
    · refine (Bicategory.whiskerRight_comp_heq _ f g).trans ?_
      refine (Bicategory.whiskerRight_comp_heq _ ((f ≫ g).loopPow m) (f ≫ g)).trans ?_
      exact Bicategory.whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq (loopPow_comp_self (f ≫ g) m)) HEq.rfl

/-- A resolution codegeneracy applies the counit between the indicated powers of `f,g`,
up to the equalities of its free path boundaries. -/
theorem resolutionDegeneracy_heq_counit (n m : ℕ) :
    ((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app (op (𝟙 plus))).unop ≍
      ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) := by
  induction m with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin (n + 0 + 1)) = 0 := Fin.ext rfl
    rw [h0]
    refine HEq.trans (b :=
      (((((plusComonad.resolutionStage n).obj (op (𝟙 plus))).unop) ≫ f) ◁ counit) ▷ g)
      ?_ ?_
    · have hδ : ∀ X : (plus ⟶ plus)ᵒᵖ,
          (plusComonad.δ.app X).unop =
            ((α_ (X.unop ≫ f) g f).hom ≫ (X.unop ≫ f) ◁ counit ≫ (ρ_ (X.unop ≫ f)).hom) ▷ g := by
        rintro ⟨p⟩
        exact plusComonad_δ_app p
      rw [CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
      refine (heq_of_eq (hδ ((plusComonad.resolutionStage n).obj (op (𝟙 plus))))).trans ?_
      simp only [comp_whiskerRight, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToHom_whiskerRight]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    · rw [plusComonad_resolutionStage_obj]
      exact Bicategory.whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq ((congrArg (g ≫ ·) (loopPow_zero (f ≫ g))).trans (Strict.comp_id g)).symm)
        HEq.rfl
  | succ m ih =>
    have hs : (⟨m + 1, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m, by omega⟩ : Fin (n + m + 1)).succ := Fin.ext rfl
    rw [hs]
    refine HEq.trans (b :=
      ((((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) ▷ f) ▷ g)) ?_ ?_
    · have hdeg : ((plusComonad.resolutionDegeneracy (n + (m + 1))
          ((⟨m, by omega⟩ : Fin (n + m + 1)).succ)).app (op (𝟙 plus))).unop =
          (((plusComonad.resolutionDegeneracy (n + m)
            ⟨m, by omega⟩).app (op (𝟙 plus))).unop ▷ f) ▷ g :=
        (congrArg Quiver.Hom.unop (CategoryTheory.Comonad.resolutionDegeneracy_succ_app
          plusComonad (n + m) ⟨m, by omega⟩ (op (𝟙 plus)))).trans (plusComonad_map_unop _)
      refine (heq_of_eq hdeg).trans ?_
      refine Bicategory.whiskerRight_heq rfl rfl rfl ?_ ?_ HEq.rfl ?_
      · exact heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_fg_loopPow_f_gf_g_comp n m))
      · exact heq_of_eq (congrArg (· ≫ f) (resolutionStage_eq_fg_loopPow_f_id_g_comp n m))
      · exact Bicategory.whiskerRight_heq rfl rfl rfl
          (heq_of_eq (resolutionStage_eq_fg_loopPow_f_gf_g_comp n m))
          (heq_of_eq (resolutionStage_eq_fg_loopPow_f_id_g_comp n m)) HEq.rfl ih
    · refine (Bicategory.whiskerRight_comp_heq _ f g).trans ?_
      refine (Bicategory.whiskerRight_comp_heq _ (g ≫ (f ≫ g).loopPow m) (f ≫ g)).trans ?_
      exact Bicategory.whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq ((Strict.assoc g ((f ≫ g).loopPow m) (f ≫ g)).trans
          (congrArg (g ≫ ·) (loopPow_comp_self (f ≫ g) m)))) HEq.rfl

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
      rw [plusSimplex_map_homTo, ← CategoryTheory.Comonad.simplicialResolutionAugmentation_app,
        CategoryTheory.Comonad.simplicialResolutionAugmentation_app_zero,
        CategoryTheory.Comonad.resolutionFace_zero_app]
      -- `resolutionStage 0` is `𝟭`, so the two counit components are identical.
      rfl
    rw [← h]
    exact hW _
  | succ n =>
    rw [← plusSimplex_map_δ i]
    exact hW _

private theorem unit_mem (n m : ℕ) :
    W (((f ≫ g).loopPow n ◁ unit) ▷ (f ≫ g).loopPow m) :=
  W.of_eq (face_mem W hW (n + m) ⟨m, by omega⟩)
    (resolutionStage_eq_fg_loopPow_id_comp n m)
    (resolutionStage_eq_fg_loopPow_comp n m)
    ((conj_eqToHom_iff_heq' _ _ _ _).2 (resolutionFace_heq_unit n m).symm)

private theorem counit_mem (n m : ℕ) :
    W ((((f ≫ g).loopPow n ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow m)) := by
  have hmem : W (((plusComonad.resolutionDegeneracy (n + m) ⟨m, by omega⟩).app
      (op (𝟙 plus))).unop) := by
    rw [← plusSimplex_map_σ]
    exact hW _
  exact W.of_eq hmem
    (resolutionStage_eq_fg_loopPow_f_gf_g_comp n m)
    (resolutionStage_eq_fg_loopPow_f_id_g_comp n m)
    ((conj_eqToHom_iff_heq' _ _ _ _).2 (resolutionDegeneracy_heq_counit n m).symm)

private theorem eq_top [W.IsMultiplicative] : W = ⊤ := by
  apply MorphismProperty.eq_top_of_walkingAdjunction_generators
  · intro l r
    obtain ⟨n, rfl⟩ : ∃ n, (f ≫ g).loopPow n = l :=
      ⟨l.length / 2, (plusLoop_eq_fg_loopPow _).symm.trans
        ((WalkingAdjunctionQuiver.normalPath_plus_plus _).symm.trans
          (@Quiver.Path.walkingAdjunction_normalPath_length_div_two .plus .plus l))⟩
    obtain ⟨m, rfl⟩ : ∃ m, (f ≫ g).loopPow m = r :=
      ⟨r.length / 2, (plusLoop_eq_fg_loopPow _).symm.trans
        ((WalkingAdjunctionQuiver.normalPath_plus_plus _).symm.trans
          (@Quiver.Path.walkingAdjunction_normalPath_length_div_two .plus .plus r))⟩
    exact unit_mem W hW n m
  · intro l r
    obtain ⟨n, rfl⟩ : ∃ n, (f ≫ g).loopPow n ≫ f = l :=
      ⟨l.length / 2, (congrArg (· ≫ f) (plusLoop_eq_fg_loopPow _).symm).trans
        ((Quiver.Path.comp_toPath_eq_cons (V := WalkingAdjunctionQuiver.Obj)
            (WalkingAdjunctionQuiver.plusLoop _) WalkingAdjunctionQuiver.Arrow.f).trans
          ((WalkingAdjunctionQuiver.normalPath_plus_minus _).symm.trans
            (@Quiver.Path.walkingAdjunction_normalPath_length_div_two .plus .minus l)))⟩
    obtain ⟨m, rfl⟩ : ∃ m, g ≫ (f ≫ g).loopPow m = r :=
      ⟨r.length / 2, ((gf_loopPow_comp_g _).symm.trans
          (congrArg (· ≫ g) (minusLoop_eq_gf_loopPow _).symm)).trans
        ((Quiver.Path.comp_toPath_eq_cons (V := WalkingAdjunctionQuiver.Obj)
            (WalkingAdjunctionQuiver.minusLoop _) WalkingAdjunctionQuiver.Arrow.g).trans
          ((WalkingAdjunctionQuiver.normalPath_minus_plus _).symm.trans
            (@Quiver.Path.walkingAdjunction_normalPath_length_div_two .minus .plus r)))⟩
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
