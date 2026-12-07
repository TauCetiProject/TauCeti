/-
Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Factorization
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Interval
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.EqToHom

/-!
# Normal-Form Factorization in the Walking Adjunction

This module establishes the Schanuel–Street epi-mono normal-form factorization and uniqueness
for 2-cells in `WalkingAdjunction`:
* whiskered unit and counit ordinal-action formulas for `minusOrdinal` and `intervalOrdinal`;
* skeletality, strong epi-mono factorizations, and unique `image` / `image.ι` / `factorThruImage`
  in every hom-category `(a ⟶ b)`;
* exact characterizations of epimorphisms (`Epi α ↔ (CounitGenerator a b).multiplicativeClosure α`)
  and monomorphisms (`Mono α ↔ (UnitGenerator a b).multiplicativeClosure α`) across all four
  hom-categories;
* existence and uniqueness (`exists_normalForm`, `normalForm_unique`,
  `epi_mono_factorization_unique`) of the factorization `α = e ≫ m` into a composition of
  whiskered counits followed by a composition of whiskered units.
-/

open CategoryTheory Opposite Bicategory Simplicial TauCeti.SimplexCategory

namespace TauCeti.WalkingAdjunction

public section

/-! ### Path decompositions and ordinal-action formulas for negative and interval cells -/

private lemma eq_loopPow_f_g_of_length {p : WalkingAdjunction.plus ⟶ .plus} {n : ℕ}
    (h : p.length = 2 * n) : p = (f ≫ g).loopPow n := by
  apply WalkingAdjunctionQuiver.length_injective
  simp only [h, length_fg_loopPow]

private lemma eq_loopPow_g_f_of_length {p : WalkingAdjunction.minus ⟶ .minus} {n : ℕ}
    (h : p.length = 2 * n) : p = (g ≫ f).loopPow n := by
  apply WalkingAdjunctionQuiver.length_injective
  simp only [h, length_gf_loopPow]

private lemma eq_loopPow_f_g (p : WalkingAdjunction.plus ⟶ .plus) :
    ∃ n : ℕ, p = (f ≫ g).loopPow n := by
  refine ⟨p.length / 2, eq_loopPow_f_g_of_length ?_⟩
  have hmod : p.length % 2 = 0 := p.walkingAdjunction_length_mod_two
  omega

private lemma eq_loopPow_g_f (p : WalkingAdjunction.minus ⟶ .minus) :
    ∃ n : ℕ, p = (g ≫ f).loopPow n := by
  refine ⟨p.length / 2, eq_loopPow_g_f_of_length ?_⟩
  have hmod : p.length % 2 = 0 := p.walkingAdjunction_length_mod_two
  omega

private lemma eq_loopPow_f_g_comp_f (p : WalkingAdjunction.plus ⟶ .minus) :
    ∃ n : ℕ, p = (f ≫ g).loopPow n ≫ f := by
  refine ⟨p.length / 2, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
  have hmod : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
  simp only [length_comp, length_fg_loopPow, length_f]
  omega

private lemma eq_loopPow_g_f_comp_g (p : WalkingAdjunction.minus ⟶ .plus) :
    ∃ n : ℕ, p = (g ≫ f).loopPow n ≫ g := by
  refine ⟨p.length / 2, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
  have hmod : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
  simp only [length_comp, length_gf_loopPow, length_g]
  omega

private lemma eq_g_comp_loopPow_f_g (p : WalkingAdjunction.minus ⟶ .plus) :
    ∃ n : ℕ, p = g ≫ (f ≫ g).loopPow n := by
  obtain ⟨n, rfl⟩ := eq_loopPow_g_f_comp_g p
  refine ⟨n, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
  simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_g]
  omega

private lemma swapPath_loopPow_g_f (n : ℕ) :
    swapPath ((g ≫ f).loopPow n) = (f ≫ g).loopPow n := by
  rw [swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]
  rfl

private lemma loopPow_g_f_comp_g (n : ℕ) :
    (g ≫ f).loopPow n ≫ g = g ≫ (f ≫ g).loopPow n := by
  apply WalkingAdjunctionQuiver.length_injective
  simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g]
  omega

private lemma swapPath_loopPow_f_g (n : ℕ) :
    swapPath ((f ≫ g).loopPow n) = (g ≫ f).loopPow n := by
  rw [swapPath_loopPow, swapPath_comp, swapPath_f, swapPath_g]
  rfl

private lemma swapPath_loopPow_f_g_comp_f (n : ℕ) :
    swapPath ((f ≫ g).loopPow n ≫ f) = g ≫ (f ≫ g).loopPow n := by
  rw [swapPath_comp, swapPath_loopPow_f_g, swapPath_f]
  exact loopPow_g_f_comp_g n

private lemma swapPath_id_minus :
    swapPath (𝟙 WalkingAdjunction.minus) = 𝟙 WalkingAdjunction.plus := rfl

private lemma swapPath_g_f : swapPath (g ≫ f) = f ≫ g := rfl

private lemma swapPath_loopPow_g_f_comp_g (n : ℕ) :
    swapPath ((g ≫ f).loopPow n ≫ g) = (f ≫ g).loopPow n ≫ f := by
  rw [swapPath_comp, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]
  rfl

private lemma plusOrdinal_obj_loopPow_succ (n : ℕ) :
    plusOrdinal.obj ((f ≫ g).loopPow (n + 1)) =
      _root_.AugmentedSimplexCategory.inclusion.obj ⦋n⦌ := by
  rw [plusOrdinal_obj_loopPow, TauCeti.AugmentedSimplexCategory.ofCard_succ]
  rfl

private lemma plusOrdinal_obj_of_length {p : WalkingAdjunction.plus ⟶ .plus} {n : ℕ}
    (h : p.length = 2 * (n + 1)) :
    plusOrdinal.obj p = _root_.AugmentedSimplexCategory.inclusion.obj ⦋n⦌ := by
  rw [eq_loopPow_f_g_of_length h, plusOrdinal_obj_loopPow_succ]

private lemma plusOrdinal_obj_swapPath_of_length {p : WalkingAdjunction.minus ⟶ .minus} {n : ℕ}
    (h : p.length = 2 * (n + 1)) :
    plusOrdinal.obj (swapPath p) = _root_.AugmentedSimplexCategory.inclusion.obj ⦋n⦌ := by
  rw [eq_loopPow_g_f_of_length h, swapPath_loopPow_g_f, plusOrdinal_obj_loopPow_succ]

private lemma minusOrdinal_obj_of_length {p : WalkingAdjunction.minus ⟶ .minus} {n : ℕ}
    (h : p.length = 2 * (n + 1)) :
    minusOrdinal.obj p = op (_root_.AugmentedSimplexCategory.inclusion.obj ⦋n⦌) := by
  rw [eq_loopPow_g_f_of_length h, minusOrdinal_obj_loopPow,
    TauCeti.AugmentedSimplexCategory.ofCard_succ]
  rfl

/-- Left-and-right whiskered units act on `minusOrdinal` as opposite codegeneracies
in `AugmentedSimplexCategory`. -/
theorem minusOrdinal_map_unit_whiskered (a b : ℕ) :
    minusOrdinal.map
        ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ (n := a + b) ⟨b, by omega⟩)).op := by
  rw [← Quiver.Hom.op_unop (minusOrdinal.map _), minusOrdinal_map]
  refine Quiver.Hom.op_heq ?_ ?_ ?_
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
    omega
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
    omega
  · refine (Functor.map_heq plusOrdinal ?_ ?_ ?_).trans
      (plusOrdinal_map_counit_whiskered a b)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f_comp_g,
        swapPath_loopPow_f_g_comp_f]
      rfl
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f_comp_g,
        swapPath_loopPow_f_g_comp_f]
      rfl
    · refine (dualCell_whiskerLeft_whiskerRight_heq _ unit _).trans ?_
      rw [dualCell_unit, swapPath_loopPow_g_f_comp_g, swapPath_loopPow_f_g_comp_f]
      rfl

/-- Nonempty left-and-right whiskered counits act on `minusOrdinal` as opposite cofaces
in `AugmentedSimplexCategory`. -/
theorem minusOrdinal_map_counit_whiskered {a b k : ℕ} (h : a + b = k + 1) :
    minusOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (n := k) ⟨b, by omega⟩)).op := by
  rw [← Quiver.Hom.op_unop (minusOrdinal.map _), minusOrdinal_map]
  refine Quiver.Hom.op_heq ?_ ?_ ?_
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_id]
    omega
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_g, length_f]
    omega
  · refine (Functor.map_heq plusOrdinal ?_ ?_ ?_).trans
      (plusOrdinal_map_unit_whiskered h)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f, swapPath_id_minus]
      exact congrArg (_ ≫ ·) (swapPath_loopPow_g_f b)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f, swapPath_g_f]
      exact congrArg (_ ≫ ·) (swapPath_loopPow_g_f b)
    · refine (dualCell_whiskerLeft_whiskerRight_heq _ counit _).trans ?_
      rw [dualCell_counit, swapPath_loopPow_g_f, swapPath_loopPow_g_f]
      rfl

/-- Left-and-right whiskered units act on `intervalOrdinal` as endpoint-preserving
inner cofaces. -/
theorem intervalOrdinal_map_unit_whiskered (a b : ℕ) :
    intervalOrdinal.map
        ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      EndpointPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  rw [intervalOrdinal_map, ← TauCeti.AugmentedSimplexCategory.cut_map_σ_op ⟨b, by omega⟩]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine Functor.map_heq TauCeti.AugmentedSimplexCategory.cut ?_ ?_
    (minusOrdinal_map_unit_whiskered a b)
  · refine minusOrdinal_obj_of_length ?_
    simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_g, length_f]
    omega
  · refine minusOrdinal_obj_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g, length_f]
    omega

/-- Nonempty left-and-right whiskered counits act on `intervalOrdinal` as endpoint-preserving
codegeneracies. -/
theorem intervalOrdinal_map_counit_whiskered {a b k : ℕ} (h : a + b = k + 1) :
    intervalOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      EndpointPreserving.σ (n := k + 1) ⟨b, by omega⟩ := by
  rw [intervalOrdinal_map, ← TauCeti.AugmentedSimplexCategory.cut_map_δ_op (n := k) ⟨b, by omega⟩]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine Functor.map_heq TauCeti.AugmentedSimplexCategory.cut ?_ ?_
    (minusOrdinal_map_counit_whiskered h)
  · refine minusOrdinal_obj_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_g, length_f]
    omega
  · refine minusOrdinal_obj_of_length ?_
    simp only [length_comp, length_id, length_gf_loopPow]
    omega

/-! ### Skeletality, epi-mono factorizations, and unique images in hom-categories -/

private lemma skeletal_of_functor_comp {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (hcomp : G ⋙ F = 𝟭 D) (hC : Skeletal C) : Skeletal D := by
  intro X Y ⟨i⟩
  have hobj : G.obj X = G.obj Y := hC ⟨G.mapIso i⟩
  exact (Functor.congr_obj hcomp X).symm.trans
    ((congrArg F.obj hobj).trans (Functor.congr_obj hcomp Y))

private lemma strongEpiCategory_of_isEquivalence {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] [StrongEpiCategory C] : StrongEpiCategory D where
  strongEpi_of_epi {P Q} f hf := StrongEpi.mk' fun X Y z hz u v sq ↦ by
    have : StrongEpi (F.inv.map f) := strongEpi_of_epi (F.inv.map f)
    let sq' : CommSq (F.inv.map u) (F.inv.map f) (F.inv.map z) (F.inv.map v) := sq.map F.inv
    exact ⟨⟨{
      l := F.inv.preimage sq'.lift
      fac_left := F.inv.map_injective (by simp)
      fac_right := F.inv.map_injective (by simp) }⟩⟩

private lemma eq_id_of_isIso_of_faithful {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful]
    (hD : ∀ {Y : D} (g : Y ⟶ Y), IsIso g → g = 𝟙 Y)
    {X : C} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  F.map_injective ((hD (F.map f) inferInstance).trans (F.map_id X).symm)

private lemma eq_id_of_mono_of_isEquivalence {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence]
    (hD : ∀ {Y : D} (g : Y ⟶ Y), Mono g → g = 𝟙 Y)
    {X : C} (f : X ⟶ X) [Mono f] : f = 𝟙 X :=
  F.map_injective ((hD (F.map f) inferInstance).trans (F.map_id X).symm)

private lemma eq_id_of_epi_of_isEquivalence {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence]
    (hD : ∀ {Y : D} (g : Y ⟶ Y), Epi g → g = 𝟙 Y)
    {X : C} (f : X ⟶ X) [Epi f] : f = 𝟙 X :=
  F.map_injective ((hD (F.map f) inferInstance).trans (F.map_id X).symm)

/-- Every hom-category `(a ⟶ b)` in `WalkingAdjunction` is skeletal. -/
theorem hom_skeletal : ∀ (a b : WalkingAdjunction), Skeletal (a ⟶ b)
  | .plus, .plus =>
    skeletal_of_functor_comp plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      TauCeti.AugmentedSimplexCategory.skeletal
  | .plus, .minus =>
    skeletal_of_functor_comp botSimplex botOrdinal botOrdinal_comp_botSimplex
      BotPreserving.skeletal
  | .minus, .plus =>
    skeletal_of_functor_comp topSimplex topOrdinal topOrdinal_comp_topSimplex
      TopPreserving.skeletal
  | .minus, .minus =>
    skeletal_of_functor_comp intervalSimplex intervalOrdinal
      intervalOrdinal_comp_intervalSimplex EndpointPreserving.skeletal

/-- Every 2-cell automorphism in `WalkingAdjunction` is the identity. -/
theorem eq_id_of_isIso :
    ∀ {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [IsIso α], α = 𝟙 p
  | .plus, .plus, _, α, _ =>
    eq_id_of_isIso_of_faithful plusOrdinal
      (fun g _ ↦ TauCeti.AugmentedSimplexCategory.eq_id_of_isIso g) α
  | .plus, .minus, _, α, _ =>
    eq_id_of_isIso_of_faithful botOrdinal (fun g _ ↦ BotPreserving.eq_id_of_isIso g) α
  | .minus, .plus, _, α, _ =>
    eq_id_of_isIso_of_faithful topOrdinal (fun g _ ↦ TopPreserving.eq_id_of_isIso g) α
  | .minus, .minus, _, α, _ =>
    eq_id_of_isIso_of_faithful intervalOrdinal
      (fun g _ ↦ EndpointPreserving.eq_id_of_isIso g) α

/-- Every 2-cell isomorphism in `WalkingAdjunction` is an equality transport `eqToHom`. -/
theorem eq_eqToHom_of_isIso {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [IsIso α] :
    ∃ h : p = q, α = eqToHom h := by
  have h : p = q := hom_skeletal a b ⟨asIso α⟩
  subst h
  exact ⟨rfl, eq_id_of_isIso α⟩

/-- Every monic 2-cell endomorphism in `WalkingAdjunction` is the identity. -/
theorem eq_id_of_mono :
    ∀ {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [Mono α], α = 𝟙 p
  | .plus, .plus, _, α, _ =>
    eq_id_of_mono_of_isEquivalence plusOrdinal
      (fun g _ ↦ TauCeti.AugmentedSimplexCategory.eq_id_of_mono g) α
  | .plus, .minus, _, α, _ =>
    eq_id_of_mono_of_isEquivalence botOrdinal (fun g _ ↦ BotPreserving.eq_id_of_mono g) α
  | .minus, .plus, _, α, _ =>
    eq_id_of_mono_of_isEquivalence topOrdinal (fun g _ ↦ TopPreserving.eq_id_of_mono g) α
  | .minus, .minus, _, α, _ =>
    eq_id_of_mono_of_isEquivalence intervalOrdinal
      (fun g _ ↦ EndpointPreserving.eq_id_of_mono g) α

/-- Every epic 2-cell endomorphism in `WalkingAdjunction` is the identity. -/
theorem eq_id_of_epi :
    ∀ {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [Epi α], α = 𝟙 p
  | .plus, .plus, _, α, _ =>
    eq_id_of_epi_of_isEquivalence plusOrdinal
      (fun g _ ↦ TauCeti.AugmentedSimplexCategory.eq_id_of_epi g) α
  | .plus, .minus, _, α, _ =>
    eq_id_of_epi_of_isEquivalence botOrdinal (fun g _ ↦ BotPreserving.eq_id_of_epi g) α
  | .minus, .plus, _, α, _ =>
    eq_id_of_epi_of_isEquivalence topOrdinal (fun g _ ↦ TopPreserving.eq_id_of_epi g) α
  | .minus, .minus, _, α, _ =>
    eq_id_of_epi_of_isEquivalence intervalOrdinal
      (fun g _ ↦ EndpointPreserving.eq_id_of_epi g) α

instance : ∀ (a b : WalkingAdjunction), StrongEpiCategory (a ⟶ b)
  | .plus, .plus => strongEpiCategory_of_isEquivalence plusSimplex
  | .plus, .minus => strongEpiCategory_of_isEquivalence botSimplex
  | .minus, .plus => strongEpiCategory_of_isEquivalence topSimplex
  | .minus, .minus => strongEpiCategory_of_isEquivalence intervalSimplex

instance : ∀ (a b : WalkingAdjunction), Limits.HasStrongEpiMonoFactorisations (a ⟶ b)
  | .plus, .plus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence plusSimplex
  | .plus, .minus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence botSimplex
  | .minus, .plus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence topSimplex
  | .minus, .minus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence intervalSimplex

/-- Any epi-mono factorization in `(a ⟶ b)` has intermediate object `Limits.image`. -/
theorem image_eq {a b : WalkingAdjunction} {p q r : a ⟶ b} {α : p ⟶ r} {e : p ⟶ q} [Epi e]
    {m : q ⟶ r} [Mono m] (fac : e ≫ m = α) : Limits.image α = q := by
  have := strongEpi_of_epi e
  exact hom_skeletal a b ⟨(Limits.image.isoStrongEpiMono e m fac).symm⟩

/-- In `(a ⟶ b)`, the monic factor of an epi-mono factorization equals `Limits.image.ι`. -/
theorem image_ι_eq {a b : WalkingAdjunction} {p r : a ⟶ b} {α : p ⟶ r}
    {e : p ⟶ Limits.image α} [Epi e] {m : Limits.image α ⟶ r} [Mono m]
    (fac : e ≫ m = α) : Limits.image.ι α = m := by
  have := strongEpi_of_epi e
  rw [← Limits.image.isoStrongEpiMono_hom_comp_ι e m fac,
    eq_id_of_isIso (Limits.image.isoStrongEpiMono e m fac).hom, Category.id_comp]

/-- In `(a ⟶ b)`, the epic factor of an epi-mono factorization equals `Limits.factorThruImage`. -/
theorem factorThruImage_eq {a b : WalkingAdjunction} {p r : a ⟶ b} {α : p ⟶ r}
    {e : p ⟶ Limits.image α} [Epi e] {m : Limits.image α ⟶ r} [Mono m]
    (fac : e ≫ m = α) : Limits.factorThruImage α = e := by
  rw [← cancel_mono m, fac, ← image_ι_eq fac, Limits.image.fac]

/-- Monomorphisms in `WalkingAdjunction` cannot decrease path length. -/
theorem length_le_of_mono :
    ∀ {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Mono α], p.length ≤ q.length
  | .plus, .plus, p, q, α, _ => by
    rw [← plusSimplex_obj_plusOrdinal_obj p, ← plusSimplex_obj_plusOrdinal_obj q,
      length_plusSimplex_obj, length_plusSimplex_obj]
    exact Nat.mul_le_mul_left 2 (TauCeti.AugmentedSimplexCategory.card_le_of_mono
      (plusOrdinal.map α))
  | .plus, .minus, p, q, α, _ => by
    have hp : botSimplex.obj (botOrdinal.obj p) = p :=
      Functor.congr_obj botOrdinal_comp_botSimplex p
    have hq : botSimplex.obj (botOrdinal.obj q) = q :=
      Functor.congr_obj botOrdinal_comp_botSimplex q
    rw [← hp, ← hq, length_botSimplex_obj, length_botSimplex_obj]
    have : Mono (botOrdinal.map α).hom := (BotPreserving.mono_iff_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_mono (botOrdinal.map α).hom
    omega
  | .minus, .plus, p, q, α, _ => by
    have hp : topSimplex.obj (topOrdinal.obj p) = p :=
      Functor.congr_obj topOrdinal_comp_topSimplex p
    have hq : topSimplex.obj (topOrdinal.obj q) = q :=
      Functor.congr_obj topOrdinal_comp_topSimplex q
    rw [← hp, ← hq, length_topSimplex_obj, length_topSimplex_obj]
    have : Mono (topOrdinal.map α).hom := (TopPreserving.mono_iff_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_mono (topOrdinal.map α).hom
    omega
  | .minus, .minus, p, q, α, _ => by
    rw [← intervalSimplex_obj_intervalOrdinal_obj p,
      ← intervalSimplex_obj_intervalOrdinal_obj q,
      length_intervalSimplex_obj, length_intervalSimplex_obj]
    have : Mono (intervalOrdinal.map α).hom :=
      (EndpointPreserving.mono_iff_hom _).mp inferInstance
    exact Nat.mul_le_mul_left 2 (_root_.SimplexCategory.len_le_of_mono (intervalOrdinal.map α).hom)

/-- Epimorphisms in `WalkingAdjunction` cannot increase path length. -/
theorem length_le_of_epi :
    ∀ {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Epi α], q.length ≤ p.length
  | .plus, .plus, p, q, α, _ => by
    rw [← plusSimplex_obj_plusOrdinal_obj p, ← plusSimplex_obj_plusOrdinal_obj q,
      length_plusSimplex_obj, length_plusSimplex_obj]
    exact Nat.mul_le_mul_left 2 (TauCeti.AugmentedSimplexCategory.card_le_of_epi
      (plusOrdinal.map α))
  | .plus, .minus, p, q, α, _ => by
    have hp : botSimplex.obj (botOrdinal.obj p) = p :=
      Functor.congr_obj botOrdinal_comp_botSimplex p
    have hq : botSimplex.obj (botOrdinal.obj q) = q :=
      Functor.congr_obj botOrdinal_comp_botSimplex q
    rw [← hp, ← hq, length_botSimplex_obj, length_botSimplex_obj]
    have : Epi (botOrdinal.map α).hom := (BotPreserving.epi_iff_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_epi (botOrdinal.map α).hom
    omega
  | .minus, .plus, p, q, α, _ => by
    have hp : topSimplex.obj (topOrdinal.obj p) = p :=
      Functor.congr_obj topOrdinal_comp_topSimplex p
    have hq : topSimplex.obj (topOrdinal.obj q) = q :=
      Functor.congr_obj topOrdinal_comp_topSimplex q
    rw [← hp, ← hq, length_topSimplex_obj, length_topSimplex_obj]
    have : Epi (topOrdinal.map α).hom := (TopPreserving.epi_iff_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_epi (topOrdinal.map α).hom
    omega
  | .minus, .minus, p, q, α, _ => by
    rw [← intervalSimplex_obj_intervalOrdinal_obj p,
      ← intervalSimplex_obj_intervalOrdinal_obj q,
      length_intervalSimplex_obj, length_intervalSimplex_obj]
    have : Epi (intervalOrdinal.map α).hom :=
      (EndpointPreserving.epi_iff_hom _).mp inferInstance
    exact Nat.mul_le_mul_left 2 (_root_.SimplexCategory.len_le_of_epi (intervalOrdinal.map α).hom)

/-! ### Exact characterizations of monomorphisms and epimorphisms -/

private lemma mono_of_heq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] {X Y : C} (f : X ⟶ Y)
    {U V : D} {g : U ⟶ V} [Mono g] (hU : F.obj X = U) (hV : F.obj Y = V)
    (h : F.map f ≍ g) : Mono f := by
  have : Mono (F.map f) := by
    rw [(conj_eqToHom_iff_heq _ _ hU hV).mpr h]
    infer_instance
  exact F.mono_of_mono_map this

private lemma epi_of_heq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] {X Y : C} (f : X ⟶ Y)
    {U V : D} {g : U ⟶ V} [Epi g] (hU : F.obj X = U) (hV : F.obj Y = V)
    (h : F.map f ≍ g) : Epi f := by
  have : Epi (F.map f) := by
    rw [(conj_eqToHom_iff_heq _ _ hU hV).mpr h]
    infer_instance
  exact F.epi_of_epi_map this

private lemma mono_whisker_unit_plus :
    ∀ {b : WalkingAdjunction} (l : WalkingAdjunction.plus ⟶ .plus)
      (r : WalkingAdjunction.plus ⟶ b), Mono ((l ◁ unit) ▷ r)
  | .plus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g l
    obtain ⟨k, rfl⟩ := eq_loopPow_f_g r
    cases hmk : m + k with
    | zero =>
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
      rw [Quiver.Path.loopPow_zero]
      have hnil : (Quiver.Path.nil : WalkingAdjunction.plus ⟶ .plus) =
          𝟙 WalkingAdjunction.plus := rfl
      rw [hnil]
      have hα : ((𝟙 WalkingAdjunction.plus ◁ unit) ▷ 𝟙 WalkingAdjunction.plus) =
          eqToHom (by simp) ≫ unit ≫ eqToHom (by simp) := by
        apply eq_of_heq
        simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
          Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
          eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
          heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
        rfl
      rw [hα]
      have : Mono (plusOrdinal.map unit) := by
        rw [plusOrdinal_map_unit]
        exact (TauCeti.AugmentedSimplexCategory.mono_iff_injective _).mpr fun a ↦ a.elim0
      have : Mono unit := plusOrdinal.mono_of_mono_map this
      infer_instance
    | succ n =>
      refine mono_of_heq plusOrdinal _ ?_ ?_ (plusOrdinal_map_unit_whiskered hmk)
      · refine plusOrdinal_obj_of_length ?_
        simp only [length_comp, length_id, length_fg_loopPow]
        omega
      · refine plusOrdinal_obj_of_length ?_
        simp only [length_comp, length_fg_loopPow, length_f, length_g]
        omega
  | .minus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g l
    obtain ⟨k, rfl⟩ := eq_loopPow_f_g_comp_f r
    refine mono_of_heq botOrdinal _ ?_ ?_ (botOrdinal_map_unit_whiskered m k)
    · rw [← botOrdinal_obj_loopPow_comp_f (m + k)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_f]
      omega
    · rw [← botOrdinal_obj_loopPow_comp_f (m + k + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega

private lemma mono_whisker_unit_minus :
    ∀ {b : WalkingAdjunction} (l : WalkingAdjunction.minus ⟶ .plus)
      (r : WalkingAdjunction.plus ⟶ b), Mono ((l ◁ unit) ▷ r)
  | .plus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_g_f_comp_g l
    obtain ⟨k, rfl⟩ := eq_loopPow_f_g r
    refine mono_of_heq topOrdinal _ ?_ ?_ (topOrdinal_map_unit_whiskered m k)
    · rw [← topOrdinal_obj_loopPow_comp_g (m + k)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_g]
      omega
    · rw [← topOrdinal_obj_loopPow_comp_g (m + k + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
  | .minus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_g_f_comp_g l
    obtain ⟨k, rfl⟩ := eq_loopPow_f_g_comp_f r
    refine mono_of_heq intervalOrdinal _ ?_ ?_ (intervalOrdinal_map_unit_whiskered m k)
    · rw [← intervalOrdinal_obj_loopPow (m + k + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← intervalOrdinal_obj_loopPow (m + k + 2)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega

/-- Every doubly whiskered unit is a monomorphism in its hom-category. -/
instance mono_whisker_unit :
    ∀ {a b : WalkingAdjunction} (l : a ⟶ plus) (r : plus ⟶ b), Mono ((l ◁ unit) ▷ r)
  | .plus, _, l, r => mono_whisker_unit_plus l r
  | .minus, _, l, r => mono_whisker_unit_minus l r

/-- The generating unit `unit` is a monomorphism in `(plus ⟶ plus)`. -/
instance : Mono unit := by
  have h : unit = eqToHom (by simp) ≫ ((𝟙 plus ◁ unit) ▷ 𝟙 plus) ≫ eqToHom (by simp) := by
    simp [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  rw [h]
  infer_instance

/-- Every elementary unit generator is a monomorphism. -/
theorem mono_of_unitGenerator {a b : WalkingAdjunction} {p q : a ⟶ b} {α : p ⟶ q}
    (hα : UnitGenerator a b α) : Mono α := by
  cases hα with
  | unit l r => infer_instance

private lemma epi_whisker_counit_plus :
    ∀ {b : WalkingAdjunction} (l : WalkingAdjunction.plus ⟶ .minus)
      (r : WalkingAdjunction.minus ⟶ b), Epi ((l ◁ counit) ▷ r)
  | .plus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g_comp_f l
    obtain ⟨k, rfl⟩ := eq_g_comp_loopPow_f_g r
    refine epi_of_heq plusOrdinal _ ?_ ?_ (plusOrdinal_map_counit_whiskered m k)
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_id, length_fg_loopPow, length_f, length_g]
      omega
  | .minus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g_comp_f l
    obtain ⟨k, rfl⟩ := eq_loopPow_g_f r
    refine epi_of_heq botOrdinal _ ?_ ?_ (botOrdinal_map_counit_whiskered m k)
    · rw [← botOrdinal_obj_loopPow_comp_f (m + k + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← botOrdinal_obj_loopPow_comp_f (m + k)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_f]
      omega

private lemma epi_whisker_counit_minus :
    ∀ {b : WalkingAdjunction} (l : WalkingAdjunction.minus ⟶ .minus)
      (r : WalkingAdjunction.minus ⟶ b), Epi ((l ◁ counit) ▷ r)
  | .plus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_g_f l
    obtain ⟨k, rfl⟩ := eq_loopPow_g_f_comp_g r
    refine epi_of_heq topOrdinal _ ?_ ?_ (topOrdinal_map_counit_whiskered m k)
    · rw [← topOrdinal_obj_loopPow_comp_g (m + k + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← topOrdinal_obj_loopPow_comp_g (m + k)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_g]
      omega
  | .minus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_g_f l
    obtain ⟨k, rfl⟩ := eq_loopPow_g_f r
    cases hmk : m + k with
    | zero =>
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
      rw [Quiver.Path.loopPow_zero]
      have hnil : (Quiver.Path.nil : WalkingAdjunction.minus ⟶ .minus) =
          𝟙 WalkingAdjunction.minus := rfl
      rw [hnil]
      have hα : ((𝟙 WalkingAdjunction.minus ◁ counit) ▷ 𝟙 WalkingAdjunction.minus) =
          eqToHom (by simp) ≫ counit ≫ eqToHom (by simp) := by
        apply eq_of_heq
        simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
          Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
          eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
          heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
        rfl
      rw [hα]
      have : Epi (intervalOrdinal.map counit) := by
        rw [intervalOrdinal_map_counit]
        infer_instance
      have : Epi counit := intervalOrdinal.epi_of_epi_map this
      infer_instance
    | succ n =>
      refine epi_of_heq intervalOrdinal _ ?_ ?_ (intervalOrdinal_map_counit_whiskered hmk)
      · rw [← intervalOrdinal_obj_loopPow (n + 2)]
        congr 1; apply WalkingAdjunctionQuiver.length_injective
        simp only [length_comp, length_gf_loopPow, length_f, length_g]
        omega
      · rw [← intervalOrdinal_obj_loopPow (n + 1)]
        congr 1; apply WalkingAdjunctionQuiver.length_injective
        simp only [length_comp, length_id, length_gf_loopPow]
        omega

/-- Every doubly whiskered counit is an epimorphism in its hom-category. -/
instance epi_whisker_counit :
    ∀ {a b : WalkingAdjunction} (l : a ⟶ minus) (r : minus ⟶ b), Epi ((l ◁ counit) ▷ r)
  | .plus, _, l, r => epi_whisker_counit_plus l r
  | .minus, _, l, r => epi_whisker_counit_minus l r

/-- The generating counit `counit` is an epimorphism in `(minus ⟶ minus)`. -/
instance : Epi counit := by
  have h : counit = eqToHom (by simp) ≫ ((𝟙 minus ◁ counit) ▷ 𝟙 minus) ≫ eqToHom (by simp) := by
    simp [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  rw [h]
  infer_instance

/-- Every elementary counit generator is an epimorphism. -/
theorem epi_of_counitGenerator {a b : WalkingAdjunction} {p q : a ⟶ b} {α : p ⟶ q}
    (hα : CounitGenerator a b α) : Epi α := by
  cases hα with
  | counit l r => infer_instance

private lemma eqToHom_mem {C : Type*} [Category* C] (P : MorphismProperty C) [P.IsMultiplicative]
    {X Y : C} (h : X = Y) : P (eqToHom h) := by
  subst h
  exact P.id_mem X

private lemma mem_closure_map_of_heq {C : Type*} [Category* C]
    {a b : WalkingAdjunction} {P : MorphismProperty (a ⟶ b)}
    (F : C ⥤ (a ⟶ b)) (G : (a ⟶ b) ⥤ C) (hcomp : G ⋙ F = 𝟭 (a ⟶ b))
    {p q : a ⟶ b} {α : p ⟶ q} (hα : P α)
    {X Y : C} {h : X ⟶ Y} (hX : G.obj p = X) (hY : G.obj q = Y) (hf : G.map α ≍ h) :
    P.multiplicativeClosure (F.map h) := by
  have hF : F.map h ≍ α :=
    (Functor.map_heq F hX.symm hY.symm hf.symm).trans (Functor.hcongr_hom hcomp α)
  have hp : F.obj X = p := (congrArg F.obj hX.symm).trans (Functor.congr_obj hcomp p)
  have hq : F.obj Y = q := (congrArg F.obj hY.symm).trans (Functor.congr_obj hcomp q)
  have heq : F.map h = eqToHom hp ≫ α ≫ eqToHom hq.symm :=
    (conj_eqToHom_iff_heq _ _ hp hq).mpr hF
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ (eqToHom_mem _ hp)
    (MorphismProperty.comp_mem _ _ _ (.of _ hα) (eqToHom_mem _ hq.symm))

private lemma mem_closure_of_isoCat {C : Type*} [Category* C]
    {a b : WalkingAdjunction} {P : MorphismProperty (a ⟶ b)}
    (F : C ⥤ (a ⟶ b)) (G : (a ⟶ b) ⥤ C) (hcomp : G ⋙ F = 𝟭 (a ⟶ b))
    {p q : a ⟶ b} {α : p ⟶ q} (hα : P.multiplicativeClosure (F.map (G.map α))) :
    P.multiplicativeClosure α := by
  have hp : p = F.obj (G.obj p) := (Functor.congr_obj hcomp p).symm
  have hq : q = F.obj (G.obj q) := (Functor.congr_obj hcomp q).symm
  have heq : α = eqToHom hp ≫ F.map (G.map α) ≫ eqToHom hq.symm :=
    (conj_eqToHom_iff_heq _ _ hp hq).mpr (Functor.hcongr_hom hcomp α).symm
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ (eqToHom_mem _ hp)
    (MorphismProperty.comp_mem _ _ _ hα (eqToHom_mem _ hq.symm))

private lemma bot_δ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) : BotPreserving.δ i ≍ BotPreserving.δ j := by
  subst h; congr 1; exact Fin.ext hij

private lemma bot_σ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) : BotPreserving.σ i ≍ BotPreserving.σ j := by
  subst h; congr 1; exact Fin.ext hij

private lemma top_δ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) : TopPreserving.δ i ≍ TopPreserving.δ j := by
  subst h; congr 1; exact Fin.ext hij

private lemma top_σ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) : TopPreserving.σ i ≍ TopPreserving.σ j := by
  subst h; congr 1; exact Fin.ext hij

private lemma endpoint_δ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) : EndpointPreserving.δ i ≍ EndpointPreserving.δ j := by
  subst h; congr 1; exact Fin.ext hij

private lemma aug_δ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 2)} {j : Fin (n + 2)}
    (hij : i.val = j.val) :
    _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.δ i) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.δ j) := by
  subst h; congr 2; exact Fin.ext hij

private lemma aug_σ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) :
    _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.σ i) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.σ j) := by
  subst h; congr 2; exact Fin.ext hij

private lemma mem_unitClosure_of_mono_plus_plus {p q : WalkingAdjunction.plus ⟶ .plus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator plus plus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex ?_
  let motive : MorphismProperty _root_.AugmentedSimplexCategory :=
    fun {X Y} h ↦ (UnitGenerator plus plus).multiplicativeClosure (plusSimplex.map h)
  refine TauCeti.AugmentedSimplexCategory.mono_induction (motive := motive)
    (fun X ↦ ?_) ?_ (fun {X n} h i hh ↦ ?_) (plusOrdinal.map α)
  · dsimp only [motive]; rw [plusSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]
    refine mem_closure_map_of_heq plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      (.unit (𝟙 plus) (𝟙 plus)) ?_ ?_ ?_
    · rw [Strict.id_comp, Strict.comp_id, plusOrdinal_obj_id]
    · rw [Strict.id_comp, Strict.comp_id]
      exact (congrArg plusOrdinal.obj (WalkingAdjunctionQuiver.length_injective _ _
        (by simp [length_comp]))).trans (plusOrdinal_obj_loopPow_succ 0)
    · simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
        Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Functor.map_comp,
        eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      exact heq_of_eq plusOrdinal_map_unit
  · dsimp only [motive]
    have hcomp : plusSimplex.map (h ≫ _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ i)) =
        plusSimplex.map h ≫ plusSimplex.map (_root_.AugmentedSimplexCategory.inclusion.map
          (_root_.SimplexCategory.δ i)) :=
      plusSimplex.map_comp _ _
    rw [hcomp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    have hmn : (n + 1 - i.val) + i.val = n + 1 := by omega
    refine mem_closure_map_of_heq plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      (.unit ((f ≫ g).loopPow (n + 1 - i.val)) ((f ≫ g).loopPow i.val)) ?_ ?_ ?_
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_id, length_fg_loopPow]
      omega
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · exact (plusOrdinal_map_unit_whiskered hmn).trans (aug_δ_heq rfl rfl)

private lemma mem_unitClosure_of_mono_plus_minus {p q : WalkingAdjunction.plus ⟶ .minus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator plus minus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat botSimplex botOrdinal botOrdinal_comp_botSimplex ?_
  let motive : MorphismProperty BotPreserving :=
    fun {X Y} h ↦ (UnitGenerator plus minus).multiplicativeClosure (botSimplex.map h)
  refine BotPreserving.mono_induction (motive := motive)
    (fun X ↦ ?_) (fun {X n} h i hh ↦ ?_) (botOrdinal.map α)
  · dsimp only [motive]; rw [botSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [botSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    refine mem_closure_map_of_heq botSimplex botOrdinal botOrdinal_comp_botSimplex
      (.unit ((f ≫ g).loopPow (n - i.val)) ((f ≫ g).loopPow i.val ≫ f)) ?_ ?_ ?_
    · rw [← botOrdinal_obj_loopPow_comp_f n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_f]
      omega
    · rw [← botOrdinal_obj_loopPow_comp_f (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · exact (botOrdinal_map_unit_whiskered (n - i.val) i.val).trans (bot_δ_heq (by omega) rfl)

private lemma mem_unitClosure_of_mono_minus_plus {p q : WalkingAdjunction.minus ⟶ .plus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator minus plus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat topSimplex topOrdinal topOrdinal_comp_topSimplex ?_
  let motive : MorphismProperty TopPreserving :=
    fun {X Y} h ↦ (UnitGenerator minus plus).multiplicativeClosure (topSimplex.map h)
  refine TopPreserving.mono_induction (motive := motive)
    (fun X ↦ ?_) (fun {X n} h i hh ↦ ?_) (topOrdinal.map α)
  · dsimp only [motive]; rw [topSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [topSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    refine mem_closure_map_of_heq topSimplex topOrdinal topOrdinal_comp_topSimplex
      (.unit ((g ≫ f).loopPow (n - i.val) ≫ g) ((f ≫ g).loopPow i.val)) ?_ ?_ ?_
    · rw [← topOrdinal_obj_loopPow_comp_g n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_g]
      omega
    · rw [← topOrdinal_obj_loopPow_comp_g (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · exact (topOrdinal_map_unit_whiskered (n - i.val) i.val).trans (top_δ_heq (by omega) rfl)

private lemma mem_unitClosure_of_mono_minus_minus {p q : WalkingAdjunction.minus ⟶ .minus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator minus minus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat intervalSimplex intervalOrdinal
    intervalOrdinal_comp_intervalSimplex ?_
  let motive : MorphismProperty EndpointPreserving :=
    fun {X Y} h ↦ (UnitGenerator minus minus).multiplicativeClosure (intervalSimplex.map h)
  refine EndpointPreserving.mono_induction (motive := motive)
    (fun X ↦ ?_) (fun {X n} h i hh ↦ ?_) (intervalOrdinal.map α)
  · dsimp only [motive]; rw [intervalSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [intervalSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    refine mem_closure_map_of_heq intervalSimplex intervalOrdinal
      intervalOrdinal_comp_intervalSimplex
      (.unit ((g ≫ f).loopPow (n - i.val) ≫ g) ((f ≫ g).loopPow i.val ≫ f)) ?_ ?_ ?_
    · rw [← intervalOrdinal_obj_loopPow (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← intervalOrdinal_obj_loopPow (n + 2)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · exact (intervalOrdinal_map_unit_whiskered (n - i.val) i.val).trans
        (endpoint_δ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_plus_plus {p q : WalkingAdjunction.plus ⟶ .plus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator plus plus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex ?_
  let motive : MorphismProperty _root_.AugmentedSimplexCategory :=
    fun {X Y} h ↦ (CounitGenerator plus plus).multiplicativeClosure (plusSimplex.map h)
  refine TauCeti.AugmentedSimplexCategory.epi_induction (motive := motive)
    (fun X ↦ ?_) (fun {n Y} h i hh ↦ ?_) (plusOrdinal.map α)
  · dsimp only [motive]; rw [plusSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]
    have hcomp : plusSimplex.map (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ i) ≫ h) =
        plusSimplex.map (_root_.AugmentedSimplexCategory.inclusion.map
          (_root_.SimplexCategory.σ i)) ≫ plusSimplex.map h :=
      plusSimplex.map_comp _ _
    rw [hcomp]
    refine MorphismProperty.comp_mem _ _ _ ?_ hh
    refine mem_closure_map_of_heq plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      (.counit ((f ≫ g).loopPow (n - i.val) ≫ f) (g ≫ (f ≫ g).loopPow i.val)) ?_ ?_ ?_
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_id, length_fg_loopPow, length_f, length_g]
      omega
    · exact (plusOrdinal_map_counit_whiskered (n - i.val) i.val).trans
        (aug_σ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_plus_minus {p q : WalkingAdjunction.plus ⟶ .minus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator plus minus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat botSimplex botOrdinal botOrdinal_comp_botSimplex ?_
  let motive : MorphismProperty BotPreserving :=
    fun {X Y} h ↦ (CounitGenerator plus minus).multiplicativeClosure (botSimplex.map h)
  refine BotPreserving.epi_induction (motive := motive)
    (fun X ↦ ?_) (fun {n Y} h i hh ↦ ?_) (botOrdinal.map α)
  · dsimp only [motive]; rw [botSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [botSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ ?_ hh
    refine mem_closure_map_of_heq botSimplex botOrdinal botOrdinal_comp_botSimplex
      (.counit ((f ≫ g).loopPow (n - i.val) ≫ f) ((g ≫ f).loopPow i.val)) ?_ ?_ ?_
    · rw [← botOrdinal_obj_loopPow_comp_f (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← botOrdinal_obj_loopPow_comp_f n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_f]
      omega
    · exact (botOrdinal_map_counit_whiskered (n - i.val) i.val).trans (bot_σ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_minus_plus {p q : WalkingAdjunction.minus ⟶ .plus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator minus plus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat topSimplex topOrdinal topOrdinal_comp_topSimplex ?_
  let motive : MorphismProperty TopPreserving :=
    fun {X Y} h ↦ (CounitGenerator minus plus).multiplicativeClosure (topSimplex.map h)
  refine TopPreserving.epi_induction (motive := motive)
    (fun X ↦ ?_) (fun {n Y} h i hh ↦ ?_) (topOrdinal.map α)
  · dsimp only [motive]; rw [topSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [topSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ ?_ hh
    refine mem_closure_map_of_heq topSimplex topOrdinal topOrdinal_comp_topSimplex
      (.counit ((g ≫ f).loopPow (n - i.val)) ((g ≫ f).loopPow i.val ≫ g)) ?_ ?_ ?_
    · rw [← topOrdinal_obj_loopPow_comp_g (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← topOrdinal_obj_loopPow_comp_g n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_g]
      omega
    · exact (topOrdinal_map_counit_whiskered (n - i.val) i.val).trans (top_σ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_minus_minus {p q : WalkingAdjunction.minus ⟶ .minus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator minus minus).multiplicativeClosure α := by
  refine mem_closure_of_isoCat intervalSimplex intervalOrdinal
    intervalOrdinal_comp_intervalSimplex ?_
  let motive : MorphismProperty EndpointPreserving :=
    fun {X Y} h ↦ (CounitGenerator minus minus).multiplicativeClosure (intervalSimplex.map h)
  refine EndpointPreserving.epi_induction (motive := motive)
    (fun X ↦ ?_) (fun {n Y} h i hh ↦ ?_) (intervalOrdinal.map α)
  · dsimp only [motive]; rw [intervalSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [intervalSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ ?_ hh
    cases n with
    | zero =>
      have hi : EndpointPreserving.σ i = EndpointPreserving.toZero (EndpointPreserving.mk 1) :=
        Subsingleton.elim _ _
      rw [hi]
      refine mem_closure_map_of_heq intervalSimplex intervalOrdinal
        intervalOrdinal_comp_intervalSimplex
        (.counit (𝟙 minus) (𝟙 minus)) ?_ ?_ ?_
      · rw [Strict.id_comp, Strict.comp_id, ← intervalOrdinal_obj_loopPow 1]
        congr 1; apply WalkingAdjunctionQuiver.length_injective
        simp only [length_comp, length_gf_loopPow, length_g, length_f]
      · rw [Strict.id_comp, Strict.comp_id, intervalOrdinal_obj_id]
      · simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
          Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Functor.map_comp,
          eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, intervalOrdinal_map_counit]
        rfl
    | succ k =>
      have hmk : (k + 1 - i.val) + i.val = k + 1 := by omega
      refine mem_closure_map_of_heq intervalSimplex intervalOrdinal
        intervalOrdinal_comp_intervalSimplex
        (.counit ((g ≫ f).loopPow (k + 1 - i.val)) ((g ≫ f).loopPow i.val)) ?_ ?_ ?_
      · rw [← intervalOrdinal_obj_loopPow (k + 2)]
        congr 1; apply WalkingAdjunctionQuiver.length_injective
        simp only [length_comp, length_gf_loopPow, length_f, length_g]
        omega
      · rw [← intervalOrdinal_obj_loopPow (k + 1)]
        congr 1; apply WalkingAdjunctionQuiver.length_injective
        simp only [length_comp, length_id, length_gf_loopPow]
        omega
      · simpa [Fin.eta] using intervalOrdinal_map_counit_whiskered hmk

private lemma mem_unitClosure_of_mono :
    ∀ {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Mono α],
      (UnitGenerator a b).multiplicativeClosure α
  | .plus, .plus, _, _, α, _ => mem_unitClosure_of_mono_plus_plus α
  | .plus, .minus, _, _, α, _ => mem_unitClosure_of_mono_plus_minus α
  | .minus, .plus, _, _, α, _ => mem_unitClosure_of_mono_minus_plus α
  | .minus, .minus, _, _, α, _ => mem_unitClosure_of_mono_minus_minus α

private lemma mem_counitClosure_of_epi :
    ∀ {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Epi α],
      (CounitGenerator a b).multiplicativeClosure α
  | .plus, .plus, _, _, α, _ => mem_counitClosure_of_epi_plus_plus α
  | .plus, .minus, _, _, α, _ => mem_counitClosure_of_epi_plus_minus α
  | .minus, .plus, _, _, α, _ => mem_counitClosure_of_epi_minus_plus α
  | .minus, .minus, _, _, α, _ => mem_counitClosure_of_epi_minus_minus α

/-- Monomorphisms in a hom-category `(a ⟶ b)` of `WalkingAdjunction` are precisely
composites of doubly whiskered units. -/
theorem mono_iff_mem_unitGenerator_multiplicativeClosure
    {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    Mono α ↔ (UnitGenerator a b).multiplicativeClosure α := by
  constructor
  · intro _
    exact mem_unitClosure_of_mono α
  · intro hα
    have hle : (UnitGenerator a b).multiplicativeClosure ≤
        MorphismProperty.monomorphisms (a ⟶ b) :=
      (MorphismProperty.multiplicativeClosure_le_iff _ _).mpr
        (fun _ _ _ h ↦ mono_of_unitGenerator h)
    exact hle α hα

/-- Epimorphisms in a hom-category `(a ⟶ b)` of `WalkingAdjunction` are precisely
composites of doubly whiskered counits. -/
theorem epi_iff_mem_counitGenerator_multiplicativeClosure
    {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    Epi α ↔ (CounitGenerator a b).multiplicativeClosure α := by
  constructor
  · intro _
    exact mem_counitClosure_of_epi α
  · intro hα
    have hle : (CounitGenerator a b).multiplicativeClosure ≤
        MorphismProperty.epimorphisms (a ⟶ b) :=
      (MorphismProperty.multiplicativeClosure_le_iff _ _).mpr
        (fun _ _ _ h ↦ epi_of_counitGenerator h)
    exact hle α hα

/-! ### Normal-form factorization and uniqueness -/

/-- Every 2-cell in `WalkingAdjunction` factors as a composite of doubly whiskered counits
followed by a composite of doubly whiskered units. -/
theorem exists_normalForm {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    ∃ (r : a ⟶ b) (e : p ⟶ r) (m : r ⟶ q),
      (CounitGenerator a b).multiplicativeClosure e ∧
      (UnitGenerator a b).multiplicativeClosure m ∧
      e ≫ m = α :=
  ⟨Limits.image α, Limits.factorThruImage α, Limits.image.ι α,
    (epi_iff_mem_counitGenerator_multiplicativeClosure _).mp inferInstance,
    (mono_iff_mem_unitGenerator_multiplicativeClosure _).mp inferInstance,
    Limits.image.fac α⟩

/-- Epi-mono factorizations in `(a ⟶ b)` are unique up to equality of the intermediate object
(which collapses the connecting isomorphism to `eqToHom`). -/
theorem epi_mono_factorization_unique {a b : WalkingAdjunction} {p q r₁ r₂ : a ⟶ b}
    {α : p ⟶ q}
    {e₁ : p ⟶ r₁} [Epi e₁] {m₁ : r₁ ⟶ q} [Mono m₁] (h₁ : e₁ ≫ m₁ = α)
    {e₂ : p ⟶ r₂} [Epi e₂] {m₂ : r₂ ⟶ q} [Mono m₂] (h₂ : e₂ ≫ m₂ = α) :
    ∃ hr : r₁ = r₂, e₁ ≫ eqToHom hr = e₂ ∧ eqToHom hr.symm ≫ m₁ = m₂ := by
  have hr : r₁ = r₂ := (image_eq h₁).symm.trans (image_eq h₂)
  subst hr
  refine ⟨rfl, ?_, ?_⟩
  · have himg : Limits.image α = r₁ := image_eq h₁
    subst himg
    simp only [← factorThruImage_eq h₁, ← factorThruImage_eq h₂, eqToHom_refl, Category.comp_id]
  · have himg : Limits.image α = r₁ := image_eq h₁
    subst himg
    simp only [← image_ι_eq h₁, ← image_ι_eq h₂, eqToHom_refl, Category.id_comp]

/-- The Schanuel–Street counit-then-unit normal form of a 2-cell in `WalkingAdjunction`
is unique. -/
theorem normalForm_unique {a b : WalkingAdjunction} {p q r₁ r₂ : a ⟶ b} {α : p ⟶ q}
    {e₁ : p ⟶ r₁} {m₁ : r₁ ⟶ q} (he₁ : (CounitGenerator a b).multiplicativeClosure e₁)
    (hm₁ : (UnitGenerator a b).multiplicativeClosure m₁) (h₁ : e₁ ≫ m₁ = α)
    {e₂ : p ⟶ r₂} {m₂ : r₂ ⟶ q} (he₂ : (CounitGenerator a b).multiplicativeClosure e₂)
    (hm₂ : (UnitGenerator a b).multiplicativeClosure m₂) (h₂ : e₂ ≫ m₂ = α) :
    ∃ hr : r₁ = r₂, e₁ ≫ eqToHom hr = e₂ ∧ eqToHom hr.symm ≫ m₁ = m₂ := by
  have : Epi e₁ := (epi_iff_mem_counitGenerator_multiplicativeClosure e₁).mpr he₁
  have : Mono m₁ := (mono_iff_mem_unitGenerator_multiplicativeClosure m₁).mpr hm₁
  have : Epi e₂ := (epi_iff_mem_counitGenerator_multiplicativeClosure e₂).mpr he₂
  have : Mono m₂ := (mono_iff_mem_unitGenerator_multiplicativeClosure m₂).mpr hm₂
  exact epi_mono_factorization_unique h₁ h₂

/-- The generating unit is not an epimorphism in `(plus ⟶ plus)`. -/
theorem not_epi_unit : ¬ Epi unit := by
  intro _
  have hlen := length_le_of_epi unit
  have h0 : Quiver.Path.length (𝟙 WalkingAdjunction.plus) = 0 := rfl
  have h2 : Quiver.Path.length (f ≫ g) = 2 := rfl
  omega

/-- The generating counit is not a monomorphism in `(minus ⟶ minus)`. -/
theorem not_mono_counit : ¬ Mono counit := by
  intro _
  have hlen := length_le_of_mono counit
  have h0 : Quiver.Path.length (𝟙 WalkingAdjunction.minus) = 0 := rfl
  have h2 : Quiver.Path.length (g ≫ f) = 2 := rfl
  omega

end

end TauCeti.WalkingAdjunction
