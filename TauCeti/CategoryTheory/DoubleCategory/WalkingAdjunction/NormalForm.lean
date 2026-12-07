/-
Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Images
public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Factorization
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Interval
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.MorphismProperty.MultiplicativeClosure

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

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

open CategoryTheory Opposite Bicategory Simplicial TauCeti.SimplexCategory

namespace TauCeti.WalkingAdjunction

public section

/-! ### Path decompositions and ordinal-action formulas for negative and interval cells -/

private lemma plusOrdinal_obj_loopPow_succ (n : ℕ) :
    plusOrdinal.obj ((f ≫ g).loopPow (n + 1)) =
      _root_.AugmentedSimplexCategory.inclusion.obj ⦋n⦌ := by
  rw [plusOrdinal_obj_loopPow, TauCeti.AugmentedSimplexCategory.ofCard_succ]
  -- The augmented inclusion sends an object to WithInitial.of.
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
  -- The augmented inclusion sends an object to WithInitial.of, also under op.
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
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
      rfl
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f_comp_g,
        swapPath_loopPow_f_g_comp_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
      rfl
    · refine (dualCell_whiskerLeft_whiskerRight_heq _ unit _).trans ?_
      rw [dualCell_unit, swapPath_loopPow_g_f_comp_g, swapPath_loopPow_f_g_comp_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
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
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f, swapPath_id]
      exact congrArg (_ ≫ ·) (swapPath_loopPow_g_f b)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f, swapPath_comp, swapPath_g, swapPath_f]
      exact congrArg (_ ≫ ·) (swapPath_loopPow_g_f b)
    · refine (dualCell_whiskerLeft_whiskerRight_heq _ counit _).trans ?_
      rw [dualCell_counit, swapPath_loopPow_g_f, swapPath_loopPow_g_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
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

/-- Every hom-category `(a ⟶ b)` in `WalkingAdjunction` is skeletal. -/
theorem hom_skeletal : ∀ (a b : WalkingAdjunction), Skeletal (a ⟶ b)
  | .plus, .plus =>
    Functor.skeletal_of_comp_eq_id plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      TauCeti.AugmentedSimplexCategory.skeletal
  | .plus, .minus =>
    Functor.skeletal_of_comp_eq_id botSimplex botOrdinal botOrdinal_comp_botSimplex
      BotPreserving.skeletal
  | .minus, .plus =>
    Functor.skeletal_of_comp_eq_id topSimplex topOrdinal topOrdinal_comp_topSimplex
      TopPreserving.skeletal
  | .minus, .minus =>
    Functor.skeletal_of_comp_eq_id intervalSimplex intervalOrdinal
      intervalOrdinal_comp_intervalSimplex EndpointPreserving.skeletal

/-- Every 2-cell automorphism in `WalkingAdjunction` is the identity. -/
theorem eq_id_of_isIso :
    ∀ {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [IsIso α], α = 𝟙 p
  | .plus, .plus, _, α, _ =>
    plusOrdinal.map_injective
      (by simpa using TauCeti.AugmentedSimplexCategory.eq_id_of_isIso (plusOrdinal.map α))
  | .plus, .minus, _, α, _ =>
    botOrdinal.map_injective (by simpa using BotPreserving.eq_id_of_isIso (botOrdinal.map α))
  | .minus, .plus, _, α, _ =>
    topOrdinal.map_injective (by simpa using TopPreserving.eq_id_of_isIso (topOrdinal.map α))
  | .minus, .minus, _, α, _ =>
    intervalOrdinal.map_injective
      (by simpa using EndpointPreserving.eq_id_of_isIso (intervalOrdinal.map α))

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
    plusOrdinal.map_injective
      (by simpa using TauCeti.AugmentedSimplexCategory.eq_id_of_mono (plusOrdinal.map α))
  | .plus, .minus, _, α, _ =>
    botOrdinal.map_injective (by simpa using BotPreserving.eq_id_of_mono (botOrdinal.map α))
  | .minus, .plus, _, α, _ =>
    topOrdinal.map_injective (by simpa using TopPreserving.eq_id_of_mono (topOrdinal.map α))
  | .minus, .minus, _, α, _ =>
    intervalOrdinal.map_injective
      (by simpa using EndpointPreserving.eq_id_of_mono (intervalOrdinal.map α))

/-- Every epic 2-cell endomorphism in `WalkingAdjunction` is the identity. -/
theorem eq_id_of_epi :
    ∀ {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [Epi α], α = 𝟙 p
  | .plus, .plus, _, α, _ =>
    plusOrdinal.map_injective
      (by simpa using TauCeti.AugmentedSimplexCategory.eq_id_of_epi (plusOrdinal.map α))
  | .plus, .minus, _, α, _ =>
    botOrdinal.map_injective (by simpa using BotPreserving.eq_id_of_epi (botOrdinal.map α))
  | .minus, .plus, _, α, _ =>
    topOrdinal.map_injective (by simpa using TopPreserving.eq_id_of_epi (topOrdinal.map α))
  | .minus, .minus, _, α, _ =>
    intervalOrdinal.map_injective
      (by simpa using EndpointPreserving.eq_id_of_epi (intervalOrdinal.map α))

instance : ∀ (a b : WalkingAdjunction), StrongEpiCategory (a ⟶ b)
  | .plus, .plus => ⟨fun f _ ↦ (plusSimplex.inv.strongEpi_map_iff_strongEpi_of_isEquivalence f).mp
      (strongEpi_of_epi _)⟩
  | .plus, .minus => ⟨fun f _ ↦ (botSimplex.inv.strongEpi_map_iff_strongEpi_of_isEquivalence f).mp
      (strongEpi_of_epi _)⟩
  | .minus, .plus => ⟨fun f _ ↦ (topSimplex.inv.strongEpi_map_iff_strongEpi_of_isEquivalence f).mp
      (strongEpi_of_epi _)⟩
  | .minus, .minus =>
      ⟨fun f _ ↦ (intervalSimplex.inv.strongEpi_map_iff_strongEpi_of_isEquivalence f).mp
      (strongEpi_of_epi _)⟩

instance : ∀ (a b : WalkingAdjunction), Limits.HasStrongEpiMonoFactorisations (a ⟶ b)
  | .plus, .plus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence plusSimplex
  | .plus, .minus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence botSimplex
  | .minus, .plus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence topSimplex
  | .minus, .minus => Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence intervalSimplex

/-- Monomorphisms in `WalkingAdjunction` cannot decrease path length. -/
theorem length_le_of_mono :
    ∀ {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Mono α], p.length ≤ q.length
  | .plus, .plus, p, q, α, _ => by
    rw [← plusSimplex_obj_plusOrdinal_obj p, ← plusSimplex_obj_plusOrdinal_obj q,
      length_plusSimplex_obj, length_plusSimplex_obj]
    exact Nat.mul_le_mul_left 2 (TauCeti.AugmentedSimplexCategory.card_le_of_mono
      (plusOrdinal.map α))
  | .plus, .minus, p, q, α, _ => by
    rw [← botSimplex_obj_botOrdinal_obj p, ← botSimplex_obj_botOrdinal_obj q,
      length_botSimplex_obj, length_botSimplex_obj]
    have : Mono (botOrdinal.map α).hom := (BotPreserving.mono_iff_mono_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_mono (botOrdinal.map α).hom
    omega
  | .minus, .plus, p, q, α, _ => by
    rw [← topSimplex_obj_topOrdinal_obj p, ← topSimplex_obj_topOrdinal_obj q,
      length_topSimplex_obj, length_topSimplex_obj]
    have : Mono (topOrdinal.map α).hom := (TopPreserving.mono_iff_mono_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_mono (topOrdinal.map α).hom
    omega
  | .minus, .minus, p, q, α, _ => by
    rw [← intervalSimplex_obj_intervalOrdinal_obj p,
      ← intervalSimplex_obj_intervalOrdinal_obj q,
      length_intervalSimplex_obj, length_intervalSimplex_obj]
    have : Mono (intervalOrdinal.map α).hom :=
      (EndpointPreserving.mono_iff_mono_hom _).mp inferInstance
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
    rw [← botSimplex_obj_botOrdinal_obj p, ← botSimplex_obj_botOrdinal_obj q,
      length_botSimplex_obj, length_botSimplex_obj]
    have : Epi (botOrdinal.map α).hom := (BotPreserving.epi_iff_epi_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_epi (botOrdinal.map α).hom
    omega
  | .minus, .plus, p, q, α, _ => by
    rw [← topSimplex_obj_topOrdinal_obj p, ← topSimplex_obj_topOrdinal_obj q,
      length_topSimplex_obj, length_topSimplex_obj]
    have : Epi (topOrdinal.map α).hom := (TopPreserving.epi_iff_epi_hom _).mp inferInstance
    have hlen := _root_.SimplexCategory.len_le_of_epi (topOrdinal.map α).hom
    omega
  | .minus, .minus, p, q, α, _ => by
    rw [← intervalSimplex_obj_intervalOrdinal_obj p,
      ← intervalSimplex_obj_intervalOrdinal_obj q,
      length_intervalSimplex_obj, length_intervalSimplex_obj]
    have : Epi (intervalOrdinal.map α).hom :=
      (EndpointPreserving.epi_iff_epi_hom _).mp inferInstance
    exact Nat.mul_le_mul_left 2 (_root_.SimplexCategory.len_le_of_epi (intervalOrdinal.map α).hom)

/-! ### Exact characterizations of monomorphisms and epimorphisms -/

/-- The generating unit `unit` is a monomorphism in `(plus ⟶ plus)`. -/
instance : Mono unit := by
  have : Mono (plusOrdinal.map unit) := by
    rw [plusOrdinal_map_unit]
    exact (TauCeti.AugmentedSimplexCategory.mono_iff_injective _).mpr fun a ↦ a.elim0
  exact plusOrdinal.mono_of_mono_map this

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
      -- The identity path in the free path category is Path.nil.
      have hnil : (Quiver.Path.nil : WalkingAdjunction.plus ⟶ .plus) =
          𝟙 WalkingAdjunction.plus := rfl
      rw [hnil]
      rw [id_whisker_unit_whisker_id]
      infer_instance
    | succ n =>
      refine Functor.mono_of_map_heq plusOrdinal _ ?_ ?_ (plusOrdinal_map_unit_whiskered hmk)
      · refine plusOrdinal_obj_of_length ?_
        simp only [length_comp, length_id, length_fg_loopPow]
        omega
      · refine plusOrdinal_obj_of_length ?_
        simp only [length_comp, length_fg_loopPow, length_f, length_g]
        omega
  | .minus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g l
    obtain ⟨k, rfl⟩ := eq_loopPow_f_g_comp_f r
    refine Functor.mono_of_map_heq botOrdinal _ ?_ ?_ (botOrdinal_map_unit_whiskered m k)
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
    refine Functor.mono_of_map_heq topOrdinal _ ?_ ?_ (topOrdinal_map_unit_whiskered m k)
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
    refine Functor.mono_of_map_heq intervalOrdinal _ ?_ ?_ (intervalOrdinal_map_unit_whiskered m k)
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

/-- Every elementary unit generator is a monomorphism. -/
theorem mono_of_unitGenerator {a b : WalkingAdjunction} {p q : a ⟶ b} {α : p ⟶ q}
    (hα : UnitGenerator a b α) : Mono α := by
  cases hα with
  | unit l r => infer_instance

/-- The generating counit `counit` is an epimorphism in `(minus ⟶ minus)`. -/
instance : Epi counit := by
  have : Epi (intervalOrdinal.map counit) := by
    rw [intervalOrdinal_map_counit]
    infer_instance
  exact intervalOrdinal.epi_of_epi_map this

private lemma epi_whisker_counit_plus :
    ∀ {b : WalkingAdjunction} (l : WalkingAdjunction.plus ⟶ .minus)
      (r : WalkingAdjunction.minus ⟶ b), Epi ((l ◁ counit) ▷ r)
  | .plus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g_comp_f l
    obtain ⟨k, rfl⟩ := eq_g_comp_loopPow_f_g r
    refine Functor.epi_of_map_heq plusOrdinal _ ?_ ?_ (plusOrdinal_map_counit_whiskered m k)
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_id, length_fg_loopPow, length_f, length_g]
      omega
  | .minus, l, r => by
    obtain ⟨m, rfl⟩ := eq_loopPow_f_g_comp_f l
    obtain ⟨k, rfl⟩ := eq_loopPow_g_f r
    refine Functor.epi_of_map_heq botOrdinal _ ?_ ?_ (botOrdinal_map_counit_whiskered m k)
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
    refine Functor.epi_of_map_heq topOrdinal _ ?_ ?_ (topOrdinal_map_counit_whiskered m k)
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
      -- The identity path in the free path category is Path.nil.
      have hnil : (Quiver.Path.nil : WalkingAdjunction.minus ⟶ .minus) =
          𝟙 WalkingAdjunction.minus := rfl
      rw [hnil]
      rw [id_whisker_counit_whisker_id]
      infer_instance
    | succ n =>
      refine Functor.epi_of_map_heq intervalOrdinal _ ?_ ?_
        (intervalOrdinal_map_counit_whiskered hmk)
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

/-- Every elementary counit generator is an epimorphism. -/
theorem epi_of_counitGenerator {a b : WalkingAdjunction} {p q : a ⟶ b} {α : p ⟶ q}
    (hα : CounitGenerator a b α) : Epi α := by
  cases hα with
  | counit l r => infer_instance

private lemma mem_unitClosure_of_mono_plus_plus {p q : WalkingAdjunction.plus ⟶ .plus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator plus plus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _
    plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex ?_
  let motive : MorphismProperty _root_.AugmentedSimplexCategory :=
    fun {X Y} h ↦ (UnitGenerator plus plus).multiplicativeClosure (plusSimplex.map h)
  refine TauCeti.AugmentedSimplexCategory.mono_induction (motive := motive)
    (fun X ↦ ?_) ?_ (fun {X n} h i hh ↦ ?_) (plusOrdinal.map α)
  · dsimp only [motive]; rw [plusSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      (.unit (𝟙 plus) (𝟙 plus)) ?_ ?_ ?_
    · rw [Strict.id_comp, Strict.comp_id, plusOrdinal_obj_id]
    · rw [Strict.id_comp, Strict.comp_id]
      exact (congrArg plusOrdinal.obj (WalkingAdjunctionQuiver.length_injective _ _
        (by simp [length_comp]))).trans (plusOrdinal_obj_loopPow_succ 0)
    · rw [id_whisker_unit_whisker_id]
      simp only [Functor.map_comp, eqToHom_map,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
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
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      (.unit ((f ≫ g).loopPow (n + 1 - i.val)) ((f ≫ g).loopPow i.val)) ?_ ?_ ?_
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_id, length_fg_loopPow]
      omega
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · exact (plusOrdinal_map_unit_whiskered hmn).trans
        (TauCeti.AugmentedSimplexCategory.inclusion_map_δ_heq rfl rfl)

private lemma mem_unitClosure_of_mono_plus_minus {p q : WalkingAdjunction.plus ⟶ .minus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator plus minus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _
    botSimplex botOrdinal botOrdinal_comp_botSimplex ?_
  let motive : MorphismProperty BotPreserving :=
    fun {X Y} h ↦ (UnitGenerator plus minus).multiplicativeClosure (botSimplex.map h)
  refine BotPreserving.mono_induction (motive := motive)
    (fun X ↦ ?_) (fun {X n} h i hh ↦ ?_) (botOrdinal.map α)
  · dsimp only [motive]; rw [botSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [botSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      botSimplex botOrdinal botOrdinal_comp_botSimplex
      (.unit ((f ≫ g).loopPow (n - i.val)) ((f ≫ g).loopPow i.val ≫ f)) ?_ ?_ ?_
    · rw [← botOrdinal_obj_loopPow_comp_f n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_f]
      omega
    · rw [← botOrdinal_obj_loopPow_comp_f (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · exact (botOrdinal_map_unit_whiskered (n - i.val) i.val).trans
        (BotPreserving.δ_heq (by omega) rfl)

private lemma mem_unitClosure_of_mono_minus_plus {p q : WalkingAdjunction.minus ⟶ .plus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator minus plus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _
    topSimplex topOrdinal topOrdinal_comp_topSimplex ?_
  let motive : MorphismProperty TopPreserving :=
    fun {X Y} h ↦ (UnitGenerator minus plus).multiplicativeClosure (topSimplex.map h)
  refine TopPreserving.mono_induction (motive := motive)
    (fun X ↦ ?_) (fun {X n} h i hh ↦ ?_) (topOrdinal.map α)
  · dsimp only [motive]; rw [topSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [topSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      topSimplex topOrdinal topOrdinal_comp_topSimplex
      (.unit ((g ≫ f).loopPow (n - i.val) ≫ g) ((f ≫ g).loopPow i.val)) ?_ ?_ ?_
    · rw [← topOrdinal_obj_loopPow_comp_g n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_g]
      omega
    · rw [← topOrdinal_obj_loopPow_comp_g (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · exact (topOrdinal_map_unit_whiskered (n - i.val) i.val).trans
        (TopPreserving.δ_heq (by omega) rfl)

private lemma mem_unitClosure_of_mono_minus_minus {p q : WalkingAdjunction.minus ⟶ .minus}
    (α : p ⟶ q) [Mono α] : (UnitGenerator minus minus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _ intervalSimplex intervalOrdinal
    intervalOrdinal_comp_intervalSimplex ?_
  let motive : MorphismProperty EndpointPreserving :=
    fun {X Y} h ↦ (UnitGenerator minus minus).multiplicativeClosure (intervalSimplex.map h)
  refine EndpointPreserving.mono_induction (motive := motive)
    (fun X ↦ ?_) (fun {X n} h i hh ↦ ?_) (intervalOrdinal.map α)
  · dsimp only [motive]; rw [intervalSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [intervalSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ hh ?_
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _ intervalSimplex intervalOrdinal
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
        (EndpointPreserving.δ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_plus_plus {p q : WalkingAdjunction.plus ⟶ .plus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator plus plus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _
    plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex ?_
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
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      plusSimplex plusOrdinal plusOrdinal_comp_plusSimplex
      (.counit ((f ≫ g).loopPow (n - i.val) ≫ f) (g ≫ (f ≫ g).loopPow i.val)) ?_ ?_ ?_
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_fg_loopPow, length_f, length_g]
      omega
    · refine plusOrdinal_obj_of_length ?_
      simp only [length_comp, length_id, length_fg_loopPow, length_f, length_g]
      omega
    · exact (plusOrdinal_map_counit_whiskered (n - i.val) i.val).trans
        (TauCeti.AugmentedSimplexCategory.inclusion_map_σ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_plus_minus {p q : WalkingAdjunction.plus ⟶ .minus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator plus minus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _
    botSimplex botOrdinal botOrdinal_comp_botSimplex ?_
  let motive : MorphismProperty BotPreserving :=
    fun {X Y} h ↦ (CounitGenerator plus minus).multiplicativeClosure (botSimplex.map h)
  refine BotPreserving.epi_induction (motive := motive)
    (fun X ↦ ?_) (fun {n Y} h i hh ↦ ?_) (botOrdinal.map α)
  · dsimp only [motive]; rw [botSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [botSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ ?_ hh
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      botSimplex botOrdinal botOrdinal_comp_botSimplex
      (.counit ((f ≫ g).loopPow (n - i.val) ≫ f) ((g ≫ f).loopPow i.val)) ?_ ?_ ?_
    · rw [← botOrdinal_obj_loopPow_comp_f (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← botOrdinal_obj_loopPow_comp_f n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_fg_loopPow, length_gf_loopPow, length_f]
      omega
    · exact (botOrdinal_map_counit_whiskered (n - i.val) i.val).trans
        (BotPreserving.σ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_minus_plus {p q : WalkingAdjunction.minus ⟶ .plus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator minus plus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _
    topSimplex topOrdinal topOrdinal_comp_topSimplex ?_
  let motive : MorphismProperty TopPreserving :=
    fun {X Y} h ↦ (CounitGenerator minus plus).multiplicativeClosure (topSimplex.map h)
  refine TopPreserving.epi_induction (motive := motive)
    (fun X ↦ ?_) (fun {n Y} h i hh ↦ ?_) (topOrdinal.map α)
  · dsimp only [motive]; rw [topSimplex.map_id]; exact MorphismProperty.id_mem _ _
  · dsimp only [motive]; rw [topSimplex.map_comp]
    refine MorphismProperty.comp_mem _ _ _ ?_ hh
    refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _
      topSimplex topOrdinal topOrdinal_comp_topSimplex
      (.counit ((g ≫ f).loopPow (n - i.val)) ((g ≫ f).loopPow i.val ≫ g)) ?_ ?_ ?_
    · rw [← topOrdinal_obj_loopPow_comp_g (n + 1)]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_f, length_g]
      omega
    · rw [← topOrdinal_obj_loopPow_comp_g n]
      congr 1; apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_g]
      omega
    · exact (topOrdinal_map_counit_whiskered (n - i.val) i.val).trans
        (TopPreserving.σ_heq (by omega) rfl)

private lemma mem_counitClosure_of_epi_minus_minus {p q : WalkingAdjunction.minus ⟶ .minus}
    (α : p ⟶ q) [Epi α] : (CounitGenerator minus minus).multiplicativeClosure α := by
  refine MorphismProperty.mem_multiplicativeClosure_of_comp_eq_id _ intervalSimplex intervalOrdinal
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
      refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _ intervalSimplex intervalOrdinal
        intervalOrdinal_comp_intervalSimplex
        (.counit (𝟙 minus) (𝟙 minus)) ?_ ?_ ?_
      · rw [Strict.id_comp, Strict.comp_id, ← intervalOrdinal_obj_loopPow 1]
        congr 1; apply WalkingAdjunctionQuiver.length_injective
        simp only [length_comp, length_gf_loopPow, length_g, length_f]
      · rw [Strict.id_comp, Strict.comp_id, intervalOrdinal_obj_id]
      · rw [id_whisker_counit_whisker_id]
        simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff,
          comp_eqToHom_heq_iff, intervalOrdinal_map_counit]
        -- The terminal interval map is the image of the generating counit.
        rfl
    | succ k =>
      have hmk : (k + 1 - i.val) + i.val = k + 1 := by omega
      refine MorphismProperty.mem_multiplicativeClosure_map_of_heq _ intervalSimplex intervalOrdinal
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
      · exact (intervalOrdinal_map_counit_whiskered hmk).trans
          (EndpointPreserving.σ_heq rfl rfl)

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
  have := strongEpi_of_epi e₁
  have := strongEpi_of_epi e₂
  have hr : r₁ = r₂ :=
    (image_eq_of_skeletal (hom_skeletal a b) h₁).symm.trans
      (image_eq_of_skeletal (hom_skeletal a b) h₂)
  subst hr
  refine ⟨rfl, ?_, ?_⟩
  · have himg : Limits.image α = r₁ := image_eq_of_skeletal (hom_skeletal a b) h₁
    subst himg
    simp only [← factorThruImage_eq_of_isIso_eq_id (fun g _ ↦ eq_id_of_isIso g) h₁,
      ← factorThruImage_eq_of_isIso_eq_id (fun g _ ↦ eq_id_of_isIso g) h₂,
      eqToHom_refl, Category.comp_id]
  · have himg : Limits.image α = r₁ := image_eq_of_skeletal (hom_skeletal a b) h₁
    subst himg
    simp only [← image_ι_eq_of_isIso_eq_id (fun g _ ↦ eq_id_of_isIso g) h₁,
      ← image_ι_eq_of_isIso_eq_id (fun g _ ↦ eq_id_of_isIso g) h₂,
      eqToHom_refl, Category.id_comp]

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
