/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.BotOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.CategoryTheory.Bicategory.Strict.Basic

/-!
# Top-preserving ordinal maps from mixed walking-adjunction cells

`topOrdinal` interprets paths from `minus` to `plus` and their cells in the
category of top-preserving simplex maps. The path `(gf)ⁿg` gives `[n]`,
bijectively on objects. Reverse cells to use the bottom-preserving interpretation,
then take right adjoints of its monotone maps. Both reversals are contravariant,
so their composite is covariant.

The map formula identifies the underlying finite-order adjoint on every cell.
The unit whiskered on the left by `g` sends the sole vertex to the greatest vertex, and the
counit whiskered on the right by `g` collapses the two-vertex ordinal. These
maps compose to the identity on the one-vertex ordinal. Moreover, prepending `f` to a
path or cell from `minus` to `plus` forgets preservation of the greatest vertex
(`precomp_f_comp_plusOrdinal` and `plusOrdinal_map_whiskerLeft_f`).

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the cell-reversal isomorphism and the finite-order adjoint duality,
rather than constructing a second finite-ordinal model of the generating adjunction.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial
open TauCeti.SimplexCategory

/-- Interpret negative-to-positive paths and cells as top-preserving ordinal maps.
The object map computes to index the interpreted generating cells. -/
-- Keep the object and map formulas computational across module boundaries;
-- `dualHom` is not exposed, so its composite does not preserve these reductions.
@[expose]
def topOrdinal : (minus ⟶ plus) ⥤ TopPreserving where
  obj p := ⟨(botOrdinal.obj (swapPath p)).obj⟩
  map α := (botPreservingToTopPreservingOp.map (botOrdinal.map (dualCell α))).unop
  map_id p := by
    rw [dualCell_id]
    -- Reduce exchanged endpoints before applying functoriality in the bottom model.
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, unop_id]
    -- The unop identity and the TopPreserving identity both reduce to the
    -- underlying simplex identity at the bottom ordinal of swapPath p.
    rfl
  map_comp α β := by
    rw [dualCell_comp]
    -- The bottom maps compose in the opposite order, reversed again by unop.
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, unop_comp]
    -- Unop composition and TopPreserving composition both reduce to
    -- composition of the same underlying simplex maps.
    rfl

/-- The top ordinal has the same vertices as the bottom ordinal of the exchanged path. -/
theorem topOrdinal_obj (p : minus ⟶ plus) :
    topOrdinal.obj p = ⟨(botOrdinal.obj (swapPath p)).obj⟩ := (rfl)

/-- A top-preserving interpreted cell is the right adjoint of its reversed bottom map. -/
theorem topOrdinal_map {p q : minus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map α =
      (botPreservingToTopPreservingOp.map (botOrdinal.map (dualCell α))).unop := (rfl)

/-- The dimension of the top ordinal counts alternating pairs in the mixed path. -/
theorem topOrdinal_obj_eq (p : minus ⟶ plus) :
    topOrdinal.obj p = TopPreserving.mk (p.length / 2) := by
  rw [topOrdinal_obj]
  -- Reduce the exchanged endpoints so the bottom interpretation's formula applies.
  erw [botOrdinal_obj_eq]
  -- The TopPreserving wrapper retains the underlying BotPreserving ordinal.
  exact congrArg (fun n ↦ TopPreserving.mk (n / 2)) (length_swapPath p)

/-- The path with `n` negative alternating pairs followed by `g` gives `[n]`. -/
@[simp]
theorem topOrdinal_obj_loopPow_comp_g (n : ℕ) :
    topOrdinal.obj ((g ≫ f).loopPow n ≫ g) = TopPreserving.mk n := by
  rw [topOrdinal_obj_eq]
  congr 1
  rw [length_loopPow_comp_g]
  omega

/-- The generating right adjoint gives the one-vertex ordinal. -/
@[simp]
theorem topOrdinal_obj_g : topOrdinal.obj g = TopPreserving.mk 0 := by
  have h := topOrdinal_obj_loopPow_comp_g 0
  -- The free-path identity is the empty path.
  erw [Quiver.Path.loopPow_zero, Category.id_comp] at h
  exact h

/-- Interpreting the alternating path indexed by a top ordinal recovers that ordinal. -/
theorem topOrdinal_obj_loopPow_comp_g_obj (X : TopPreserving) :
    topOrdinal.obj ((g ≫ f).loopPow X.obj.len ≫ g) = X := by
  rw [topOrdinal_obj_loopPow_comp_g]

/-- The alternating path indexed by the interpreted ordinal is the original mixed path. -/
@[simp]
theorem loopPow_comp_g_topOrdinal_obj (p : minus ⟶ plus) :
    (g ≫ f).loopPow (topOrdinal.obj p).obj.len ≫ g = p := by
  rw [topOrdinal_obj_eq]
  apply WalkingAdjunctionQuiver.length_injective
  rw [length_loopPow_comp_g]
  have hodd : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
  dsimp only
  omega

/-- Mixed negative-to-positive paths correspond bijectively to nonempty ordinals. -/
theorem topOrdinal_obj_bijective : Function.Bijective topOrdinal.obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun X ↦ (g ≫ f).loopPow X.obj.len ≫ g,
      loopPow_comp_g_topOrdinal_obj, topOrdinal_obj_loopPow_comp_g_obj⟩

/-- Prepending `f` to a path from `minus` to `plus` evaluates to the underlying
augmented ordinal of its top-preserving interpretation. -/
theorem plusOrdinal_obj_f_comp (p : minus ⟶ plus) :
    plusOrdinal.obj (f ≫ p) =
      _root_.AugmentedSimplexCategory.inclusion.obj (topOrdinal.obj p).obj := by
  have hp : f ≫ p = (f ≫ g).loopPow (p.length / 2 + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    have hodd : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
    rw [length_comp, length_f, length_fg_loopPow]
    omega
  rw [hp, plusOrdinal_obj_loopPow, TauCeti.AugmentedSimplexCategory.ofCard_succ,
    topOrdinal_obj_eq]
  -- `inclusion.obj (TopPreserving.mk _).obj` is definitionally `.of ⦋_⦌`.
  rfl

/-- The unit whiskered by `g` sends the sole vertex of `[0]` to the greatest vertex. -/
@[simp]
theorem topOrdinal_map_whiskerLeft_unit :
    topOrdinal.map (g ◁ unit) = TopPreserving.δ (0 : Fin 1) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  -- The source path evaluates to the one-vertex ordinal.
  change Fin 1 at i
  obtain rfl := Fin.eq_zero i
  exact (TopPreserving.hom_toOrderHom_last _).trans
    (TopPreserving.hom_toOrderHom_last _).symm

/-- The counit whiskered by `g` collapses the two-vertex ordinal to `[0]`. -/
@[simp]
theorem topOrdinal_map_counit_whiskerRight :
    topOrdinal.map (counit ▷ g) = TopPreserving.σ (0 : Fin 1) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  -- The target path evaluates to the one-vertex ordinal.
  change (_ : Fin 1) = _
  exact Subsingleton.elim _ _

private theorem topOrdinal_map_heq_of_botOrdinal
    {p q : minus ⟶ plus} (α : p ⟶ q) {X Y : BotPreserving} {β : X ⟶ Y}
    (hX : botOrdinal.obj (swapPath q) = X) (hY : botOrdinal.obj (swapPath p) = Y)
    (h : botOrdinal.map (dualCell α) ≍ β) :
    topOrdinal.map α ≍ (botPreservingToTopPreservingOp.map β).unop := by
  rw [topOrdinal_map]
  have h' : botOrdinal.map (dualCell α) = eqToHom hX ≫ β ≫ eqToHom hY.symm :=
    (conj_eqToHom_iff_heq _ _ hX hY).mpr h
  rw [h']
  simp only [Functor.map_comp, eqToHom_map, unop_comp, eqToHom_unop]
  -- Unfold `botPreservingToTopPreservingOp.obj` to cancel the `eqToHom` transports.
  erw [Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

private theorem swapPath_eq_of_length {a b : WalkingAdjunction} {p : a ⟶ b}
    {q : swap a ⟶ swap b} (h : p.length = q.length) : swapPath p = q := by
  apply WalkingAdjunctionQuiver.length_injective
  rw [length_swapPath]
  exact h

private theorem whiskerLeft_whiskerRight_heq_of_eq {a b c d : WalkingAdjunction}
    {l₁ l₂ : a ⟶ b} {u₁ v₁ u₂ v₂ : b ⟶ c} {r₁ r₂ : c ⟶ d}
    {α₁ : u₁ ⟶ v₁} {α₂ : u₂ ⟶ v₂}
    (hl : l₁ = l₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hα : α₁ ≍ α₂) (hr : r₁ = r₂) :
    (l₁ ◁ α₁) ▷ r₁ ≍ (l₂ ◁ α₂) ▷ r₂ := by
  subst hl hu hv hr
  obtain rfl := eq_of_heq hα
  exact HEq.rfl

private theorem botOrdinal_obj_swapPath (p : minus ⟶ plus) :
    botOrdinal.obj (swapPath p) = BotPreserving.mk (p.length / 2) := by
  have h := topOrdinal_obj_eq p
  rw [topOrdinal_obj] at h
  exact WideSubcategory.ext (congrArg (fun X : TopPreserving ↦ X.obj) h)

/-- Any doubly whiskered generating unit into `minus ⟶ plus` acts under `topOrdinal`
as the corresponding top-preserving coface map. -/
theorem topOrdinal_map_unit_whiskered (a b : ℕ) :
    topOrdinal.map ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      TopPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b := by
    refine (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans ?_
    have hsl : swapPath ((g ≫ f).loopPow a ≫ g) = (f ≫ g).loopPow a ≫ f :=
      swapPath_eq_of_length (by
        dsimp only [swap]
        simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g, length_f])
    have hsr : swapPath ((f ≫ g).loopPow b) = (g ≫ f).loopPow b :=
      swapPath_eq_of_length (by
        dsimp only [swap]
        simp only [length_fg_loopPow, length_gf_loopPow])
    exact whiskerLeft_whiskerRight_heq_of_eq hsl rfl rfl (heq_of_eq dualCell_unit) hsr
  have hbot := (botOrdinal.map_heq
    (swapPath_eq_of_length (by
      dsimp only [swap]
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]))
    (swapPath_eq_of_length (by
      dsimp only [swap]
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g,
        length_id]))
    hdual).trans (botOrdinal_map_counit_whiskered a b)
  refine (topOrdinal_map_heq_of_botOrdinal _ ?_ ?_ hbot).trans ?_
  · rw [botOrdinal_obj_swapPath]
    congr 1
    simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]; omega
  · rw [botOrdinal_obj_swapPath]
    congr 1
    simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_g, length_id]; omega
  · exact heq_of_eq <|
      (congrArg Quiver.Hom.unop (botPreservingToTopPreservingOp_map_σ _)).trans
        (Quiver.Hom.unop_op _)

/-- Any doubly whiskered generating counit into `minus ⟶ plus` acts under `topOrdinal`
as the corresponding top-preserving codegeneracy map. -/
theorem topOrdinal_map_counit_whiskered (a b : ℕ) :
    topOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      TopPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  have hdual : dualCell (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      ((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f) := by
    refine (dualCell_whiskerLeft_whiskerRight_heq _ _ _).trans ?_
    have hsl : swapPath ((g ≫ f).loopPow a) = (f ≫ g).loopPow a :=
      swapPath_eq_of_length (by
        dsimp only [swap]
        simp only [length_gf_loopPow, length_fg_loopPow])
    have hsr : swapPath ((g ≫ f).loopPow b ≫ g) = (f ≫ g).loopPow b ≫ f :=
      swapPath_eq_of_length (by
        dsimp only [swap]
        simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g, length_f])
    exact whiskerLeft_whiskerRight_heq_of_eq hsl rfl rfl (heq_of_eq dualCell_counit) hsr
  have hbot := (botOrdinal.map_heq
    (swapPath_eq_of_length (by
      dsimp only [swap]
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g,
        length_id]))
    (swapPath_eq_of_length (by
      dsimp only [swap]
      simp only [length_comp, length_fg_loopPow, length_gf_loopPow, length_f, length_g]))
    hdual).trans (botOrdinal_map_unit_whiskered a b)
  refine (topOrdinal_map_heq_of_botOrdinal _ ?_ ?_ hbot).trans ?_
  · rw [botOrdinal_obj_swapPath]
    congr 1
    simp only [length_comp, length_id, length_gf_loopPow, length_g]
    omega
  · rw [botOrdinal_obj_swapPath]
    congr 1
    simp only [length_comp, length_gf_loopPow, length_f, length_g]
    omega
  · exact heq_of_eq <|
      (congrArg Quiver.Hom.unop (botPreservingToTopPreservingOp_map_δ _)).trans
        (Quiver.Hom.unop_op _)

private theorem precomp_f_unit_mem (l : minus ⟶ plus) (r : plus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ unit) ▷ r)) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map ((l ◁ unit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a ≫ g :=
    ⟨(topOrdinal.obj l).obj.len, (loopPow_comp_g_topOrdinal_obj l).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (f ≫ g).loopPow b :=
    ⟨(plusOrdinal.obj r).card, by
      rw [← plusSimplex_obj_ofCard _, _root_.AugmentedSimplexCategory.ofCard_card,
        plusSimplex_obj_plusOrdinal_obj]⟩
  have hcell : f ◁ ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      ((f ≫ g).loopPow (a + 1) ◁ unit) ▷ (f ≫ g).loopPow b :=
    (Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (whiskerLeft_whiskerRight_heq_of_eq (f_comp_gf_loopPow_comp_g a) rfl rfl HEq.rfl rfl)
  have hlhs := (plusOrdinal.map_heq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega) hcell).trans
    (plusOrdinal_map_unit_whiskered (n := a + 1) (m := b) (k := a + b) (by omega))
  have hrhs := (wideSubcategoryInclusion preservesTop ⋙
      _root_.AugmentedSimplexCategory.inclusion).map_heq
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g, length_id]; omega)
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (topOrdinal_map_unit_whiskered a b)
  have hδ : _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (n := a + b) ⟨b, by omega⟩) ≍
      (wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion).map
          (TopPreserving.δ (n := a + b) ⟨b, by omega⟩) :=
    heq_of_eq (by
      simp only [Functor.comp_map, wideSubcategoryInclusion.obj, wideSubcategoryInclusion.map,
        TopPreserving.δ_hom, Fin.castSucc_mk])
  exact hlhs.trans (hδ.trans hrhs.symm)

private theorem precomp_f_counit_mem (l : minus ⟶ minus) (r : minus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ counit) ▷ r)) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map ((l ◁ counit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a := by
    refine ⟨l.length / 2, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
    have hev : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
    rw [length_gf_loopPow]; omega
  obtain ⟨b, rfl⟩ : ∃ b, r = (g ≫ f).loopPow b ≫ g :=
    ⟨(topOrdinal.obj r).obj.len, (loopPow_comp_g_topOrdinal_obj r).symm⟩
  have hcell : f ◁ (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b) :=
    (Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (whiskerLeft_whiskerRight_heq_of_eq (f_comp_gf_loopPow a) rfl rfl HEq.rfl
        (gf_loopPow_comp_g b))
  have hlhs := (plusOrdinal.map_heq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega) hcell).trans (plusOrdinal_map_counit_whiskered a b)
  have hrhs := (wideSubcategoryInclusion preservesTop ⋙
      _root_.AugmentedSimplexCategory.inclusion).map_heq
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_f, length_g]; omega)
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_g, length_id]; omega)
    (topOrdinal_map_counit_whiskered a b)
  have hσ : _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ (n := a + b) ⟨b, by omega⟩) ≍
      (wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion).map
          (TopPreserving.σ (n := a + b) ⟨b, by omega⟩) :=
    heq_of_eq (by
      simp only [Functor.comp_map, wideSubcategoryInclusion.obj, wideSubcategoryInclusion.map,
        TopPreserving.σ_hom])
  exact hlhs.trans (hσ.trans hrhs.symm)

/-- Prepending `f` to a mixed cell from `minus` to `plus` forgets preservation
of the greatest vertex. -/
theorem precomp_f_comp_plusOrdinal :
    precomp plus f ⋙ plusOrdinal =
      topOrdinal ⋙ wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext plusOrdinal_obj_f_comp ?_
  let W : MorphismProperty (minus ⟶ plus) := fun _ _ α ↦
    plusOrdinal.map (f ◁ α) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map α).hom
  have hmult : W.IsMultiplicative := {
    id_mem p := by
      dsimp only [W]
      rw [Bicategory.whiskerLeft_id, plusOrdinal.map_id, topOrdinal.map_id, WideSubcategory.id_def,
        _root_.AugmentedSimplexCategory.inclusion.map_id]
      congr 1
      exact plusOrdinal_obj_f_comp p
    comp_mem α β hα hβ := by
      dsimp only [W] at hα hβ ⊢
      rw [Bicategory.whiskerLeft_comp, plusOrdinal.map_comp, topOrdinal.map_comp,
        WideSubcategory.comp_def, _root_.AugmentedSimplexCategory.inclusion.map_comp]
      exact heq_comp (plusOrdinal_obj_f_comp _) (plusOrdinal_obj_f_comp _)
        (plusOrdinal_obj_f_comp _) hα hβ }
  have htop : W = ⊤ :=
    MorphismProperty.eq_top_of_walkingAdjunction_generators W precomp_f_unit_mem
      precomp_f_counit_mem
  intro p q α
  have hα : W α := W.of_eq_top htop α
  exact (conj_eqToHom_iff_heq _ _ (plusOrdinal_obj_f_comp p)
    (plusOrdinal_obj_f_comp q)).mpr hα

/-- Left whiskering a mixed cell from `minus` to `plus` by `f` forgets preservation
of the greatest vertex, with explicit boundary transports. -/
theorem plusOrdinal_map_whiskerLeft_f {p q : minus ⟶ plus} (α : p ⟶ q) :
    plusOrdinal.map (f ◁ α) =
      eqToHom (plusOrdinal_obj_f_comp p) ≫
        _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map α).hom ≫
          eqToHom (plusOrdinal_obj_f_comp q).symm :=
  Functor.congr_hom precomp_f_comp_plusOrdinal α

end TauCeti.WalkingAdjunction
