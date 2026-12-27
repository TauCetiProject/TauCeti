/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.ObjectProperty.Small
import TauCeti.CategoryTheory.Presentable.FullyFaithful

/-!
# Filtered colimits of a family of presentable objects

`P.cardinalInd κ` consists of the small `κ`-filtered colimits of objects satisfying `P`.
In a `κ`-accessible category, if `P` consists of `κ`-presentables, membership can be tested by
factoring maps from `κ`-presentables through objects of `P`. This gives a way to recognize
accessible full subcategories without constructing presentations inside them, for example
when imposing equations on objects of an accessible category.

The full subcategory is closed under `κ`-filtered colimits and is itself `κ`-accessible.
Its `κ`-presentable objects are exactly those whose underlying objects are retracts of objects
of `P` in the ambient category.

## References

* L. Positselski, *Notes on limits of accessible categories*, arXiv:2310.16773, Proposition 1.2.
* The factorization criterion generalizes Mathlib's `ObjectProperty.ind_iff_exists`.
-/

public section

universe w v u

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]

variable {P Q : ObjectProperty C} {X : C}

/-- The objects obtained as small `κ`-filtered colimits of objects satisfying `P`. -/
def cardinalInd (P : ObjectProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular] : ObjectProperty C :=
  fun X ↦ ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ), P.colimitsOfShape J X

theorem cardinalInd_iff : P.cardinalInd κ X ↔
    ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ), P.colimitsOfShape J X :=
  Iff.rfl

/-- An essentially small `κ`-filtered presentation by objects of `P` suffices for membership
in `P.cardinalInd κ`. -/
theorem cardinalInd.of_essentiallySmall_index {J : Type*} [Category* J]
    [CategoryTheory.EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    (pres : ColimitPresentation J X) (h : ∀ j, P (pres.diag.obj j)) : P.cardinalInd κ X := by
  let e := equivSmallModel.{w} J
  exact ⟨_, inferInstance, IsCardinalFiltered.of_equivalence κ e,
    ⟨⟨pres.reindex e.inverse, fun j ↦ h (e.inverse.obj j)⟩⟩⟩

/-- At `ℵ₀` this is the usual ind-property. -/
@[simp] theorem cardinalInd_aleph0 (P : ObjectProperty C) :
    P.cardinalInd (Cardinal.aleph0 : Cardinal.{w}) = ind.{w} P := by
  ext X
  rw [cardinalInd_iff]
  constructor
  · rintro ⟨J, _, hJ, ⟨p⟩⟩
    exact ⟨J, inferInstance, (isCardinalFiltered_aleph0_iff J).mp hJ,
      p.toColimitPresentation, p.prop_diag_obj⟩
  · rintro ⟨J, _, hJ, p, hp⟩
    exact ⟨J, inferInstance, (isCardinalFiltered_aleph0_iff J).mpr hJ, ⟨⟨p, hp⟩⟩⟩

theorem le_cardinalInd (P : ObjectProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    P ≤ P.cardinalInd κ := by
  intro X hX
  exact ⟨PUnit, inferInstance, inferInstance, ⟨⟨.self X, fun _ ↦ hX⟩⟩⟩

theorem cardinalInd_mono (h : P ≤ Q) : P.cardinalInd κ ≤ Q.cardinalInd κ := by
  rintro X ⟨J, _, _, hX⟩
  exact ⟨J, inferInstance, inferInstance, colimitsOfShape_monotone _ h _ hX⟩

/-- To contain all the `κ`-filtered colimits of `P`, a property closed under such colimits
need only contain `P`. -/
@[simp] theorem cardinalInd_le_iff [Q.IsClosedUnderCardinalFilteredColimits κ] :
    P.cardinalInd κ ≤ Q ↔ P ≤ Q := by
  refine ⟨(P.le_cardinalInd κ).trans, fun h ↦ (cardinalInd_mono h).trans ?_⟩
  rintro X ⟨J, _, _, ⟨p⟩⟩
  have := IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape Q κ J
  exact p.prop

instance : (P.cardinalInd κ).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨J, _, _, hX⟩
    exact ⟨J, inferInstance, inferInstance, (P.colimitsOfShape J).prop_of_iso e hX⟩

/-- Maps from `κ`-presentables to a `κ`-filtered colimit of objects of `P` factor through
an object of `P`, without any presentability assumption on `P`. -/
theorem exists_hom_of_cardinalInd (hX : P.cardinalInd κ X) {Z : C} (g : Z ⟶ X)
    [IsCardinalPresentable Z κ] : ∃ (W : C) (u : Z ⟶ W) (v : W ⟶ X), u ≫ v = g ∧ P W := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := hX
  obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit g
  exact ⟨_, u, p.ι.app j, hu, p.prop_diag_obj j⟩

section

variable [IsCardinalAccessibleCategory C κ]

/-- An object is a `κ`-filtered colimit of objects of `P` exactly when every map to it from a
`κ`-presentable object factors through an object of `P`. -/
theorem cardinalInd_iff_exists (hP : P ≤ isCardinalPresentable C κ) :
    P.cardinalInd κ X ↔ ∀ {Z : C} (g : Z ⟶ X) [IsCardinalPresentable Z κ],
      ∃ (W : C) (u : Z ⟶ W) (v : W ⟶ X), u ≫ v = g ∧ P W := by
  refine ⟨fun hX _ g _ ↦ exists_hom_of_cardinalInd hX g, fun h ↦ ?_⟩
  -- Restrict the canonical diagram to arrows with domain in `P`.
  let A := isCardinalPresentable C κ
  let S : ObjectProperty (CostructuredArrow A.ι X) := fun f ↦ P f.left.obj
  have := isFiltered_of_isCardinalFiltered (CostructuredArrow A.ι X) κ
  have : S.ι.Final := by
    rw [final_ι_iff_of_isFilteredOrEmpty]
    intro f
    obtain ⟨W, u, v, huv, hW⟩ := h f.hom
    exact ⟨CostructuredArrow.mk (Y := FullSubcategory.mk W (hP W hW)) v, hW,
      ⟨CostructuredArrow.homMk (homMk u) huv⟩⟩
  have := S.isCardinalFiltered κ
  let p : ColimitPresentation (CostructuredArrow A.ι X) X := ⟨_, _, A.ι.denseAt X⟩
  -- `essentiallySmall_of_ambient` applies to the costructured arrow category, not to `C`.
  exact cardinalInd.of_essentiallySmall_index (p.reindex S.ι) fun j ↦ j.property

/-- The `κ`-filtered colimits of a family of `κ`-presentables are closed under further
`κ`-filtered colimits in the ambient category. -/
theorem isClosedUnderCardinalFilteredColimits_cardinalInd (hP : P ≤ isCardinalPresentable C κ) :
    (P.cardinalInd κ).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    refine ⟨fun X ⟨p⟩ ↦ (cardinalInd_iff_exists hP).mpr ?_⟩
    intro Z g _
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit g
    obtain ⟨W, u, v, huv, hW⟩ := exists_hom_of_cardinalInd (p.prop_diag_obj j) f
    exact ⟨W, u, v ≫ p.ι.app j, by rw [← Category.assoc, huv, hf], hW⟩

end

/-- If `P` generates `Q` by `κ`-filtered colimits in `C`, and the inclusion of `Q` preserves
these colimits, the same generators work in the full subcategory. -/
theorem isCardinalFilteredGenerator_inverseImage_ι (hP : P ≤ isCardinalPresentable C κ)
    (hPQ : P ≤ Q) (hQ : Q ≤ P.cardinalInd κ) [Q.ι.IsCardinalAccessible κ] :
    (P.inverseImage Q.ι).IsCardinalFilteredGenerator κ where
  le_isCardinalPresentable X hX :=
    Q.fullyFaithfulι.isCardinalPresentable_of_obj (X := X) (hP _ hX)
  exists_colimitsOfShape X := by
    obtain ⟨J, _, _, ⟨p⟩⟩ := hQ _ X.property
    let D := Q.lift p.diag fun j ↦ hPQ _ (p.prop_diag_obj j)
    let ι : D ⟶ (Functor.const J).obj X :=
      { app j := homMk (p.ι.app j)
        naturality _ _ f := hom_ext _ (p.ι.naturality f) }
    exact ⟨J, inferInstance, inferInstance, ⟨{
      diag := D
      ι := ι
      isColimit := isColimitOfReflects Q.ι p.isColimit
      prop_diag_obj := p.prop_diag_obj }⟩⟩

variable [IsCardinalAccessibleCategory C κ]

/-- The objects of `P` form a `κ`-filtered generator of the full subcategory of their
`κ`-filtered colimits. -/
theorem isCardinalFilteredGenerator_cardinalInd (hP : P ≤ isCardinalPresentable C κ) :
    (P.inverseImage (P.cardinalInd κ).ι).IsCardinalFilteredGenerator κ := by
  have := isClosedUnderCardinalFilteredColimits_cardinalInd hP
  exact isCardinalFilteredGenerator_inverseImage_ι hP (P.le_cardinalInd κ) le_rfl

/-- The full subcategory of `κ`-filtered colimits of a family of `κ`-presentables is
`κ`-accessible. -/
theorem isCardinalAccessibleCategory_cardinalInd (hP : P ≤ isCardinalPresentable C κ) :
    IsCardinalAccessibleCategory (P.cardinalInd κ).FullSubcategory κ := by
  have := isClosedUnderCardinalFilteredColimits_cardinalInd hP
  have : ObjectProperty.EssentiallySmall.{w} P := .of_le hP
  have : ObjectProperty.EssentiallySmall.{w} (P.inverseImage (P.cardinalInd κ).ι) :=
    .of_le (Q := (ιOfLE (P.le_cardinalInd κ)).essImage)
      fun X hX ↦ ⟨⟨X.obj, hX⟩, ⟨Iso.refl _⟩⟩
  exact { toHasCardinalFilteredGenerator :=
    (isCardinalFilteredGenerator_cardinalInd hP).hasCardinalFilteredGenerator }

/-- Presentability in the generated subcategory is equivalent to being a retract in the
ambient category of an object satisfying `P`. -/
theorem isCardinalPresentable_cardinalInd_iff_retractClosure (hP : P ≤ isCardinalPresentable C κ)
    (X : (P.cardinalInd κ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ P.retractClosure X.obj := by
  rw [← isCardinalPresentable_iff,
    (isCardinalFilteredGenerator_cardinalInd hP).isPresentable_eq_retractClosure]
  constructor
  · rintro ⟨Y, hY, ⟨r⟩⟩
    exact P.prop_retractClosure hY (r.map (P.cardinalInd κ).ι)
  · rintro ⟨Y, hY, ⟨r⟩⟩
    exact ⟨⟨Y, P.le_cardinalInd κ Y hY⟩, hY, ⟨(P.cardinalInd κ).liftRetract r X.property⟩⟩

/-- An ambient object is a retract of an object of `P` exactly when it belongs to
`P.cardinalInd κ` and is `κ`-presentable in that full subcategory. -/
theorem retractClosure_iff_exists_isCardinalPresentable_cardinalInd
    (hP : P ≤ isCardinalPresentable C κ) :
    P.retractClosure X ↔ ∃ h : P.cardinalInd κ X,
      IsCardinalPresentable (⟨X, h⟩ : (P.cardinalInd κ).FullSubcategory) κ := by
  constructor
  · intro hX
    have h : P.cardinalInd κ X := by
      obtain ⟨Y, hY, ⟨r⟩⟩ := hX
      apply (cardinalInd_iff_exists hP).mpr
      intro Z g _
      exact ⟨Y, g ≫ r.i, r.r, by simp, hY⟩
    exact ⟨h, (isCardinalPresentable_cardinalInd_iff_retractClosure hP ⟨X, h⟩).mpr hX⟩
  · rintro ⟨h, hX⟩
    exact (isCardinalPresentable_cardinalInd_iff_retractClosure hP ⟨X, h⟩).mp hX

/-- The full subcategory generated by `P` detects `κ`-presentability on underlying objects. -/
theorem isCardinalPresentable_cardinalInd_iff (hP : P ≤ isCardinalPresentable C κ)
    (X : (P.cardinalInd κ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  rw [isCardinalPresentable_cardinalInd_iff_retractClosure hP]
  refine ⟨(retractClosure_le_iff P (isCardinalPresentable C κ)).mpr hP X.obj, fun hX ↦ ?_⟩
  obtain ⟨W, u, v, huv, hW⟩ := exists_hom_of_cardinalInd X.property (𝟙 X.obj)
  exact P.prop_retractClosure hW ⟨u, v, huv⟩

end CategoryTheory.ObjectProperty
