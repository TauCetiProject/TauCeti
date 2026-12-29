/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import TauCeti.CategoryTheory.Exact.Conflation
public import TauCeti.CategoryTheory.Exact.Product
public import TauCeti.CategoryTheory.Exact.ShortComplex
import TauCeti.CategoryTheory.Exact.ThreeByThree

/-!
# The exact category of conflations

For an exact structure `E` on an additive category `C`, the category `E.ConflationCategory` of
conflations carries the componentwise exact structure `E.conflationCategory`. A short complex of
conflations is a `3 × 3` diagram whose rows are conflations; it is a conflation of
`E.conflationCategory` exactly when each of its three columns is a conflation of `E`. Quillen's
additivity theorem is a statement about this exact category.

The category of conflations is the full subcategory of `ShortComplex C` on the conflations of
`E`. For the componentwise exact structure `E.shortComplex` on short complexes, this subcategory
is closed under extensions by the `3 × 3` lemma for the middle row, so it inherits an exact
structure. The `3 × 3` lemmas for the outer rows show that a morphism of conflations is an
inflation, or a deflation, exactly when its three components are.

The subobject, total object and quotient functors `π₁`, `π₂`, `π₃` from conflations to `C` (often
written `s`, `t`, `q`) are exact. Conversely, by the `3 × 3` lemma for the middle column, a
functor to the category of conflations is exact as soon as its subobject and quotient components
are. A short complex `F₁ ⟶ F₂ ⟶ F₃` of functors which is a conflation at every object defines a
functor to conflations with components `F₁`, `F₂`, `F₃`, which is therefore exact when `F₁` and
`F₃` are. The split-sequence functor `(X, Z) ↦ (X ⟶ X ⊞ Z ⟶ Z)` is exact, is a section of
`(π₁, π₃)`, and its total object is the biproduct of `X` and `Z`. Unless every object of `C` is
zero, the category of conflations is not balanced, so it is not abelian.

## Main definitions

* `TauCeti.ExactStructure.conflationCategory`: the exact structure on the category of
  conflations.
* `TauCeti.ExactStructure.ConflationCategory.idZero` and
  `TauCeti.ExactStructure.ConflationCategory.zeroId`: the split conflations `X ⟶ X ⟶ 0` and
  `0 ⟶ Z ⟶ Z`.
* `TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctor`: the split-sequence
  functor `C × C ⥤ E.ConflationCategory`.
* `TauCeti.ExactStructure.ConflationCategory.cobaseChange` and
  `TauCeti.ExactStructure.ConflationCategory.baseChange`: the cobase change and the base change of a
  conflation as objects of the category of conflations, with the morphisms
  `TauCeti.ExactStructure.ConflationCategory.toCobaseChange` and
  `TauCeti.ExactStructure.ConflationCategory.fromBaseChange` comparing them with the conflation.

## Main results

* `TauCeti.ExactStructure.isExtensionClosed_conflation`: the conflations of `E` form an
  extension-closed property of short complexes.
* `TauCeti.ExactStructure.conflationCategory_conflation_iff`,
  `TauCeti.ExactStructure.conflationCategory_isInflation_iff` and
  `TauCeti.ExactStructure.conflationCategory_isDeflation_iff`: conflations, inflations and
  deflations of conflations are detected componentwise. For inflations and deflations the subobject
  and quotient components suffice (`conflationCategory_isInflation_iff_τ₁_τ₃` and
  `conflationCategory_isDeflation_iff_τ₁_τ₃`).
* `TauCeti.ExactStructure.isConflationExact_π₁_conflationCategory` and its two siblings: the
  subobject, total object and quotient functors are exact.
* `TauCeti.ExactStructure.ConflationCategory.conflation_idZero_zeroId`: a conflation
  `X ⟶ Y ⟶ Z` is an extension of `0 ⟶ Z ⟶ Z` by `X ⟶ X ⟶ 0` in the exact category of
  conflations.
* `TauCeti.ExactStructure.isConflationExact_ι_conflationCategory` and
  `TauCeti.ExactStructure.reflectsConflations_ι_conflationCategory`: the inclusion into short
  complexes preserves and reflects conflations.
* `TauCeti.ExactStructure.isConflationExact_conflationCategory_iff`: a functor to conflations is
  exact exactly when its subobject and quotient components are, with
  `TauCeti.ExactStructure.ConflationCategory.isConflationExact_lift` for the functor
  `TauCeti.ConflationClass.ConflationCategory.lift` given by a short complex of functors.
* `TauCeti.ExactStructure.isConflationExact_X₂_of_X₁_of_X₃` and
  `TauCeti.ExactStructure.isConflationExact_X₁_of_X₂_of_X₃`: exactness of the middle term, and of
  the subobject, in a pointwise conflation of functors.
* `TauCeti.ExactStructure.isConflationExact_of_filtration` and
  `TauCeti.ExactStructure.isConflationExact_of_resolution`: exactness of the functors of a finite
  admissible filtration with exact quotients, and of the kernels of a bounded resolution by exact
  functors.
* `TauCeti.ExactStructure.existsUnique_comp_eq_of_isIso_τ₁` and
  `TauCeti.ExactStructure.existsUnique_comp_eq_of_isIso_τ₃`: unique liftings along a morphism of
  conflations which is an isomorphism on subobjects, and unique extensions along one which is an
  isomorphism on quotients.
* `TauCeti.ExactStructure.ConflationCategory.isConflationExact_biprodShortComplexFunctor`,
  `TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctor_comp_prod'` and
  `TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctorCompπ₂Iso`: the
  split-sequence functor is exact, is a section of `(π₁, π₃)`, and composed with `π₂` it is the
  biproduct of the two projections `C × C ⥤ C`.
* `TauCeti.ExactStructure.ConflationCategory.isConflationExact_prod'_comp_biprodShortComplexFunctor`
  and `TauCeti.ExactStructure.ConflationCategory.prod'CompBiprodShortComplexFunctorCompπ₂Iso`: the
  split conflation `F₁ ⟶ F₁ ⊞ F₃ ⟶ F₃` of two exact functors is an exact functor to conflations,
  and its total object is the biproduct of `F₁` and `F₃`.
* `TauCeti.ExactStructure.not_balanced_conflationCategory` and
  `TauCeti.ExactStructure.isEmpty_abelian_conflationCategory`: if `C` has a nonzero object, the
  category of conflations is not balanced, and carries no abelian structure.

## Implementation notes

`biprodShortComplexFunctor` is `@[expose]`d, like `TauCeti.ConflationClass.ConflationCategory.lift`,
so that the conflation it assigns to an object is definitionally the expected short complex.
Without that, the components of its values on morphisms could not be stated with the expected
types. For the same reason `cobaseChange` and `baseChange` are `@[expose]`d, and the split
conflations `idZero` and `zeroId` are abbreviations, like `TauCeti.biprodShortComplex`.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Corollary 3.6 (the `3 × 3` lemma), Exercise 3.9 (Heller)
  and Remark 3.10.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Section 9.3 (extension categories), and Chapter V, Example 1.1.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ConflationClass.ConflationCategory

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)

/-- **The `3 × 3` lemma as extension closure.** For the componentwise exact structure on short
complexes, the conflations of `E` are closed under extensions: in a `3 × 3` diagram with
conflation columns and outer rows, the middle row is a conflation. -/
theorem isExtensionClosed_conflation : E.shortComplex.IsExtensionClosed E.Conflation where
  prop_X₂ hD h₁ h₃ := by
    obtain ⟨c₁, c₂, c₃⟩ := (E.shortComplex_conflation_iff _).1 hD
    exact E.conflation_X₂_of_conflation_X₁_of_conflation_X₃ c₁ c₂ c₃ h₁ h₃

/-- **The exact category of conflations.** The category of conflations of `E`, as an
extension-closed full subcategory of `ShortComplex C` with the componentwise exact structure. A
short complex of conflations is a conflation when each of its three sequences of components is a
conflation of `E` (`TauCeti.ExactStructure.conflationCategory_conflation_iff`). -/
noncomputable def conflationCategory : ExactStructure E.ConflationCategory :=
  E.shortComplex.fullSubcategory E.Conflation E.isExtensionClosed_conflation

/-- The exact structure on conflations is induced by the componentwise exact structure on short
complexes, as on any extension-closed full subcategory. -/
theorem conflationCategory_def :
    E.conflationCategory =
      E.shortComplex.fullSubcategory E.Conflation E.isExtensionClosed_conflation :=
  (rfl)

variable {E}

/-- A short complex of conflations is a conflation of the exact category of conflations exactly
when its three sequences of components are conflations of `E`. -/
@[simp]
theorem conflationCategory_conflation_iff (D : ShortComplex E.ConflationCategory) :
    E.conflationCategory.Conflation D ↔ E.Conflation (D.map (π₁ E.toConflationClass)) ∧
      E.Conflation (D.map (π₂ E.toConflationClass)) ∧
        E.Conflation (D.map (π₃ E.toConflationClass)) :=
  (fullSubcategory_conflation_iff _ D).trans (E.shortComplex_conflation_iff _)

/-- A morphism of conflations is an inflation of the exact category of conflations exactly when
its three components are inflations of `E`. -/
@[simp]
theorem conflationCategory_isInflation_iff {S T : E.ConflationCategory} (φ : S ⟶ T) :
    E.conflationCategory.IsInflation φ ↔
      E.IsInflation φ.hom.τ₁ ∧ E.IsInflation φ.hom.τ₂ ∧ E.IsInflation φ.hom.τ₃ := by
  refine ((ConflationClass.isInflation_iff _ φ).trans ?_).trans
    ((ConflationClass.isInflation_iff _ φ.hom).symm.trans (E.shortComplex_isInflation_iff φ.hom))
  constructor
  · rintro ⟨Z, p, zero, hD⟩
    exact ⟨Z.obj, p.hom, by simpa using (ι E.toConflationClass).congr_map zero,
      (fullSubcategory_conflation_iff _ _).1 hD⟩
  · rintro ⟨Z, p, zero, hD⟩
    -- The componentwise cokernel `Z` of `φ` is a conflation by the `3 × 3` lemma for the bottom
    -- row.
    obtain ⟨c₁, c₂, c₃⟩ := (E.shortComplex_conflation_iff _).1 hD
    have hZ : E.Conflation Z := E.conflation_X₃_of_conflation_X₁ c₁ c₂ c₃ S.property T.property
    exact ⟨⟨Z, hZ⟩, ObjectProperty.homMk p, ObjectProperty.hom_ext _ (by simpa using zero),
      (fullSubcategory_conflation_iff _ _).2 hD⟩

/-- A morphism of conflations is a deflation of the exact category of conflations exactly when
its three components are deflations of `E`. -/
@[simp]
theorem conflationCategory_isDeflation_iff {S T : E.ConflationCategory} (φ : S ⟶ T) :
    E.conflationCategory.IsDeflation φ ↔
      E.IsDeflation φ.hom.τ₁ ∧ E.IsDeflation φ.hom.τ₂ ∧ E.IsDeflation φ.hom.τ₃ := by
  refine ((ConflationClass.isDeflation_iff _ φ).trans ?_).trans
    ((ConflationClass.isDeflation_iff _ φ.hom).symm.trans (E.shortComplex_isDeflation_iff φ.hom))
  constructor
  · rintro ⟨X, i, zero, hD⟩
    exact ⟨X.obj, i.hom, by simpa using (ι E.toConflationClass).congr_map zero,
      (fullSubcategory_conflation_iff _ _).1 hD⟩
  · rintro ⟨X, i, zero, hD⟩
    -- The componentwise kernel `X` of `φ` is a conflation by the `3 × 3` lemma for the top row.
    obtain ⟨c₁, c₂, c₃⟩ := (E.shortComplex_conflation_iff _).1 hD
    have hX : E.Conflation X := E.conflation_X₁_of_conflation_X₃ c₁ c₂ c₃ T.property S.property
    exact ⟨⟨X, hX⟩, ObjectProperty.homMk i, ObjectProperty.hom_ext _ (by simpa using zero),
      (fullSubcategory_conflation_iff _ _).2 hD⟩

/-- A morphism of conflations is an inflation as soon as its subobject and quotient components are
inflations. -/
theorem conflationCategory_isInflation_iff_τ₁_τ₃ {S T : E.ConflationCategory} (φ : S ⟶ T) :
    E.conflationCategory.IsInflation φ ↔ E.IsInflation φ.hom.τ₁ ∧ E.IsInflation φ.hom.τ₃ :=
  (conflationCategory_isInflation_iff φ).trans ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1,
    isInflation_τ₂_of_isInflation_τ₁_of_isInflation_τ₃ φ.hom S.property T.property h.1 h.2, h.2⟩⟩

/-- A morphism of conflations is a deflation as soon as its subobject and quotient components are
deflations. -/
theorem conflationCategory_isDeflation_iff_τ₁_τ₃ {S T : E.ConflationCategory} (φ : S ⟶ T) :
    E.conflationCategory.IsDeflation φ ↔ E.IsDeflation φ.hom.τ₁ ∧ E.IsDeflation φ.hom.τ₃ :=
  (conflationCategory_isDeflation_iff φ).trans ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1,
    isDeflation_τ₂_of_isDeflation_τ₁_of_isDeflation_τ₃ φ.hom S.property T.property h.1 h.2, h.2⟩⟩

namespace ConflationCategory

section CobaseChange

variable (S : E.ConflationCategory) {X' Q : C} {u : S.obj.X₁ ⟶ X'} {v : S.obj.X₂ ⟶ Q} {w : X' ⟶ Q}
  (sq : IsPushout S.obj.f u v w)

/-- The cobase change `X' ⟶ Q ⟶ X₃` of a conflation `X₁ ⟶ X₂ ⟶ X₃` along a morphism
`u : X₁ ⟶ X'`, as an object of the category of conflations. -/
-- Exposed, like `biprodShortComplexFunctor`, so that the terms of the cobase change reduce to `X'`,
-- `Q` and `S.obj.X₃`: the statements below about its arrows, and about the components of
-- `toCobaseChange`, need this to elaborate.
@[expose] noncomputable def cobaseChange : E.ConflationCategory :=
  ⟨.mk w (cobaseChangeπ S.obj sq) (by simp),
    TauCeti.cobaseChange_def S.obj sq ▸ E.conflation_cobaseChange S.property sq⟩

@[simp] theorem cobaseChange_obj_X₁ : (cobaseChange S sq).obj.X₁ = X' := (rfl)
@[simp] theorem cobaseChange_obj_X₂ : (cobaseChange S sq).obj.X₂ = Q := (rfl)
@[simp] theorem cobaseChange_obj_X₃ : (cobaseChange S sq).obj.X₃ = S.obj.X₃ := (rfl)
@[simp] theorem cobaseChange_obj_f : (cobaseChange S sq).obj.f = w := (rfl)
@[simp] theorem cobaseChange_obj_g : (cobaseChange S sq).obj.g = cobaseChangeπ S.obj sq := (rfl)

/-- The morphism from a conflation to its cobase change, which is the identity on quotients. -/
noncomputable def toCobaseChange : S ⟶ cobaseChange S sq :=
  homMk u v (𝟙 _) sq.w.symm ((inl_cobaseChangeπ S.obj sq).trans (Category.comp_id _).symm)

@[simp]
theorem toCobaseChange_hom_τ₁ : (toCobaseChange S sq).hom.τ₁ = u :=
  homMk_hom_τ₁ _ _ _ _ _

@[simp]
theorem toCobaseChange_hom_τ₂ : (toCobaseChange S sq).hom.τ₂ = v :=
  homMk_hom_τ₂ _ _ _ _ _

@[simp]
theorem toCobaseChange_hom_τ₃ : (toCobaseChange S sq).hom.τ₃ = 𝟙 S.obj.X₃ :=
  homMk_hom_τ₃ _ _ _ _ _

end CobaseChange

section BaseChange

variable (S : E.ConflationCategory) {Z' Q : C} {u : Z' ⟶ S.obj.X₃} {v : Q ⟶ S.obj.X₂} {w : Q ⟶ Z'}
  (sq : IsPullback v w S.obj.g u)

/-- The base change `X₁ ⟶ Q ⟶ Z'` of a conflation `X₁ ⟶ X₂ ⟶ X₃` along a morphism
`u : Z' ⟶ X₃`, as an object of the category of conflations. -/
-- Exposed for the same reason as `cobaseChange`.
@[expose] noncomputable def baseChange : E.ConflationCategory :=
  ⟨.mk (baseChangeι S.obj sq) w (by simp),
    TauCeti.baseChange_def S.obj sq ▸ E.conflation_baseChange S.property sq⟩

@[simp] theorem baseChange_obj_X₁ : (baseChange S sq).obj.X₁ = S.obj.X₁ := (rfl)
@[simp] theorem baseChange_obj_X₂ : (baseChange S sq).obj.X₂ = Q := (rfl)
@[simp] theorem baseChange_obj_X₃ : (baseChange S sq).obj.X₃ = Z' := (rfl)
@[simp] theorem baseChange_obj_f : (baseChange S sq).obj.f = baseChangeι S.obj sq := (rfl)
@[simp] theorem baseChange_obj_g : (baseChange S sq).obj.g = w := (rfl)

/-- The morphism from the base change of a conflation to the conflation, which is the identity on
subobjects. -/
noncomputable def fromBaseChange : baseChange S sq ⟶ S :=
  homMk (𝟙 _) v u ((Category.id_comp _).trans (baseChangeι_fst S.obj sq).symm) sq.w

@[simp]
theorem fromBaseChange_hom_τ₁ : (fromBaseChange S sq).hom.τ₁ = 𝟙 S.obj.X₁ :=
  homMk_hom_τ₁ _ _ _ _ _

@[simp]
theorem fromBaseChange_hom_τ₂ : (fromBaseChange S sq).hom.τ₂ = v :=
  homMk_hom_τ₂ _ _ _ _ _

@[simp]
theorem fromBaseChange_hom_τ₃ : (fromBaseChange S sq).hom.τ₃ = u :=
  homMk_hom_τ₃ _ _ _ _ _

end BaseChange

end ConflationCategory

/-- **Lifting along a morphism of conflations with invertible subobject component.** Let `π : S ⟶ T`
be a morphism of conflations whose component on subobjects is an isomorphism, so that its right
square is a pullback. Then a morphism `a : U ⟶ T` lifts along `π` uniquely, once compatible lifts
`c₁` and `c₃` of its components on subobjects and quotients are given. -/
theorem existsUnique_comp_eq_of_isIso_τ₁ {S T U : E.ConflationCategory} (π : S ⟶ T)
    [IsIso π.hom.τ₁] (a : U ⟶ T) {c₁ : U.obj.X₁ ⟶ S.obj.X₁} {c₃ : U.obj.X₃ ⟶ S.obj.X₃}
    (h₁ : c₁ ≫ π.hom.τ₁ = a.hom.τ₁) (h₃ : c₃ ≫ π.hom.τ₃ = a.hom.τ₃) :
    ∃! c : U ⟶ S, c.hom.τ₁ = c₁ ∧ c.hom.τ₃ = c₃ ∧ c ≫ π = a := by
  have sq := E.isPullback_of_conflation_of_isIso₁ π.hom S.property T.property
  have w : a.hom.τ₂ ≫ T.obj.g = (U.obj.g ≫ c₃) ≫ π.hom.τ₃ := by
    rw [a.hom.comm₂₃, Category.assoc, h₃]
  refine ⟨homMk c₁ (sq.lift a.hom.τ₂ (U.obj.g ≫ c₃) w) c₃
    (sq.hom_ext (by simp [← π.hom.comm₁₂, reassoc_of% h₁, a.hom.comm₁₂]) (by simp)) (by simp),
    ⟨by simp, by simp, ?_⟩, fun c ⟨hc₁, hc₃, hc⟩ ↦ ?_⟩
  · exact ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ (by simpa) (by simp) (by simpa))
  · subst hc
    refine ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ (by simpa) ?_ (by simpa))
    exact sq.hom_ext (by simp) (by simp [c.hom.comm₂₃, hc₃])

/-- **Extending along a morphism of conflations with invertible quotient component.** Let
`ι : S ⟶ T` be a morphism of conflations whose component on quotients is an isomorphism, so that its
left square is a pushout. Then a morphism `a : S ⟶ U` extends along `ι` uniquely, once compatible
extensions `c₁` and `c₃` of its components on subobjects and quotients are given. -/
theorem existsUnique_comp_eq_of_isIso_τ₃ {S T U : E.ConflationCategory} (ι : S ⟶ T)
    [IsIso ι.hom.τ₃] (a : S ⟶ U) {c₁ : T.obj.X₁ ⟶ U.obj.X₁} {c₃ : T.obj.X₃ ⟶ U.obj.X₃}
    (h₁ : ι.hom.τ₁ ≫ c₁ = a.hom.τ₁) (h₃ : ι.hom.τ₃ ≫ c₃ = a.hom.τ₃) :
    ∃! c : T ⟶ U, c.hom.τ₁ = c₁ ∧ c.hom.τ₃ = c₃ ∧ ι ≫ c = a := by
  have sq := E.isPushout_of_conflation_of_isIso₃ ι.hom S.property T.property
  have w : S.obj.f ≫ a.hom.τ₂ = ι.hom.τ₁ ≫ c₁ ≫ U.obj.f := by
    rw [← a.hom.comm₁₂, reassoc_of% h₁]
  refine ⟨homMk c₁ (sq.desc a.hom.τ₂ (c₁ ≫ U.obj.f) w) c₃ (by simp)
    (sq.hom_ext (by simp [ι.hom.comm₂₃_assoc, h₃, a.hom.comm₂₃]) (by simp)),
    ⟨by simp, by simp, ?_⟩, fun c ⟨hc₁, hc₃, hc⟩ ↦ ?_⟩
  · exact ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ (by simpa) (by simp) (by simpa))
  · subst hc
    refine ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ (by simpa) ?_ (by simpa))
    exact sq.hom_ext (by simp) (by simp [← c.hom.comm₁₂, hc₁])

variable (E)

/-- The subobject functor from conflations is exact. -/
theorem isConflationExact_π₁_conflationCategory :
    E.conflationCategory.IsConflationExact E (π₁ E.toConflationClass) :=
  ⟨fun hD => ((conflationCategory_conflation_iff _).1 hD).1⟩

/-- The total object functor from conflations is exact. -/
theorem isConflationExact_π₂_conflationCategory :
    E.conflationCategory.IsConflationExact E (π₂ E.toConflationClass) :=
  ⟨fun hD => ((conflationCategory_conflation_iff _).1 hD).2.1⟩

/-- The quotient functor from conflations is exact. -/
theorem isConflationExact_π₃_conflationCategory :
    E.conflationCategory.IsConflationExact E (π₃ E.toConflationClass) :=
  ⟨fun hD => ((conflationCategory_conflation_iff _).1 hD).2.2⟩

/-- The inclusion of conflations into short complexes is exact for the componentwise exact
structure. -/
theorem isConflationExact_ι_conflationCategory :
    E.conflationCategory.IsConflationExact E.shortComplex (ι E.toConflationClass) :=
  isConflationExact_ι E.isExtensionClosed_conflation

/-- The inclusion of conflations into short complexes reflects conflations. -/
theorem reflectsConflations_ι_conflationCategory :
    E.conflationCategory.ReflectsConflations E.shortComplex (ι E.toConflationClass) :=
  reflectsConflations_ι E.isExtensionClosed_conflation

variable {E} {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B]
  [HasBinaryBiproducts B] {E' : ExactStructure B}

/-- **Exact functors to conflations.** A functor to the category of conflations is exact exactly
when its subobject and quotient components are exact. Its total object component is then exact
too, by `TauCeti.ExactStructure.isConflationExact_π₂_conflationCategory`. -/
theorem isConflationExact_conflationCategory_iff (F : B ⥤ E.ConflationCategory) [F.Additive] :
    E'.IsConflationExact E.conflationCategory F ↔
      E'.IsConflationExact E (F ⋙ π₁ E.toConflationClass) ∧
        E'.IsConflationExact E (F ⋙ π₃ E.toConflationClass) := by
  refine ⟨fun hF => ⟨hF.comp (isConflationExact_π₁_conflationCategory E),
    hF.comp (isConflationExact_π₃_conflationCategory E)⟩, fun ⟨h₁, h₃⟩ => ⟨fun {D} hD => ?_⟩⟩
  have c₁ := h₁.map_conflation hD
  have c₃ := h₃.map_conflation hD
  -- The rows of the `3 × 3` diagram `(D.map F).map ι` are the conflations `F.obj D.Xᵢ`, and its
  -- columns are the images of `D` under the three component functors of `F`. Its outer columns
  -- are conflations, so its middle column is one by the `3 × 3` lemma for the middle column.
  exact (conflationCategory_conflation_iff _).2 ⟨c₁,
    E.conflation_map_π₂_of_conflation_map_π₁_of_conflation_map_π₃
      (D := (D.map F).map (ι E.toConflationClass)) (F.obj D.X₁).property
      (F.obj D.X₂).property (F.obj D.X₃).property c₁ c₃, c₃⟩

/-- In a pointwise conflation `F₁ ⟶ F₂ ⟶ F₃` of additive functors, if `F₁` and `F₃` are exact, then
so is `F₂`. -/
theorem isConflationExact_X₂_of_X₁_of_X₃ (S : ShortComplex (B ⥤ C))
    (hS : ∀ X, E.Conflation (S.map ((evaluation B C).obj X))) [S.X₁.Additive] [S.X₂.Additive]
    [S.X₃.Additive] (h₁ : E'.IsConflationExact E S.X₁) (h₃ : E'.IsConflationExact E S.X₃) :
    E'.IsConflationExact E S.X₂ :=
  -- The three components of `lift S hS` are the `S.Xᵢ` by definition (`lift_comp_π₁`,
  -- `lift_comp_π₂`, `lift_comp_π₃`).
  ((isConflationExact_conflationCategory_iff (lift S hS)).2 ⟨h₁, h₃⟩).comp
    (isConflationExact_π₂_conflationCategory E)

/-- In a pointwise conflation `F₁ ⟶ F₂ ⟶ F₃` of additive functors, if `F₂` and `F₃` are exact, then
so is `F₁`. -/
theorem isConflationExact_X₁_of_X₂_of_X₃ (S : ShortComplex (B ⥤ C))
    (hS : ∀ X, E.Conflation (S.map ((evaluation B C).obj X))) [S.X₁.Additive] [S.X₂.Additive]
    [S.X₃.Additive] (h₂ : E'.IsConflationExact E S.X₂) (h₃ : E'.IsConflationExact E S.X₃) :
    E'.IsConflationExact E S.X₁ where
  -- The `3 × 3` diagram with rows `D.map S.Xᵢ` has the values of `S` as its columns.
  map_conflation {D} hD := E.conflation_X₁_of_conflation_X₃
    (D := .mk (D.mapNatTrans S.f) (D.mapNatTrans S.g) (by ext <;> simp [← NatTrans.comp_app]))
    (hS D.X₁) (hS D.X₂) (hS D.X₃) (h₃.map_conflation hD) (h₂.map_conflation hD)

/-- The functors `F i` of an admissible filtration of additive functors which starts at zero are
exact, if the quotients `G i` of `F i ⟶ F (i + 1)` are. -/
theorem isConflationExact_of_filtration {m : ℕ} (F : Fin (m + 1) → B ⥤ C) (G : Fin m → B ⥤ C)
    [∀ i, (F i).Additive] [∀ i, (G i).Additive] (ι : ∀ i, F i.castSucc ⟶ F i.succ)
    (π : ∀ i, F i.succ ⟶ G i) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (h₀ : ∀ X, IsZero ((F 0).obj X)) (hG : ∀ i, E'.IsConflationExact E (G i))
    (i : Fin (m + 1)) : E'.IsConflationExact E (F i) := by
  induction i using Fin.induction with
  | zero => exact isConflationExact_of_isZero h₀
  | succ i ih => exact isConflationExact_X₂_of_X₁_of_X₃ (.mk (ι i) (π i) (w i)) (hS i) ih (hG i)

/-- Let `Z 0 ⟶ F 0 ⟶ F 1 ⟶ ⋯ ⟶ F (m - 1) ⟶ 0` be an admissibly exact sequence of additive functors:
it is spliced from pointwise conflations `Z i ⟶ F i ⟶ Z (i + 1)`, and `Z m = 0`. If the `F i` are
exact, then so are the `Z i`. -/
theorem isConflationExact_of_resolution {m : ℕ} (Z : Fin (m + 1) → B ⥤ C) (F : Fin m → B ⥤ C)
    [∀ i, (Z i).Additive] [∀ i, (F i).Additive] (ι : ∀ i, Z i.castSucc ⟶ F i)
    (π : ∀ i, F i ⟶ Z i.succ) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (hm : ∀ X, IsZero ((Z (Fin.last m)).obj X)) (hF : ∀ i, E'.IsConflationExact E (F i))
    (i : Fin (m + 1)) : E'.IsConflationExact E (Z i) := by
  induction i using Fin.reverseInduction with
  | last => exact isConflationExact_of_isZero hm
  | cast i ih => exact isConflationExact_X₁_of_X₂_of_X₃ (.mk (ι i) (π i) (w i)) (hS i) (hF i) ih

namespace ConflationCategory

/-- **Conflations of exact functors.** A short complex `F₁ ⟶ F₂ ⟶ F₃` of additive functors which
is a conflation at every object lifts to an exact functor to the category of conflations as soon
as `F₁` and `F₃` are exact. -/
theorem isConflationExact_lift (S : ShortComplex (B ⥤ C))
    (hS : ∀ X, E.Conflation (S.map ((evaluation B C).obj X))) [S.X₁.Additive] [S.X₂.Additive]
    [S.X₃.Additive] (h₁ : E'.IsConflationExact E S.X₁) (h₃ : E'.IsConflationExact E S.X₃) :
    E'.IsConflationExact E.conflationCategory (lift S hS) :=
  -- The subobject and quotient components of `lift S hS` are `S.X₁` and `S.X₃` by definition
  -- (`lift_comp_π₁`, `lift_comp_π₃`).
  (isConflationExact_conflationCategory_iff _).2 ⟨h₁, h₃⟩

variable (E)

section Split

open ZeroObject

/-- The conflation `X ⟶ X ⟶ 0`, as an object of the category of conflations. -/
noncomputable abbrev idZero (X : C) : E.ConflationCategory :=
  ⟨.mk (𝟙 X) (0 : X ⟶ 0) (by simp), E.conflation_id_zero X⟩

/-- The conflation `0 ⟶ Z ⟶ Z`, as an object of the category of conflations. -/
noncomputable abbrev zeroId (Z : C) : E.ConflationCategory :=
  ⟨.mk (0 : 0 ⟶ Z) (𝟙 Z) (by simp), E.conflation_zero_id Z⟩

/-- **A conflation is an extension of its outer terms.** In the exact category of conflations, a
conflation `X ⟶ Y ⟶ Z` is an extension of the conflation `0 ⟶ Z ⟶ Z` by the conflation
`X ⟶ X ⟶ 0`. -/
theorem conflation_idZero_zeroId (S : E.ConflationCategory) :
    E.conflationCategory.Conflation
      (ShortComplex.mk (homMk (𝟙 _) S.obj.f 0 : idZero E S.obj.X₁ ⟶ S)
        (homMk 0 S.obj.g (𝟙 _) : S ⟶ zeroId E S.obj.X₃) (by ext; simp)) :=
  (conflationCategory_conflation_iff _).2
    ⟨E.conflation_mk_of_eq (E.conflation_id_zero _) (by simp) (by simp),
      E.conflation_mk_of_eq S.property (by simp) (by simp),
      E.conflation_mk_of_eq (E.conflation_zero_id _) (by simp) (by simp)⟩

end Split

/-- The split-sequence functor `(X, Z) ↦ (X ⟶ X ⊞ Z ⟶ Z)` from pairs of objects to conflations,
the lift of the split short complex `fst ⟶ fst ⊞ snd ⟶ snd` of functors `C × C ⥤ C` whose middle
term is the pointwise biproduct. -/
@[expose] noncomputable def biprodShortComplexFunctor : C × C ⥤ E.ConflationCategory :=
  lift (.mk _ _ (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
    (CategoryTheory.Prod.snd C C)).inl_snd) fun X ↦ E.conflation_biprodShortComplex X.1 X.2

@[simp]
theorem biprodShortComplexFunctor_obj_obj (X : C × C) :
    ((biprodShortComplexFunctor E).obj X).obj = biprodShortComplex X.1 X.2 :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctor_map_hom_τ₁ {X Y : C × C} (φ : X ⟶ Y) :
    ((biprodShortComplexFunctor E).map φ).hom.τ₁ = φ.1 :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctor_map_hom_τ₂ {X Y : C × C} (φ : X ⟶ Y) :
    ((biprodShortComplexFunctor E).map φ).hom.τ₂ = biprod.map φ.1 φ.2 :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctor_map_hom_τ₃ {X Y : C × C} (φ : X ⟶ Y) :
    ((biprodShortComplexFunctor E).map φ).hom.τ₃ = φ.2 :=
  (rfl)

/-- The split-sequence functor is additive. -/
instance : (biprodShortComplexFunctor E).Additive :=
  lift_additive _ _

/-- The split-sequence functor is exact: on a pair of conflations, its subobject and quotient
components are the two conflations. -/
theorem isConflationExact_biprodShortComplexFunctor :
    (E.prod E).IsConflationExact E.conflationCategory (biprodShortComplexFunctor E) :=
  -- The subobject and quotient components of the split-sequence functor are the two projections
  -- `C × C ⥤ C` by definition (`lift_comp_π₁`, `lift_comp_π₃`).
  (isConflationExact_conflationCategory_iff _).2
    ⟨isConflationExact_fst_prod E E, isConflationExact_snd_prod E E⟩

/-- The split-sequence functor is a section of the pair `(π₁, π₃)` of the subobject and quotient
functors. -/
theorem biprodShortComplexFunctor_comp_prod' :
    biprodShortComplexFunctor E ⋙ (π₁ E.toConflationClass).prod' (π₃ E.toConflationClass) =
      𝟭 (C × C) :=
  (rfl)

/-- The total object of the split sequence is the biproduct: the composite of the split-sequence
functor with the total object functor, which is the pointwise biproduct of the two projections
`C × C ⥤ C` (`lift_comp_π₂`), is isomorphic to their biproduct in the functor category. -/
noncomputable def biprodShortComplexFunctorCompπ₂Iso :
    biprodShortComplexFunctor E ⋙ π₂ E.toConflationClass ≅
      CategoryTheory.Prod.fst C C ⊞ CategoryTheory.Prod.snd C C :=
  biprod.uniqueUpToIso _ _
    (pointwiseBinaryBicone.isBilimit (CategoryTheory.Prod.fst C C) (CategoryTheory.Prod.snd C C))

@[simp]
theorem biprodShortComplexFunctorCompπ₂Iso_hom :
    (biprodShortComplexFunctorCompπ₂Iso E).hom =
      biprod.lift (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
        (CategoryTheory.Prod.snd C C)).fst (pointwiseBinaryBicone _ _).snd :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctorCompπ₂Iso_inv :
    (biprodShortComplexFunctorCompπ₂Iso E).inv =
      biprod.desc (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
        (CategoryTheory.Prod.snd C C)).inl (pointwiseBinaryBicone _ _).inr :=
  (rfl)

/-- The functor to conflations given by the split conflation `F₁ ⟶ F₁ ⊞ F₃ ⟶ F₃` of two exact
functors is exact. -/
theorem isConflationExact_prod'_comp_biprodShortComplexFunctor {F₁ F₃ : B ⥤ C} [F₁.Additive]
    [F₃.Additive] (h₁ : E'.IsConflationExact E F₁) (h₃ : E'.IsConflationExact E F₃) :
    E'.IsConflationExact E.conflationCategory (F₁.prod' F₃ ⋙ biprodShortComplexFunctor E) :=
  (h₁.prod' h₃).comp (isConflationExact_biprodShortComplexFunctor E)

section

variable {A : Type u'} [Category.{v'} A] (F₁ F₃ : A ⥤ C)

/-- The total object of the split conflation `F₁ ⟶ F₁ ⊞ F₃ ⟶ F₃` of two functors, which is their
pointwise biproduct (`lift_comp_π₂`), is isomorphic to their biproduct in the functor category. -/
noncomputable def prod'CompBiprodShortComplexFunctorCompπ₂Iso :
    (F₁.prod' F₃ ⋙ biprodShortComplexFunctor E) ⋙ π₂ E.toConflationClass ≅ F₁ ⊞ F₃ :=
  biprod.uniqueUpToIso _ _ (pointwiseBinaryBicone.isBilimit F₁ F₃)

@[simp]
theorem prod'CompBiprodShortComplexFunctorCompπ₂Iso_hom :
    (prod'CompBiprodShortComplexFunctorCompπ₂Iso E F₁ F₃).hom =
      biprod.lift (pointwiseBinaryBicone F₁ F₃).fst (pointwiseBinaryBicone F₁ F₃).snd :=
  (rfl)

@[simp]
theorem prod'CompBiprodShortComplexFunctorCompπ₂Iso_inv :
    (prod'CompBiprodShortComplexFunctorCompπ₂Iso E F₁ F₃).inv =
      biprod.desc (pointwiseBinaryBicone F₁ F₃).inl (pointwiseBinaryBicone F₁ F₃).inr :=
  (rfl)

end

end ConflationCategory

section NotAbelian

open ZeroObject

variable (E)

/-- **The category of conflations is not balanced.** If `C` has a nonzero object `X`, the morphism
`(0 ⟶ X ⟶ X) ⟶ (X ⟶ X ⟶ 0)` of conflations given by the identity of `X` in the middle is a
monomorphism and an epimorphism, but not an isomorphism. -/
theorem not_balanced_conflationCategory {X : C} (hX : ¬ IsZero X) :
    ¬ Balanced E.ConflationCategory := by
  intro _
  let φ : ConflationCategory.zeroId E X ⟶ ConflationCategory.idZero E X := homMk 0 (𝟙 X) 0
  -- A morphism `ψ` with `ψ ≫ φ = 0` vanishes in the middle, hence on the quotient, whose map from
  -- the middle is an epimorphism; dually for `φ ≫ χ = 0`.
  have : Mono φ := Preadditive.mono_of_cancel_zero _ fun {U} ψ hψ => by
    have h₂ : ψ.hom.τ₂ = 0 := by simpa [φ] using congr((($hψ).hom).τ₂)
    refine ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ ((isZero_zero C).eq_of_tgt _ _)
      (by simpa using h₂) ?_)
    rw [← cancel_epi U.obj.g]
    simpa [h₂] using ψ.hom.comm₂₃.symm
  have : Epi φ := Preadditive.epi_of_cancel_zero _ fun {V} χ hχ => by
    have h₂ : χ.hom.τ₂ = 0 := by simpa [φ] using congr((($hχ).hom).τ₂)
    refine ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ ?_ (by simpa using h₂)
      ((isZero_zero C).eq_of_src _ _))
    rw [← cancel_mono V.obj.f]
    simpa [h₂] using χ.hom.comm₁₂
  have : IsIso φ := isIso_of_mono_of_epi φ
  exact hX ((isZero_zero C).of_iso (asIso φ.hom.τ₁).symm)

/-- **The category of conflations is not abelian.** If `C` has a nonzero object, the category of
conflations carries no abelian structure, since an abelian category is balanced. In particular the
exact structure `E.conflationCategory` is not the exact structure of an abelian category. -/
theorem isEmpty_abelian_conflationCategory {X : C} (hX : ¬ IsZero X) :
    IsEmpty (Abelian E.ConflationCategory) := by
  -- An abelian structure makes a category balanced, whatever the preadditive structure it carries.
  have h {D : Type _} [Category D] [Abelian D] : Balanced D := inferInstance
  exact ⟨fun _ => E.not_balanced_conflationCategory hX h⟩

end NotAbelian

end ExactStructure

end TauCeti
