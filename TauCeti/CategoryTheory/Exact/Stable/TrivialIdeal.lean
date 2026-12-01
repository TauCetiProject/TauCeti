/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Exact.Stable.Injective
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# The trivial ideals of an exact category

For an exact structure `E`, a morphism `f : X ⟶ Y` is *projectively trivial* when it factors
through every deflation onto `Y`, and *injectively trivial* when it extends across every
inflation out of `X`. These morphisms form two-sided ideals `𝒫_E` and `ℐ_E` of the category; the
closure under composition is exact base change and cobase change. Morphisms factoring through
relative projectives lie in `𝒫_E`, and morphisms factoring through relative injectives lie in
`ℐ_E`, with equality when `E` has enough relative projectives, respectively injectives. In that
case the comparison functors from the stable categories to `E/𝒫_E` and `E/ℐ_E` are equivalences,
and identify their morphism spaces linearly. An object is relatively projective exactly when its
identity is projectively trivial; dually for relative injectives.

The `Ext¹` descriptions of the two ideals are in
`TauCeti/CategoryTheory/Exact/YonedaExt/TrivialIdeal.lean`.

## Main definitions

* `TauCeti.ExactStructure.projectivelyTrivialIdeal E`: the ideal `𝒫_E` of the morphisms that
  factor through every deflation onto their target.
* `TauCeti.ExactStructure.injectivelyTrivialIdeal E`: the ideal `ℐ_E` of the morphisms that extend
  across every inflation out of their source.
* `TauCeti.ExactStructure.projectiveStableToTrivialFunctor E` and
  `TauCeti.ExactStructure.injectiveStableToTrivialFunctor E`: the full comparison functors from
  the stable categories to `E/𝒫_E` and `E/ℐ_E`, respectively. They are equivalences with enough
  relative projectives and injectives, respectively.
* `TauCeti.ExactStructure.EnoughProjectives.projectiveStableHomLinearEquiv` and
  `TauCeti.ExactStructure.EnoughInjectives.injectiveStableHomLinearEquiv`: the linear
  identifications of stable morphisms with morphisms modulo `𝒫_E` and `ℐ_E`.

## Main results

* `TauCeti.ExactStructure.projectiveStableIdeal_le_projectivelyTrivialIdeal` and
  `TauCeti.ExactStructure.EnoughProjectives.projectivelyTrivialIdeal_eq`: a morphism factoring
  through a relative projective is projectively trivial, and conversely with enough projectives.
* `TauCeti.ExactStructure.injectiveStableIdeal_le_injectivelyTrivialIdeal` and
  `TauCeti.ExactStructure.EnoughInjectives.injectivelyTrivialIdeal_eq`: the dual statements.
* `TauCeti.ExactStructure.id_mem_projectivelyTrivialIdeal_iff` and
  `TauCeti.ExactStructure.id_mem_injectivelyTrivialIdeal_iff`: relative projectives and
  injectives are the objects whose identity is trivial.

## References

* Osamu Iyama, Hiroyuki Nakaoka, Yann Palu, *Auslander–Reiten theory in extriangulated
  categories*, <https://arxiv.org/abs/1805.03776> (v3), Definition 1.21 and Remark 1.22.
* Haruhisa Enomoto, *Classifications of exact structures and Cohen–Macaulay-finite algebras*,
  Adv. Math. **335** (2018), 838–877, <https://arxiv.org/abs/1705.02163>, Section A.2.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable {E : ExactStructure C} {X Y : C}

/-! ### Projectively trivial morphisms -/

variable (E) in
/-- The ideal `𝒫_E` of **projectively trivial** morphisms: the `f : X ⟶ Y` that factor through
every deflation onto `Y`. Equivalently, the base change `f^* : Ext¹_E(Y, W) → Ext¹_E(X, W)` is
zero for every object `W`
(`TauCeti.ExactStructure.mem_projectivelyTrivialIdeal_iff_forall_ext1`). -/
def projectivelyTrivialIdeal : MorphismIdeal C where
  hom X Y :=
    { carrier := {f | ∀ ⦃Y' : C⦄ {p : Y' ⟶ Y}, E.IsDeflation p → ∃ t : X ⟶ Y', t ≫ p = f}
      zero_mem' := fun _ _ _ ↦ ⟨0, zero_comp⟩
      add_mem' := fun ha hb _ _ hp ↦
        have ⟨s, hs⟩ := ha hp
        have ⟨t, ht⟩ := hb hp
        ⟨s + t, by rw [Preadditive.add_comp, hs, ht]⟩
      neg_mem' := fun ha _ _ hp ↦
        have ⟨s, hs⟩ := ha hp
        ⟨-s, by rw [Preadditive.neg_comp, hs]⟩ }
  comp_mem_left f g hg _ _ hp :=
    have ⟨t, ht⟩ := hg hp
    ⟨f ≫ t, by rw [Category.assoc, ht]⟩
  comp_mem_right g hf _ q hq := by
    -- The base change of the deflation `q` along `g` is a deflation onto the source of `g`.
    have : HasPullback q g := E.hasPullbacks_deflations.hasPullback g hq
    obtain ⟨t, ht⟩ := hf (E.isStableUnderBaseChange_deflations.of_isPullback
      (IsPullback.of_hasPullback q g) hq)
    exact ⟨t ≫ pullback.fst q g, by rw [Category.assoc, pullback.condition, reassoc_of% ht]⟩

/-- A morphism is projectively trivial when it factors through every deflation onto its
target. -/
@[simp]
theorem mem_projectivelyTrivialIdeal_iff {f : X ⟶ Y} :
    f ∈ E.projectivelyTrivialIdeal.hom X Y ↔
      ∀ ⦃Y' : C⦄ {p : Y' ⟶ Y}, E.IsDeflation p → ∃ t : X ⟶ Y', t ≫ p = f :=
  Iff.rfl

/-- A morphism factoring through a relative projective is projectively trivial. -/
theorem projectiveStableIdeal_le_projectivelyTrivialIdeal :
    E.projectiveStableIdeal ≤ E.projectivelyTrivialIdeal := by
  refine MorphismIdeal.le_def.mpr fun X Y f hf ↦ ?_
  obtain ⟨Q, hQ, i, p, rfl⟩ :=
    (ObjectProperty.factorsThrough_iff _ _).mp ((mem_projectiveStableIdeal_iff E).mp hf)
  exact mem_projectivelyTrivialIdeal_iff.mpr fun _ q hq ↦
    ⟨i ≫ hQ.factorThru hq p, by simp⟩

/-- **With enough relative projectives, the projectively trivial morphisms are those factoring
through a relative projective**, so that `E/𝒫_E` is the projective stable category. -/
theorem EnoughProjectives.projectivelyTrivialIdeal_eq (h : E.EnoughProjectives) :
    E.projectivelyTrivialIdeal = E.projectiveStableIdeal := by
  refine le_antisymm (MorphismIdeal.le_def.mpr fun X Y f hf ↦ ?_)
    projectiveStableIdeal_le_projectivelyTrivialIdeal
  let P := h.projectivePresentation Y
  obtain ⟨t, ht⟩ := mem_projectivelyTrivialIdeal_iff.mp hf (E.isDeflation_g P.conflation)
  rw [mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
  exact ⟨P.P, P.isProjective, t, P.p, ht.symm⟩

variable (E) in
/-- The canonical functor from the projective stable category to the quotient by projectively
trivial morphisms, induced by the identity on the underlying category. -/
noncomputable abbrev projectiveStableToTrivialFunctor :
    E.ProjectiveStableCategory ⥤ E.projectivelyTrivialIdeal.Quotient :=
  E.projectiveStableIdeal.lift E.projectivelyTrivialIdeal.quotientFunctor (by
    rw [MorphismIdeal.kerIdeal_quotientFunctor]
    exact projectiveStableIdeal_le_projectivelyTrivialIdeal)

/-- The comparison sends a stable class to the class of the same morphism modulo projectively
trivial morphisms. -/
@[simp]
theorem projectiveStableToTrivialFunctor_map (E : ExactStructure C) (f : X ⟶ Y) :
    E.projectiveStableToTrivialFunctor.map (E.projectiveStableFunctor.map f) =
      E.projectivelyTrivialIdeal.quotientFunctor.map f :=
  Quotient.lift_map_functor_map _ _ _ _

/-- The comparison to the quotient by projectively trivial morphisms is full. -/
instance (E : ExactStructure C) : E.projectiveStableToTrivialFunctor.Full :=
  MorphismIdeal.full_lift _ _ _

/-- With enough relative projectives the comparison is an equivalence. -/
theorem EnoughProjectives.projectiveStableToTrivialFunctor_isEquivalence (h : E.EnoughProjectives) :
    E.projectiveStableToTrivialFunctor.IsEquivalence := by
  apply MorphismIdeal.isEquivalence_lift
  rw [MorphismIdeal.kerIdeal_quotientFunctor, h.projectivelyTrivialIdeal_eq]

section LinearProjective

variable (R : Type*) [Semiring R] [Linear R C]

/-- With enough relative projectives, the morphisms between the stable classes of `X` and `Y`
are the morphisms from `X` to `Y` modulo projectively trivial morphisms. -/
noncomputable def EnoughProjectives.projectiveStableHomLinearEquiv (h : E.EnoughProjectives)
    (X Y : C) :
    (E.projectiveStableFunctor.obj X ⟶ E.projectiveStableFunctor.obj Y) ≃ₗ[R]
      (E.projectivelyTrivialIdeal.quotientFunctor.obj X ⟶
        E.projectivelyTrivialIdeal.quotientFunctor.obj Y) :=
  letI := h.projectiveStableToTrivialFunctor_isEquivalence
  -- The comparison functor sends the stable class of an object to its class modulo projectively
  -- trivial morphisms, by the definition of a functor induced on a quotient.
  E.projectiveStableToTrivialFunctor.homLinearEquiv R (E.projectiveStableFunctor.obj X)
    (E.projectiveStableFunctor.obj Y)

/-- The comparison of morphism spaces is the comparison functor on stable morphisms. -/
@[simp]
theorem EnoughProjectives.projectiveStableHomLinearEquiv_apply (h : E.EnoughProjectives)
    (g : E.projectiveStableFunctor.obj X ⟶ E.projectiveStableFunctor.obj Y) :
    h.projectiveStableHomLinearEquiv R X Y g = E.projectiveStableToTrivialFunctor.map g :=
  letI := h.projectiveStableToTrivialFunctor_isEquivalence
  Functor.homLinearEquiv_apply R _ _

/-- The comparison of morphism spaces sends a stable class to the class of the same morphism
modulo projectively trivial morphisms. -/
theorem EnoughProjectives.projectiveStableHomLinearEquiv_map (h : E.EnoughProjectives)
    (f : X ⟶ Y) :
    h.projectiveStableHomLinearEquiv R X Y (E.projectiveStableFunctor.map f) =
      E.projectivelyTrivialIdeal.quotientFunctor.map f :=
  letI := h.projectiveStableToTrivialFunctor_isEquivalence
  (Functor.homLinearEquiv_apply R _ _).trans (E.projectiveStableToTrivialFunctor_map f)

/-- The inverse comparison sends the class of a morphism modulo projectively trivial morphisms
to its stable class. -/
@[simp]
theorem EnoughProjectives.projectiveStableHomLinearEquiv_symm_map (h : E.EnoughProjectives)
    (f : X ⟶ Y) :
    (h.projectiveStableHomLinearEquiv R X Y).symm
        (E.projectivelyTrivialIdeal.quotientFunctor.map f) =
      E.projectiveStableFunctor.map f := by
  rw [LinearEquiv.symm_apply_eq, h.projectiveStableHomLinearEquiv_map R f]

end LinearProjective

/-- **An object is relatively projective exactly when its identity is projectively trivial.** -/
@[simp high]
theorem id_mem_projectivelyTrivialIdeal_iff (X : C) :
    𝟙 X ∈ E.projectivelyTrivialIdeal.hom X X ↔ E.isProjective X := by
  refine ⟨fun h ↦ isProjective_iff.mpr fun Y' Y p hp g ↦ ?_, fun hX ↦ ?_⟩
  · have hg := E.projectivelyTrivialIdeal.comp_mem_right g h
    rw [Category.id_comp] at hg
    exact mem_projectivelyTrivialIdeal_iff.mp hg hp
  · refine MorphismIdeal.le_def.mp projectiveStableIdeal_le_projectivelyTrivialIdeal _ ?_
    rw [mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
    exact ⟨X, hX, 𝟙 X, 𝟙 X, by simp⟩

variable (E) in
/-- An object is zero modulo projectively trivial morphisms exactly when it is relatively
projective. -/
theorem isZero_projectivelyTrivialIdeal_quotientFunctor_obj_iff (X : C) :
    IsZero (E.projectivelyTrivialIdeal.quotientFunctor.obj X) ↔ E.isProjective X :=
  (E.projectivelyTrivialIdeal.isZero_quotientFunctor_obj_iff X).trans
    (E.id_mem_projectivelyTrivialIdeal_iff X)

/-! ### Injectively trivial morphisms -/

variable (E) in
/-- The ideal `ℐ_E` of **injectively trivial** morphisms: the `f : X ⟶ Y` that extend across
every inflation out of `X`. Equivalently, the cobase change `f_* : Ext¹_E(W, X) → Ext¹_E(W, Y)`
is zero for every object `W`
(`TauCeti.ExactStructure.mem_injectivelyTrivialIdeal_iff_forall_ext1`). -/
def injectivelyTrivialIdeal : MorphismIdeal C where
  hom X Y :=
    { carrier := {f | ∀ ⦃X' : C⦄ {i : X ⟶ X'}, E.IsInflation i → ∃ t : X' ⟶ Y, i ≫ t = f}
      zero_mem' := fun _ _ _ ↦ ⟨0, comp_zero⟩
      add_mem' := fun ha hb _ _ hi ↦
        have ⟨s, hs⟩ := ha hi
        have ⟨t, ht⟩ := hb hi
        ⟨s + t, by rw [Preadditive.comp_add, hs, ht]⟩
      neg_mem' := fun ha _ _ hi ↦
        have ⟨s, hs⟩ := ha hi
        ⟨-s, by rw [Preadditive.comp_neg, hs]⟩ }
  comp_mem_left f g hg _ j hj := by
    -- The cobase change of the inflation `j` along `f` is an inflation out of the target of `f`.
    have : HasPushout j f := E.hasPushouts_inflations.hasPushout f hj
    obtain ⟨t, ht⟩ := hg (E.isStableUnderCobaseChange_inflations.of_isPushout
      (IsPushout.of_hasPushout j f).flip hj)
    exact ⟨pushout.inl j f ≫ t, by rw [← Category.assoc, pushout.condition, Category.assoc, ht]⟩
  comp_mem_right g hf _ _ hi :=
    have ⟨t, ht⟩ := hf hi
    ⟨t ≫ g, by rw [← Category.assoc, ht]⟩

/-- A morphism is injectively trivial when it extends across every inflation out of its
source. -/
@[simp]
theorem mem_injectivelyTrivialIdeal_iff {f : X ⟶ Y} :
    f ∈ E.injectivelyTrivialIdeal.hom X Y ↔
      ∀ ⦃X' : C⦄ {i : X ⟶ X'}, E.IsInflation i → ∃ t : X' ⟶ Y, i ≫ t = f :=
  Iff.rfl

/-- A morphism factoring through a relative injective is injectively trivial. -/
theorem injectiveStableIdeal_le_injectivelyTrivialIdeal :
    E.injectiveStableIdeal ≤ E.injectivelyTrivialIdeal := by
  refine MorphismIdeal.le_def.mpr fun X Y f hf ↦ ?_
  obtain ⟨I, hI, a, b, rfl⟩ :=
    (ObjectProperty.factorsThrough_iff _ _).mp ((mem_injectiveStableIdeal_iff E).mp hf)
  exact mem_injectivelyTrivialIdeal_iff.mpr fun _ i hi ↦
    ⟨hI.factorThru hi a ≫ b, by simp⟩

/-- **With enough relative injectives, the injectively trivial morphisms are those factoring
through a relative injective**, so that `E/ℐ_E` is the injective stable category. -/
theorem EnoughInjectives.injectivelyTrivialIdeal_eq (h : E.EnoughInjectives) :
    E.injectivelyTrivialIdeal = E.injectiveStableIdeal := by
  refine le_antisymm (MorphismIdeal.le_def.mpr fun X Y f hf ↦ ?_)
    injectiveStableIdeal_le_injectivelyTrivialIdeal
  let P := h.injectivePresentation X
  rw [mem_injectiveStableIdeal_iff,
    E.factorsThrough_injective_iff_exists_extension P.i (E.isInflation_f P.conflation)
      P.isInjective]
  exact mem_injectivelyTrivialIdeal_iff.mp hf (E.isInflation_f P.conflation)

variable (E) in
/-- The canonical functor from the injective stable category to the quotient by injectively
trivial morphisms, induced by the identity on the underlying category. -/
noncomputable abbrev injectiveStableToTrivialFunctor :
    E.InjectiveStableCategory ⥤ E.injectivelyTrivialIdeal.Quotient :=
  E.injectiveStableIdeal.lift E.injectivelyTrivialIdeal.quotientFunctor (by
    rw [MorphismIdeal.kerIdeal_quotientFunctor]
    exact injectiveStableIdeal_le_injectivelyTrivialIdeal)

/-- The comparison sends a stable class to the class of the same morphism modulo injectively
trivial morphisms. -/
@[simp]
theorem injectiveStableToTrivialFunctor_map (E : ExactStructure C) (f : X ⟶ Y) :
    E.injectiveStableToTrivialFunctor.map (E.injectiveStableFunctor.map f) =
      E.injectivelyTrivialIdeal.quotientFunctor.map f :=
  Quotient.lift_map_functor_map _ _ _ _

/-- The comparison to the quotient by injectively trivial morphisms is full. -/
instance (E : ExactStructure C) : E.injectiveStableToTrivialFunctor.Full :=
  MorphismIdeal.full_lift _ _ _

/-- With enough relative injectives the comparison is an equivalence. -/
theorem EnoughInjectives.injectiveStableToTrivialFunctor_isEquivalence (h : E.EnoughInjectives) :
    E.injectiveStableToTrivialFunctor.IsEquivalence := by
  apply MorphismIdeal.isEquivalence_lift
  rw [MorphismIdeal.kerIdeal_quotientFunctor, h.injectivelyTrivialIdeal_eq]

section Linear

variable (R : Type*) [Semiring R] [Linear R C]

/-- With enough relative injectives, the morphisms between the stable classes of `X` and `Y`
are the morphisms from `X` to `Y` modulo injectively trivial morphisms. -/
noncomputable def EnoughInjectives.injectiveStableHomLinearEquiv (h : E.EnoughInjectives)
    (X Y : C) :
    (E.injectiveStableFunctor.obj X ⟶ E.injectiveStableFunctor.obj Y) ≃ₗ[R]
      (E.injectivelyTrivialIdeal.quotientFunctor.obj X ⟶
        E.injectivelyTrivialIdeal.quotientFunctor.obj Y) :=
  letI := h.injectiveStableToTrivialFunctor_isEquivalence
  -- The comparison functor sends the stable class of an object to its class modulo injectively
  -- trivial morphisms, by the definition of a functor induced on a quotient.
  E.injectiveStableToTrivialFunctor.homLinearEquiv R (E.injectiveStableFunctor.obj X)
    (E.injectiveStableFunctor.obj Y)

/-- The comparison of morphism spaces is the comparison functor on stable morphisms. -/
@[simp]
theorem EnoughInjectives.injectiveStableHomLinearEquiv_apply (h : E.EnoughInjectives)
    (g : E.injectiveStableFunctor.obj X ⟶ E.injectiveStableFunctor.obj Y) :
    h.injectiveStableHomLinearEquiv R X Y g = E.injectiveStableToTrivialFunctor.map g :=
  letI := h.injectiveStableToTrivialFunctor_isEquivalence
  Functor.homLinearEquiv_apply R _ _

/-- The comparison of morphism spaces sends a stable class to the class of the same morphism
modulo injectively trivial morphisms. -/
theorem EnoughInjectives.injectiveStableHomLinearEquiv_map (h : E.EnoughInjectives)
    (f : X ⟶ Y) :
    h.injectiveStableHomLinearEquiv R X Y (E.injectiveStableFunctor.map f) =
      E.injectivelyTrivialIdeal.quotientFunctor.map f :=
  letI := h.injectiveStableToTrivialFunctor_isEquivalence
  (Functor.homLinearEquiv_apply R _ _).trans (E.injectiveStableToTrivialFunctor_map f)

/-- The inverse comparison sends the class of a morphism modulo injectively trivial morphisms
to its stable class. -/
@[simp]
theorem EnoughInjectives.injectiveStableHomLinearEquiv_symm_map (h : E.EnoughInjectives)
    (f : X ⟶ Y) :
    (h.injectiveStableHomLinearEquiv R X Y).symm
        (E.injectivelyTrivialIdeal.quotientFunctor.map f) =
      E.injectiveStableFunctor.map f := by
  rw [LinearEquiv.symm_apply_eq, h.injectiveStableHomLinearEquiv_map R f]

end Linear

/-- **An object is relatively injective exactly when its identity is injectively trivial.** -/
@[simp high]
theorem id_mem_injectivelyTrivialIdeal_iff (X : C) :
    𝟙 X ∈ E.injectivelyTrivialIdeal.hom X X ↔ E.isInjective X := by
  refine ⟨fun h ↦ isInjective_iff.mpr fun Y Y' i hi g ↦ ?_, fun hX ↦ ?_⟩
  · have hg := E.injectivelyTrivialIdeal.comp_mem_left g h
    rw [Category.comp_id] at hg
    exact mem_injectivelyTrivialIdeal_iff.mp hg hi
  · refine MorphismIdeal.le_def.mp injectiveStableIdeal_le_injectivelyTrivialIdeal _ ?_
    rw [mem_injectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
    exact ⟨X, hX, 𝟙 X, 𝟙 X, by simp⟩

variable (E) in
/-- An object is zero modulo injectively trivial morphisms exactly when it is relatively
injective. -/
theorem isZero_injectivelyTrivialIdeal_quotientFunctor_obj_iff (X : C) :
    IsZero (E.injectivelyTrivialIdeal.quotientFunctor.obj X) ↔ E.isInjective X :=
  (E.injectivelyTrivialIdeal.isZero_quotientFunctor_obj_iff X).trans
    (E.id_mem_injectivelyTrivialIdeal_iff X)

end ExactStructure

end TauCeti
