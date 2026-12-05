/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Exact.Stable.Injective
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# The Ext-trivial ideals of an exact category

For an exact structure `E`, a morphism `f : X ⟶ Y` is *projectively trivial* when it kills
`Ext¹` from the left, `f^* = 0 : Ext¹_E(Y, W) → Ext¹_E(X, W)` for every object `W`, and
*injectively trivial* when it kills `Ext¹` from the right, `f_* = 0 : Ext¹_E(W, X) → Ext¹_E(W, Y)`
for every `W`. These morphisms form two-sided ideals `𝒫_E` and `ℐ_E` of the category, and the
quotients `E/𝒫_E` and `E/ℐ_E` are the categories between which an Auslander–Reiten duality is an
equivalence, in exact categories that need not have enough projectives or injectives.

By exactness of the `Hom`–`Ext` sequences at `Hom(X, Y)`, `f` is projectively trivial exactly when
it factors through every deflation onto `Y`, and injectively trivial exactly when it extends
across every inflation out of `X`. The ideals are defined by these lifting and extension
properties, and the `Ext¹` descriptions are theorems. The lifting description compares them with
the ideals of morphisms factoring through relative projectives and relative injectives: those lie
in `𝒫_E` and `ℐ_E` respectively, with equality when `E` has enough relative projectives,
respectively injectives. In that case `E/𝒫_E` is the projective stable category
`TauCeti.ExactStructure.ProjectiveStableCategory`, and `E/ℐ_E` the injective stable category
`TauCeti.ExactStructure.InjectiveStableCategory`. In general an object `X` is relatively projective
exactly when its identity is projectively trivial, that is, when `Ext¹_E(X, -)` vanishes; dually
for relative injectives.

## Main definitions

* `TauCeti.ExactStructure.projectivelyTrivialIdeal E`: the ideal `𝒫_E` of the morphisms that
  factor through every deflation onto their target.
* `TauCeti.ExactStructure.injectivelyTrivialIdeal E`: the ideal `ℐ_E` of the morphisms that extend
  across every inflation out of their source.
* `TauCeti.ExactStructure.projectiveStableToTrivialFunctor E` and
  `TauCeti.ExactStructure.injectiveStableToTrivialFunctor E`: the full comparison functors from
  the stable categories to `E/𝒫_E` and `E/ℐ_E`, respectively. They are equivalences with enough
  relative projectives and injectives, respectively.
* `TauCeti.ExactStructure.EnoughProjectives.projectiveStableHomLinearEquiv`: with enough relative
  projectives, morphisms of the projective stable category are morphisms modulo `𝒫_E`.
* `TauCeti.ExactStructure.EnoughInjectives.injectiveStableHomLinearEquiv`: with enough relative
  injectives, morphisms of the injective stable category are morphisms modulo `ℐ_E`.

## Main results

* `TauCeti.ExactStructure.mem_projectivelyTrivialIdeal_iff_forall_ext1` and
  `TauCeti.ExactStructure.mem_injectivelyTrivialIdeal_iff_forall_ext1`: `f ∈ 𝒫_E` exactly when
  `f^* = 0` on `Ext¹_E(-, W)` for every `W`, and `f ∈ ℐ_E` exactly when `f_* = 0` on
  `Ext¹_E(W, -)` for every `W`.
* `TauCeti.ExactStructure.projectiveStableIdeal_le_projectivelyTrivialIdeal` and
  `TauCeti.ExactStructure.EnoughProjectives.projectivelyTrivialIdeal_eq`: a morphism factoring
  through a relative projective is projectively trivial, and conversely with enough projectives.
* `TauCeti.ExactStructure.injectiveStableIdeal_le_injectivelyTrivialIdeal` and
  `TauCeti.ExactStructure.EnoughInjectives.injectivelyTrivialIdeal_eq`: the dual statements.
* `TauCeti.ExactStructure.isProjective_iff_forall_ext1_eq_zero` and
  `TauCeti.ExactStructure.isInjective_iff_forall_ext1_eq_zero`: relative projectives and
  injectives are detected by the vanishing of `Ext¹`.
* For the split exact structure both ideals are the ideal of all morphisms.
* `TauCeti.ExactStructure.Ext1.pushout_eq_of_quotientFunctor_map_eq` and
  `TauCeti.ExactStructure.Ext1.pushoutLinearEquivOfIso`: cobase change depends only on the class
  of a morphism modulo `ℐ_E`, so an isomorphism modulo `ℐ_E` induces an isomorphism of `Ext¹`.

## References

* Osamu Iyama, Hiroyuki Nakaoka, Yann Palu, *Auslander–Reiten theory in extriangulated
  categories*, <https://arxiv.org/abs/1805.03776> (v3). Definition 1.21 and Remark 1.22 define the
  two ideals, there for extriangulated categories.
* Haruhisa Enomoto, *Classifications of exact structures and Cohen–Macaulay-finite algebras*,
  Adv. Math. **335** (2018), 838–877, <https://arxiv.org/abs/1705.02163>. Section A.2 treats the
  Ext-trivial morphisms of an exact category.
* Helmut Lenzing, Rosa Zuazua, *Auslander–Reiten duality for abelian categories*, Bol. Soc. Mat.
  Mexicana (3) **10** (2004), 169–177, Section 2, for projectively and injectively trivial
  morphisms of an abelian category.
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
    obtain ⟨K, i, zero, hc⟩ := (E.isDeflation_iff q).mp hq
    let e : E.Extension _ K := ⟨_, i, q, zero, hc⟩
    obtain ⟨t, ht⟩ := hf (E.isDeflation_g (e.pullback g).conflation)
    exact ⟨t ≫ e.pullbackFst g, by rw [Category.assoc, e.pullbackFst_g, reassoc_of% ht]⟩

/-- A morphism is projectively trivial when it factors through every deflation onto its
target. -/
@[simp]
theorem mem_projectivelyTrivialIdeal_iff {f : X ⟶ Y} :
    f ∈ E.projectivelyTrivialIdeal.hom X Y ↔
      ∀ ⦃Y' : C⦄ {p : Y' ⟶ Y}, E.IsDeflation p → ∃ t : X ⟶ Y', t ≫ p = f :=
  Iff.rfl

/-- **The `Ext¹` description of `𝒫_E`.** A morphism `f : X ⟶ Y` is projectively trivial exactly
when its base change `f^* : Ext¹_E(Y, W) → Ext¹_E(X, W)` vanishes for every `W`. This is the
exactness of `Hom(X, Y') → Hom(X, Y) → Ext¹_E(X, K)` for every conflation `K ⟶ Y' ⟶ Y`. -/
theorem mem_projectivelyTrivialIdeal_iff_forall_ext1 {f : X ⟶ Y} :
    f ∈ E.projectivelyTrivialIdeal.hom X Y ↔ ∀ (W : C) (ξ : E.Ext1 Y W), ξ.pullback f = 0 := by
  refine ⟨fun h W ξ ↦ ?_, fun h Y' p hp ↦ ?_⟩
  · induction ξ using Ext1.induction with
    | h e => exact (Ext1.mk_pullback_eq_zero_iff e f).mpr (h (E.isDeflation_g e.conflation))
  · obtain ⟨K, i, zero, hc⟩ := (E.isDeflation_iff p).mp hp
    exact (Ext1.mk_pullback_eq_zero_iff ⟨Y', i, p, zero, hc⟩ f).mp (h K _)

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

/-- **An object `X` is relatively projective exactly when `Ext¹_E(X, -)` vanishes.** -/
theorem isProjective_iff_forall_ext1_eq_zero (X : C) :
    E.isProjective X ↔ ∀ (W : C) (ξ : E.Ext1 X W), ξ = 0 := by
  rw [← id_mem_projectivelyTrivialIdeal_iff, mem_projectivelyTrivialIdeal_iff_forall_ext1]
  simp only [Ext1.pullback_id]

/-- `Ext¹_E(X, W)` vanishes when `X` is relatively projective. -/
theorem subsingleton_ext1_of_isProjective (hX : E.isProjective X) (W : C) :
    Subsingleton (E.Ext1 X W) :=
  subsingleton_of_forall_eq 0 ((isProjective_iff_forall_ext1_eq_zero X).1 hX W)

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
    obtain ⟨Z, p, zero, hc⟩ := (E.isInflation_iff j).mp hj
    let e : E.Extension Z _ := ⟨_, j, p, zero, hc⟩
    obtain ⟨t, ht⟩ := hg (E.isInflation_f (e.pushout f).conflation)
    exact ⟨e.pushoutInl f ≫ t, by rw [e.f_pushoutInl_assoc, ht]⟩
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

/-- **The `Ext¹` description of `ℐ_E`.** A morphism `f : X ⟶ Y` is injectively trivial exactly
when its cobase change `f_* : Ext¹_E(W, X) → Ext¹_E(W, Y)` vanishes for every `W`. This is the
exactness of `Hom(X', Y) → Hom(X, Y) → Ext¹_E(Z, Y)` for every conflation `X ⟶ X' ⟶ Z`. -/
theorem mem_injectivelyTrivialIdeal_iff_forall_ext1 {f : X ⟶ Y} :
    f ∈ E.injectivelyTrivialIdeal.hom X Y ↔ ∀ (W : C) (ξ : E.Ext1 W X), ξ.pushout f = 0 := by
  refine ⟨fun h W ξ ↦ ?_, fun h X' i hi ↦ ?_⟩
  · induction ξ using Ext1.induction with
    | h e => exact (Ext1.mk_pushout_eq_zero_iff e f).mpr (h (E.isInflation_f e.conflation))
  · obtain ⟨Z, p, zero, hc⟩ := (E.isInflation_iff i).mp hi
    exact (Ext1.mk_pushout_eq_zero_iff ⟨X', i, p, zero, hc⟩ f).mp (h Z _)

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

/-- **An object `X` is relatively injective exactly when `Ext¹_E(-, X)` vanishes.** -/
theorem isInjective_iff_forall_ext1_eq_zero (X : C) :
    E.isInjective X ↔ ∀ (W : C) (ξ : E.Ext1 W X), ξ = 0 := by
  rw [← id_mem_injectivelyTrivialIdeal_iff, mem_injectivelyTrivialIdeal_iff_forall_ext1]
  simp only [Ext1.pushout_id]

/-- `Ext¹_E(W, X)` vanishes when `X` is relatively injective. -/
theorem subsingleton_ext1_of_isInjective (hX : E.isInjective X) (W : C) :
    Subsingleton (E.Ext1 W X) :=
  subsingleton_of_forall_eq 0 ((isInjective_iff_forall_ext1_eq_zero X).1 hX W)

/-! ### The split exact structure -/

/-- For the split exact structure every morphism is projectively trivial, since every `Ext¹`
vanishes. -/
@[simp]
theorem split_projectivelyTrivialIdeal :
    (ExactStructure.split C).projectivelyTrivialIdeal = ⊤ :=
  eq_top_iff.mpr <| MorphismIdeal.le_def.mpr fun _ _ _ _ ↦
    mem_projectivelyTrivialIdeal_iff_forall_ext1.mpr fun _ _ ↦ Subsingleton.elim _ _

/-- For the split exact structure every morphism is injectively trivial, since every `Ext¹`
vanishes. -/
@[simp]
theorem split_injectivelyTrivialIdeal :
    (ExactStructure.split C).injectivelyTrivialIdeal = ⊤ :=
  eq_top_iff.mpr <| MorphismIdeal.le_def.mpr fun _ _ _ _ ↦
    mem_injectivelyTrivialIdeal_iff_forall_ext1.mpr fun _ _ ↦ Subsingleton.elim _ _

namespace Ext1

variable {I : MorphismIdeal C} (hI : I ≤ E.injectivelyTrivialIdeal) {X' Z Z' : C}
include hI

/-- **Cobase change depends only on the class of a morphism modulo injectively trivial
morphisms**, or modulo any smaller ideal `I`, such as the maps through relative injectives
(`TauCeti.ExactStructure.injectiveStableIdeal_le_injectivelyTrivialIdeal`). -/
theorem pushout_eq_of_quotientFunctor_map_eq (ξ : E.Ext1 Z X) {f g : X ⟶ X'}
    (h : I.quotientFunctor.map f = I.quotientFunctor.map g) :
    ξ.pushout f = ξ.pushout g := by
  rw [MorphismIdeal.quotientFunctor_map_eq_iff] at h
  rw [← sub_eq_zero, sub_eq_add_neg, ← pushout_neg, ← pushout_add, ← sub_eq_add_neg]
  exact mem_injectivelyTrivialIdeal_iff_forall_ext1.mp (MorphismIdeal.le_def.mp hI _ h) Z ξ

variable (R : Type*) [Semiring R] [Linear R C]

/-- **Cobase change along an isomorphism modulo injectively trivial morphisms**: for
`α : X ≅ X'` in the quotient by an ideal `I ⊆ ℐ_E`, cobase change along representatives of `α`
and `α⁻¹` is an `R`-linear equivalence `Ext¹_E(Z, X) ≃ Ext¹_E(Z, X')`. -/
noncomputable def pushoutLinearEquivOfIso (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') :
    E.Ext1 Z X ≃ₗ[R] E.Ext1 Z X' :=
  { pushoutLinearMap R (I.quotientFunctor.preimage α.hom) with
    invFun ξ := ξ.pushout (I.quotientFunctor.preimage α.inv)
    left_inv ξ := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, pushoutLinearMap_apply,
        pushout_pushout]
      rw [pushout_eq_of_quotientFunctor_map_eq hI ξ (g := 𝟙 X) (by simp), pushout_id]
    right_inv ξ := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, pushoutLinearMap_apply,
        pushout_pushout]
      rw [pushout_eq_of_quotientFunctor_map_eq hI ξ (g := 𝟙 X') (by simp), pushout_id] }

/-- Cobase change along an isomorphism modulo `I` is cobase change along any representative. -/
theorem pushoutLinearEquivOfIso_apply (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X')
    (a : X ⟶ X') (ha : I.quotientFunctor.map a = α.hom) (ξ : E.Ext1 Z X) :
    pushoutLinearEquivOfIso hI R α ξ = ξ.pushout a :=
  (pushoutLinearMap_apply R _ ξ).trans
    (pushout_eq_of_quotientFunctor_map_eq hI ξ (by rw [Functor.map_preimage, ha]))

/-- The inverse of cobase change along an isomorphism modulo `I` is cobase change along any
representative of the inverse. -/
theorem pushoutLinearEquivOfIso_symm_apply
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') (b : X' ⟶ X)
    (hb : I.quotientFunctor.map b = α.inv) (ξ : E.Ext1 Z X') :
    (pushoutLinearEquivOfIso hI R α).symm ξ = ξ.pushout b :=
  pushout_eq_of_quotientFunctor_map_eq hI ξ (by rw [Functor.map_preimage, hb])

/-- Cobase change along an isomorphism modulo `I` commutes with base change. -/
theorem pushoutLinearEquivOfIso_pullback
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') (ξ : E.Ext1 Z X) (u : Z' ⟶ Z) :
    (pushoutLinearEquivOfIso hI R α ξ).pullback u =
      pushoutLinearEquivOfIso hI R α (ξ.pullback u) := by
  have ha := I.quotientFunctor.map_preimage α.hom
  rw [pushoutLinearEquivOfIso_apply hI R α _ ha, pushoutLinearEquivOfIso_apply hI R α _ ha,
    pushout_pullback]

/-- The inverse of cobase change along an isomorphism modulo `I` commutes with base change. -/
theorem pushoutLinearEquivOfIso_symm_pullback
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') (ξ : E.Ext1 Z X') (u : Z' ⟶ Z) :
    (pushoutLinearEquivOfIso hI R α).symm (ξ.pullback u) =
      ((pushoutLinearEquivOfIso hI R α).symm ξ).pullback u := by
  have hb := I.quotientFunctor.map_preimage α.inv
  rw [pushoutLinearEquivOfIso_symm_apply hI R α _ hb,
    pushoutLinearEquivOfIso_symm_apply hI R α _ hb, pushout_pullback]

/-- **A commuting square modulo `I` gives a commuting square on `Ext¹`.** If `a : X ⟶ Y` and
`a' : X' ⟶ Y'` are compatible with isomorphisms `α : X ≅ X'` and `β : Y ≅ Y'` modulo `I`, then
cobase change along `a` and along `a'` correspond under the induced isomorphisms of `Ext¹`. -/
theorem pushoutLinearEquivOfIso_symm_pushout {Y Y' : C}
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X')
    (β : I.quotientFunctor.obj Y ≅ I.quotientFunctor.obj Y') {a : X ⟶ Y} {a' : X' ⟶ Y'}
    (h : I.quotientFunctor.map a ≫ β.hom = α.hom ≫ I.quotientFunctor.map a')
    (ξ : E.Ext1 Z X') :
    (pushoutLinearEquivOfIso hI R β).symm (ξ.pushout a') =
      ((pushoutLinearEquivOfIso hI R α).symm ξ).pushout a := by
  have hb := I.quotientFunctor.map_preimage α.inv
  have hb' := I.quotientFunctor.map_preimage β.inv
  rw [pushoutLinearEquivOfIso_symm_apply hI R β _ hb',
    pushoutLinearEquivOfIso_symm_apply hI R α _ hb, pushout_pushout, pushout_pushout]
  refine pushout_eq_of_quotientFunctor_map_eq hI ξ ?_
  rw [Functor.map_comp, Functor.map_comp, hb, hb', Iso.eq_inv_comp, ← Category.assoc,
    Iso.comp_inv_eq]
  exact h.symm

end Ext1

/-- In an abelian category, `Ext¹(X, W)` vanishes when `X` is projective. -/
theorem subsingleton_abelian_ext1_of_projective {A : Type*} [Category* A] [Abelian A] (X W : A)
    [Projective X] :
    Subsingleton ((ExactStructure.abelian A).Ext1 X W) :=
  subsingleton_ext1_of_isProjective ((abelian_isProjective_iff X).2 inferInstance) W

/-- In an abelian category, `Ext¹(W, X)` vanishes when `X` is injective. -/
theorem subsingleton_abelian_ext1_of_injective {A : Type*} [Category* A] [Abelian A] (W X : A)
    [Injective X] :
    Subsingleton ((ExactStructure.abelian A).Ext1 W X) :=
  subsingleton_ext1_of_isInjective ((abelian_isInjective_iff X).2 inferInstance) W

end ExactStructure

end TauCeti
