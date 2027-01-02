/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Recognition

/-!
# Induced model structures

Let `M` be a model category and `U : C ⥤ M` a functor, where `C` has finite limits and colimits.
In the *right-induced* model structure on `C`, a morphism is a weak equivalence or a fibration
exactly when `U` sends it to one. Suppose that morphisms of `C` factor through the two classes of
morphisms that `U` sends to fibrations and to trivial fibrations, each preceded by a morphism in its
left lifting class. Then the right-induced model structure exists exactly when the *acyclicity
condition* holds: `U` sends every morphism with the left lifting property against the morphisms sent
to fibrations to a weak equivalence.

Dually, in the *left-induced* model structure along `V : C ⥤ M` a morphism is a weak equivalence or
a cofibration exactly when `V` sends it to one.

In the applications `U` is a right adjoint and `V` a left adjoint, but the constructions do not use
this. For an adjunction `F ⊣ U`, the images under `F` of classes that generate the model structure
of `M` generate the right-induced one, and the acyclicity condition concerns the images of the
generators of the trivial cofibrations; this is the transfer theorem
(`CategoryTheory.Adjunction.exists_rightInduced_iff`).

On the side of `M` only the classes that are pulled back are used, so `M` need not be a model
category. For an equivalence of categories, see Mathlib's `ModelCategory.transport`.

The constructions apply the recognition theorem `HomotopicalAlgebra.ModelCategory.ofGenerators`.
That the given factorizations suffice for its lifting conditions is the criterion for retract-stable
classes `CategoryTheory.MorphismProperty.isWeakFactorizationSystem_llp` (right-induced) and
`CategoryTheory.MorphismProperty.isWeakFactorizationSystem_rlp` (left-induced).

## Main definitions and results

* `CategoryTheory.Functor.rightInduced`, `CategoryTheory.Functor.leftInduced`:
  the induced model structures, under the acyclicity condition.
* `CategoryTheory.Functor.exists_rightInduced_iff`, `CategoryTheory.Functor.exists_leftInduced_iff`:
  they exist exactly when the acyclicity condition holds.
* `CategoryTheory.Adjunction.exists_rightInduced_iff`: the transfer theorem along an adjunction.

## References

* K. Hess, M. Kędziorek, E. Riehl, B. Shipley, *A necessary and sufficient condition for induced
  model structures*, J. Topol. 10 (2017), 324-369, Proposition 2.1.4.
* S. E. Crans, *Quillen closed model structures for sheaves*, J. Pure Appl. Algebra 101 (1995),
  35-57 (the transfer theorem).
* R. Garner, M. Kędziorek, E. Riehl, *Lifting accessible model structures*, J. Topol. 13 (2020),
  59-76, Proposition 2.3.
* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Theorem 2.1.19.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v v' u u'

namespace CategoryTheory.Functor

open HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] [CategoryWithWeakEquivalences M]
  [(weakEquivalences M).HasTwoOutOfThreeProperty] {C : Type u'} [Category.{v'} C]

section RightInduced

variable [CategoryWithFibrations M] [(trivialFibrations M).IsStableUnderRetracts]
  [(fibrations M).IsStableUnderRetracts] [HasFiniteLimits C] [HasFiniteColimits C] (U : C ⥤ M)
  [HasFactorization ((trivialFibrations M).inverseImage U).llp
    ((trivialFibrations M).inverseImage U)]
  [HasFactorization ((fibrations M).inverseImage U).llp ((fibrations M).inverseImage U)]

/-- The right-induced model structure along `U : C ⥤ M`. A morphism of `C` is a weak equivalence or
a fibration exactly when `U` sends it to one, and the cofibrations are the morphisms with the left
lifting property against those that `U` sends to trivial fibrations. The hypotheses are that `C` has
finite limits and colimits, that the fibrations and the trivial fibrations of `M` are stable under
retracts and weak equivalences have two out of three, that the inverse images of the trivial
fibrations and of the fibrations have factorizations with their left lifting classes, and the
acyclicity condition `h`.

The body is exposed so that these three classes are given by definition. -/
@[expose, instance_reducible]
def rightInduced
    (h : ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U) :
    ModelCategory C :=
  let _ : CategoryWithWeakEquivalences C := ⟨(weakEquivalences M).inverseImage U⟩
  let _ : CategoryWithCofibrations C := ⟨((trivialFibrations M).inverseImage U).llp⟩
  let _ : CategoryWithFibrations C := ⟨(fibrations M).inverseImage U⟩
  have : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((weakEquivalences M).inverseImage U).HasTwoOutOfThreeProperty
  have hI := rlp_eq_of_wfs ((trivialFibrations M).inverseImage U).llp
    ((trivialFibrations M).inverseImage U)
  have hJ := rlp_eq_of_wfs ((fibrations M).inverseImage U).llp ((fibrations M).inverseImage U)
  have : HasFactorization ((trivialFibrations M).inverseImage U).llp.rlp.llp
      ((trivialFibrations M).inverseImage U).llp.rlp := by rwa [hI]
  have : HasFactorization ((fibrations M).inverseImage U).llp.rlp.llp
      ((fibrations M).inverseImage U).llp.rlp := by rwa [hJ]
  ModelCategory.ofGenerators ((trivialFibrations M).inverseImage U).llp
    ((fibrations M).inverseImage U).llp
    (congrArg llp hI).symm hJ.symm
    (by rw [hI, hJ]; exact le_inf h (antitone_llp (monotone_inverseImage U inf_le_left)))
    (by rw [hI]; exact monotone_inverseImage U inf_le_right)
    (.inr (by rw [hI, hJ, inf_comm]; exact (inverseImage_inf U _ _).ge))

variable (h : ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U)

/-- The weak equivalences of the right-induced model structure are the morphisms that `U` sends to
weak equivalences. -/
lemma weakEquivalences_rightInduced :
    @weakEquivalences C _ (rightInduced U h).categoryWithWeakEquivalences =
      (weakEquivalences M).inverseImage U := rfl

/-- The fibrations of the right-induced model structure are the morphisms that `U` sends to
fibrations. -/
lemma fibrations_rightInduced :
    @fibrations C _ (rightInduced U h).categoryWithFibrations =
      (fibrations M).inverseImage U := rfl

/-- The cofibrations of the right-induced model structure are the morphisms with the left lifting
property against those that `U` sends to trivial fibrations. -/
lemma cofibrations_rightInduced :
    @cofibrations C _ (rightInduced U h).categoryWithCofibrations =
      ((trivialFibrations M).inverseImage U).llp := rfl

/-- A morphism is a weak equivalence in the right-induced model structure exactly when `U` sends it
to one. -/
@[simp]
lemma weakEquivalence_rightInduced_iff {X Y : C} (f : X ⟶ Y) :
    @WeakEquivalence C _ X Y f (rightInduced U h).categoryWithWeakEquivalences ↔
      WeakEquivalence (U.map f) :=
  let _ := rightInduced U h
  ⟨fun hf ↦ ⟨hf.mem⟩, fun hf ↦ ⟨hf.mem⟩⟩

/-- A morphism is a fibration in the right-induced model structure exactly when `U` sends it to
one. -/
@[simp]
lemma fibration_rightInduced_iff {X Y : C} (f : X ⟶ Y) :
    @Fibration C _ X Y f (rightInduced U h).categoryWithFibrations ↔ Fibration (U.map f) :=
  let _ := rightInduced U h
  ⟨fun hf ↦ ⟨hf.mem⟩, fun hf ↦ ⟨hf.mem⟩⟩

/-- A morphism is a cofibration in the right-induced model structure exactly when it has the left
lifting property against the morphisms that `U` sends to trivial fibrations. -/
lemma cofibration_rightInduced_iff {X Y : C} (f : X ⟶ Y) :
    @Cofibration C _ X Y f (rightInduced U h).categoryWithCofibrations ↔
      ((trivialFibrations M).inverseImage U).llp f :=
  let _ := rightInduced U h
  ⟨fun hf ↦ hf.mem, fun hf ↦ ⟨hf⟩⟩

/-- The trivial fibrations of the right-induced model structure are the morphisms that `U` sends to
trivial fibrations. -/
lemma trivialFibrations_rightInduced :
    @trivialFibrations C _ (rightInduced U h).categoryWithFibrations
        (rightInduced U h).categoryWithWeakEquivalences =
      (trivialFibrations M).inverseImage U :=
  (inverseImage_inf U _ _).symm

/-- The trivial cofibrations of the right-induced model structure are the morphisms with the left
lifting property against those that `U` sends to fibrations. -/
lemma trivialCofibrations_rightInduced :
    @trivialCofibrations C _ (rightInduced U h).categoryWithCofibrations
        (rightInduced U h).categoryWithWeakEquivalences =
      ((fibrations M).inverseImage U).llp :=
  let _ := rightInduced U h
  (fibrations_llp C).symm

/-- Suppose that the inverse images under `U : C ⥤ M` of the trivial fibrations and of the
fibrations have factorizations with their left lifting classes. Then `C` has a model structure whose
weak equivalences and fibrations are the morphisms that `U` sends to weak equivalences and to
fibrations exactly when `U` sends every morphism with the left lifting property against the latter
to a weak equivalence. This structure is `CategoryTheory.Functor.rightInduced`. -/
theorem exists_rightInduced_iff :
    (∃ MC : ModelCategory C,
      @weakEquivalences C _ MC.categoryWithWeakEquivalences = (weakEquivalences M).inverseImage U ∧
        @fibrations C _ MC.categoryWithFibrations = (fibrations M).inverseImage U) ↔
      ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U := by
  refine ⟨?_, fun h ↦ ⟨U.rightInduced h, rfl, rfl⟩⟩
  rintro ⟨MC, hW, hF⟩
  rw [← hW, ← hF, fibrations_llp]
  exact inf_le_right

end RightInduced

section LeftInduced

variable [CategoryWithCofibrations M] [(cofibrations M).IsStableUnderRetracts]
  [(trivialCofibrations M).IsStableUnderRetracts]
  [HasFiniteLimits C] [HasFiniteColimits C] (V : C ⥤ M)
  [HasFactorization ((cofibrations M).inverseImage V) ((cofibrations M).inverseImage V).rlp]
  [HasFactorization ((trivialCofibrations M).inverseImage V)
    ((trivialCofibrations M).inverseImage V).rlp]

/-- The left-induced model structure along `V : C ⥤ M`. A morphism of `C` is a weak equivalence or a
cofibration exactly when `V` sends it to one, and the fibrations are the morphisms with the right
lifting property against those that `V` sends to trivial cofibrations. The hypotheses are that `C`
has finite limits and colimits, that the cofibrations and the trivial cofibrations of `M` are stable
under retracts and weak equivalences have two out of three, that the inverse images of the
cofibrations and of the trivial cofibrations have factorizations with their right lifting classes,
and the acyclicity condition `h`.

The body is exposed so that these three classes are given by definition. -/
@[expose, instance_reducible]
def leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    ModelCategory C :=
  let _ : CategoryWithWeakEquivalences C := ⟨(weakEquivalences M).inverseImage V⟩
  let _ : CategoryWithCofibrations C := ⟨(cofibrations M).inverseImage V⟩
  let _ : CategoryWithFibrations C := ⟨((trivialCofibrations M).inverseImage V).rlp⟩
  have : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((weakEquivalences M).inverseImage V).HasTwoOutOfThreeProperty
  have hI := llp_eq_of_wfs ((cofibrations M).inverseImage V) ((cofibrations M).inverseImage V).rlp
  have hJ := llp_eq_of_wfs ((trivialCofibrations M).inverseImage V)
    ((trivialCofibrations M).inverseImage V).rlp
  have : HasFactorization ((cofibrations M).inverseImage V).rlp.llp
      ((cofibrations M).inverseImage V).rlp := by rwa [hI]
  have : HasFactorization ((trivialCofibrations M).inverseImage V).rlp.llp
      ((trivialCofibrations M).inverseImage V).rlp := by rwa [hJ]
  ModelCategory.ofGenerators ((cofibrations M).inverseImage V)
    ((trivialCofibrations M).inverseImage V) hI.symm rfl
    (by rw [hI, hJ, inf_comm]; exact (inverseImage_inf V _ _).le)
    h
    (.inl (by rw [hI, hJ, inf_comm]; exact (inverseImage_inf V _ _).ge))

variable (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V)

/-- The weak equivalences of the left-induced model structure are the morphisms that `V` sends to
weak equivalences. -/
lemma weakEquivalences_leftInduced :
    @weakEquivalences C _ (leftInduced V h).categoryWithWeakEquivalences =
      (weakEquivalences M).inverseImage V := rfl

/-- The cofibrations of the left-induced model structure are the morphisms that `V` sends to
cofibrations. -/
lemma cofibrations_leftInduced :
    @cofibrations C _ (leftInduced V h).categoryWithCofibrations =
      (cofibrations M).inverseImage V := rfl

/-- The fibrations of the left-induced model structure are the morphisms with the right lifting
property against those that `V` sends to trivial cofibrations. -/
lemma fibrations_leftInduced :
    @fibrations C _ (leftInduced V h).categoryWithFibrations =
      ((trivialCofibrations M).inverseImage V).rlp := rfl

/-- A morphism is a weak equivalence in the left-induced model structure exactly when `V` sends it
to one. -/
@[simp]
lemma weakEquivalence_leftInduced_iff {X Y : C} (f : X ⟶ Y) :
    @WeakEquivalence C _ X Y f (leftInduced V h).categoryWithWeakEquivalences ↔
      WeakEquivalence (V.map f) :=
  let _ := leftInduced V h
  ⟨fun hf ↦ ⟨hf.mem⟩, fun hf ↦ ⟨hf.mem⟩⟩

/-- A morphism is a cofibration in the left-induced model structure exactly when `V` sends it to
one. -/
@[simp]
lemma cofibration_leftInduced_iff {X Y : C} (f : X ⟶ Y) :
    @Cofibration C _ X Y f (leftInduced V h).categoryWithCofibrations ↔ Cofibration (V.map f) :=
  let _ := leftInduced V h
  ⟨fun hf ↦ ⟨hf.mem⟩, fun hf ↦ ⟨hf.mem⟩⟩

/-- A morphism is a fibration in the left-induced model structure exactly when it has the right
lifting property against the morphisms that `V` sends to trivial cofibrations. -/
lemma fibration_leftInduced_iff {X Y : C} (f : X ⟶ Y) :
    @Fibration C _ X Y f (leftInduced V h).categoryWithFibrations ↔
      ((trivialCofibrations M).inverseImage V).rlp f :=
  let _ := leftInduced V h
  ⟨fun hf ↦ hf.mem, fun hf ↦ ⟨hf⟩⟩

/-- The trivial cofibrations of the left-induced model structure are the morphisms that `V` sends to
trivial cofibrations. -/
lemma trivialCofibrations_leftInduced :
    @trivialCofibrations C _ (leftInduced V h).categoryWithCofibrations
        (leftInduced V h).categoryWithWeakEquivalences =
      (trivialCofibrations M).inverseImage V :=
  (inverseImage_inf V _ _).symm

/-- The trivial fibrations of the left-induced model structure are the morphisms with the right
lifting property against those that `V` sends to cofibrations. -/
lemma trivialFibrations_leftInduced :
    @trivialFibrations C _ (leftInduced V h).categoryWithFibrations
        (leftInduced V h).categoryWithWeakEquivalences =
      ((cofibrations M).inverseImage V).rlp :=
  let _ := leftInduced V h
  (cofibrations_rlp C).symm

/-- Suppose that the inverse images under `V : C ⥤ M` of the cofibrations and of the trivial
cofibrations have factorizations with their right lifting classes. Then `C` has a model structure
whose weak equivalences and cofibrations are the morphisms that `V` sends to weak equivalences and
to cofibrations exactly when `V` sends every morphism with the right lifting property against the
latter to a weak equivalence. This structure is `CategoryTheory.Functor.leftInduced`. -/
theorem exists_leftInduced_iff :
    (∃ MC : ModelCategory C,
      @weakEquivalences C _ MC.categoryWithWeakEquivalences = (weakEquivalences M).inverseImage V ∧
        @cofibrations C _ MC.categoryWithCofibrations = (cofibrations M).inverseImage V) ↔
      ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V := by
  refine ⟨?_, fun h ↦ ⟨V.leftInduced h, rfl, rfl⟩⟩
  rintro ⟨MC, hW, hC⟩
  rw [← hW, ← hC, cofibrations_rlp]
  exact inf_le_right

end LeftInduced

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] [CategoryWithWeakEquivalences M]
  [(weakEquivalences M).HasTwoOutOfThreeProperty] [CategoryWithFibrations M]
  {C : Type u'} [Category.{v'} C] [HasFiniteLimits C] [HasFiniteColimits C]
  {F : M ⥤ C} {U : C ⥤ M}

/-- The transfer theorem. Let `F ⊣ U` be an adjunction, and let `I` and `J` be classes of morphisms
of `M` such that the trivial fibrations and the fibrations of `M` are the right lifting classes of
`I` and of `J`. Suppose that the images of `I` and `J` under `F` have factorizations, for instance
because they permit the small object argument. Then `C` has a model structure whose weak
equivalences are the morphisms that `U` sends to weak equivalences, and whose cofibrations and
trivial cofibrations are generated by the images of `I` and of `J`, exactly when `U` sends the
morphisms in the class generated by the image of `J` to weak equivalences.

This is stated for the strict image `MorphismProperty.strictMap`. The image `MorphismProperty.map`,
which is closed under isomorphisms, has the same right lifting class, by
`CategoryTheory.Adjunction.rlp_map`. -/
theorem exists_rightInduced_iff (adj : F ⊣ U) {I J : MorphismProperty M}
    (hI : trivialFibrations M = I.rlp) (hJ : fibrations M = J.rlp)
    [HasFactorization (I.strictMap F).rlp.llp (I.strictMap F).rlp]
    [HasFactorization (J.strictMap F).rlp.llp (J.strictMap F).rlp] :
    (∃ MC : ModelCategory C,
      @weakEquivalences C _ MC.categoryWithWeakEquivalences = (weakEquivalences M).inverseImage U ∧
        @cofibrations C _ MC.categoryWithCofibrations = (I.strictMap F).rlp.llp ∧
        @fibrations C _ MC.categoryWithFibrations = (J.strictMap F).rlp ∧
        @trivialCofibrations C _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          (J.strictMap F).rlp.llp ∧
        @trivialFibrations C _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (I.strictMap F).rlp) ↔
      (J.strictMap F).rlp.llp ≤ (weakEquivalences M).inverseImage U := by
  have hI' : (I.strictMap F).rlp = (trivialFibrations M).inverseImage U := by
    rw [adj.rlp_strictMap, hI]
  have hJ' : (J.strictMap F).rlp = (fibrations M).inverseImage U := by
    rw [adj.rlp_strictMap, hJ]
  have : (trivialFibrations M).IsStableUnderRetracts := hI ▸ inferInstance
  have : (fibrations M).IsStableUnderRetracts := hJ ▸ inferInstance
  have : HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U) := by rwa [← hI']
  have : HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U) := by rwa [← hJ']
  rw [hI', hJ']
  exact ⟨fun ⟨MC, hW, _, hF, _⟩ ↦ U.exists_rightInduced_iff.1 ⟨MC, hW, hF⟩,
    fun h ↦ ⟨U.rightInduced h, rfl, rfl, rfl, U.trivialCofibrations_rightInduced h,
      U.trivialFibrations_rightInduced h⟩⟩

end CategoryTheory.Adjunction
