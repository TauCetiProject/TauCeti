/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Arrow
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# The projective model structure on spans

Weak equivalences and fibrations of spans are levelwise. A map of spans is a projective cofibration
when its component at the vertex is a cofibration and the relative latching map of each leg is a
cofibration. A span is cofibrant exactly when its three objects are cofibrant and its legs are
cofibrations.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.12.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- The map of arrows induced by a natural transformation along an index morphism `f : i ⟶ j`. -/
abbrev legArrow {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) : Arrow.mk (S.map f) ⟶ Arrow.mk (T.map f) :=
  Arrow.homMk (φ.app i) (φ.app j) (φ.naturality f).symm

/-- The map of arrows from the left leg of `S` to the left leg of `T` induced by `φ : S ⟶ T`. -/
abbrev spanLeftArrow {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :=
  legArrow WalkingSpan.Hom.fst φ

/-- The map of arrows from the right leg of `S` to the right leg of `T` induced by
`φ : S ⟶ T`. -/
abbrev spanRightArrow {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :=
  legArrow WalkingSpan.Hom.snd φ

instance {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) [HasPushout (S.map f) (φ.app i)] :
    HasPushout (Arrow.mk (S.map f)).hom (legArrow f φ).left :=
  inferInstanceAs (HasPushout (S.map f) (φ.app i))

@[simp, reassoc]
lemma inl_arrowLatchingMap_legArrow {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) [HasPushout (S.map f) (φ.app i)] :
    pushout.inl (S.map f) (φ.app i) ≫ arrowLatchingMap (legArrow f φ) = φ.app j :=
  inl_arrowLatchingMap (legArrow f φ)

/-- The functor sending a morphism of natural transformations to its map of arrows along `f`. -/
@[expose, simps]
def legArrowFunctor {K : Type*} [Category* K] {i j : K} (f : i ⟶ j) :
    Arrow (K ⥤ C) ⥤ Arrow (Arrow C) where
  obj Φ := Arrow.mk (legArrow f Φ.hom)
  map τ := Arrow.homMk (legArrow f τ.left) (legArrow f τ.right) (by
    apply Arrow.hom_ext
    · exact congr_app τ.w i
    · exact congr_app τ.w j)
  map_id Φ := by apply Arrow.hom_ext <;> rfl
  map_comp τ υ := by apply Arrow.hom_ext <;> rfl

/-- The left-leg functor on the category of maps of spans. -/
abbrev spanLeftArrowFunctor := legArrowFunctor (C := C) WalkingSpan.Hom.fst

/-- The right-leg functor on the category of maps of spans. -/
abbrev spanRightArrowFunctor := legArrowFunctor (C := C) WalkingSpan.Hom.snd

end HomotopicalAlgebra.Projective

namespace CategoryTheory.MorphismProperty

open HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- Maps of spans satisfying the `I`-latching condition at the vertex and along both legs. -/
def spanLatching (I : MorphismProperty C) : MorphismProperty (WalkingSpan ⥤ C) :=
  fun _ _ φ ↦ I (φ.app WalkingSpan.zero) ∧
    I.arrowLatching (spanLeftArrow φ) ∧ I.arrowLatching (spanRightArrow φ)

/-- Membership in `I.spanLatching`, without pushout or isomorphism-respect assumptions. -/
lemma mem_spanLatching_iff (I : MorphismProperty C) {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    I.spanLatching φ ↔ I (φ.app WalkingSpan.zero) ∧
      I.arrowLatching (spanLeftArrow φ) ∧ I.arrowLatching (spanRightArrow φ) := Iff.rfl

/-- The span latching condition can be tested on the chosen pushouts of its two legs. -/
lemma spanLatching_iff (I : MorphismProperty C) [HasPushouts C] [I.RespectsIso]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    I.spanLatching φ ↔ I (φ.app WalkingSpan.zero) ∧
      I (arrowLatchingMap (spanLeftArrow φ)) ∧ I (arrowLatchingMap (spanRightArrow φ)) := by
  constructor
  · rintro ⟨h0, hL, hR⟩
    rw [arrowLatching_iff] at hL hR
    exact ⟨h0, hL.2, hR.2⟩
  · rintro ⟨h0, hL, hR⟩
    exact ⟨h0, (arrowLatching_iff _ _).2 ⟨h0, hL⟩,
      (arrowLatching_iff _ _).2 ⟨h0, hR⟩⟩

/-- Produce the component at `j` of a lift from a prescribed component at `i`. -/
private lemma exists_lift_leg (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T X Y : K ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (d : ArrowLatchingData (legArrow f φ)) (hd : I d.corner)
    (hπ : J.functorCategory K π) {a : S ⟶ X} {b : T ⟶ Y}
    (sq : CommSq a φ π b) (l : T.obj i ⟶ X.obj i)
    (hl : φ.app i ≫ l = a.app i) (hp : l ≫ π.app i = b.app i) :
    ∃ lj : T.obj j ⟶ X.obj j, φ.app j ≫ lj = a.app j ∧
      T.map f ≫ lj = l ≫ X.map f ∧ lj ≫ π.app j = b.app j := by
  let φf := legArrow f φ
  let πf := legArrow f π
  let af := legArrow f a
  let bf := legArrow f b
  have sqf : CommSq af φf πf bf := by
    constructor
    apply Arrow.hom_ext
    · exact congr_app sq.w i
    · exact congr_app sq.w j
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := d.exists_lift af bf sqf l hl hp (hlift _ _ hd (hπ j))
  exact ⟨r, hr₁, hr₂, hr₃⟩

/-- If maps in `I` lift against maps in `J`, then `I`-latching maps of spans lift against
levelwise `J`-maps. -/
lemma hasLiftingProperty_of_spanLatching (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {S T X Y : WalkingSpan ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (hφ : I.spanLatching φ) (hπ : J.functorCategory WalkingSpan π) :
    HasLiftingProperty φ π := by
  rcases hφ with ⟨h0, hL, hR⟩
  rcases (mem_arrowLatching_iff _ _).1 hL with ⟨_, dL, hdL⟩
  rcases (mem_arrowLatching_iff _ _).1 hR with ⟨_, dR, hdR⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq0 : CommSq (a.app WalkingSpan.zero) (φ.app WalkingSpan.zero)
      (π.app WalkingSpan.zero) (b.app WalkingSpan.zero) := ⟨congr_app sq.w WalkingSpan.zero⟩
  have : HasLiftingProperty (φ.app WalkingSpan.zero) (π.app WalkingSpan.zero) :=
    hlift _ _ h0 (hπ WalkingSpan.zero)
  obtain ⟨lL, hfacL, hcommL, hpL⟩ := exists_lift_leg I J hlift WalkingSpan.Hom.fst
    φ π dL hdL hπ sq sq0.lift sq0.fac_left sq0.fac_right
  obtain ⟨lR, hfacR, hcommR, hpR⟩ := exists_lift_leg I J hlift WalkingSpan.Hom.snd
    φ π dR hdR hπ sq sq0.lift sq0.fac_left sq0.fac_right
  let l : T ⟶ X := spanHomMk sq0.lift lL lR hcommL hcommR
  exact CommSq.HasLift.mk'
    { l := l
      fac_left := by
        apply NatTrans.ext
        funext j
        rcases j with (_ | _ | _)
        · simp [l]
        · simpa [l] using hfacL
        · simpa [l] using hfacR
      fac_right := by
        apply NatTrans.ext
        funext j
        rcases j with (_ | _ | _)
        · simp [l]
        · simpa [l] using hpL
        · simpa [l] using hpR }

/-- A leg satisfies the latching condition when its components are the two maps from a
chosen factorization of the source component. -/
private lemma arrowLatching_legArrow_of_app_eq (I : MorphismProperty C) [HasPushouts C]
    {K : Type*} [Category* K] {i j : K} (f : i ⟶ j) {S Z : K ⥤ C}
    (i₀ : S.obj i ⟶ Z.obj i) (l : pushout (S.map f) i₀ ⟶ Z.obj j)
    (hi₀ : I i₀) (hl : I l) (ι : S ⟶ Z) (hi : ι.app i = i₀)
    (hj : ι.app j = pushout.inl (S.map f) i₀ ≫ l)
    (hZ : Z.map f = pushout.inr (S.map f) i₀ ≫ l) :
    I.arrowLatching (legArrow f ι) := by
  apply (mem_arrowLatching_iff _ _).2
  refine ⟨?_, ⟨
    { P := pushout (S.map f) i₀
      inl := pushout.inl (S.map f) i₀
      inr := pushout.inr (S.map f) i₀
      isPushout := by
        rw [show (legArrow f ι).left = i₀ from hi]
        exact .of_hasPushout _ _
      corner := l
      inl_corner := hj.symm
      inr_corner := hZ.symm }, hl⟩⟩
  rw [show (legArrow f ι).left = i₀ from hi]
  exact hi₀

/-- The common construction underlying the weak and strengthened span factorizations. -/
private noncomputable def spanFactorizationAux (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    MapFactorizationData I.spanLatching (J.functorCategory WalkingSpan) φ := by
  let hf := factorizationData I J (φ.app WalkingSpan.zero)
  let kL : pushout (S.map WalkingSpan.Hom.fst) hf.i ⟶ T.obj WalkingSpan.left :=
    pushout.desc (φ.app WalkingSpan.left) (hf.p ≫ T.map WalkingSpan.Hom.fst) (by
      rw [← Category.assoc, hf.fac, φ.naturality])
  let hkL := factorizationData I J kL
  let kR : pushout (S.map WalkingSpan.Hom.snd) hf.i ⟶ T.obj WalkingSpan.right :=
    pushout.desc (φ.app WalkingSpan.right) (hf.p ≫ T.map WalkingSpan.Hom.snd) (by
      rw [← Category.assoc, hf.fac, φ.naturality])
  let hkR := factorizationData I J kR
  let Z : WalkingSpan ⥤ C := span (pushout.inr (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i)
    (pushout.inr (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i)
  let ι : S ⟶ Z := spanHomMk hf.i
    (pushout.inl (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i)
    (pushout.inl (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i)
    (by dsimp [Z]; rw [← Category.assoc, ← Category.assoc, pushout.condition])
    (by dsimp [Z]; rw [← Category.assoc, ← Category.assoc, pushout.condition])
  let p : Z ⟶ T := spanHomMk hf.p hkL.p hkR.p
    (by dsimp [Z]; rw [Category.assoc, hkL.fac]; simp [kL])
    (by dsimp [Z]; rw [Category.assoc, hkR.fac]; simp [kR])
  refine { Z := Z, i := ι, p := p, fac := ?_, hi := ?_, hp := ?_ }
  · apply NatTrans.ext
    funext j
    rcases j with (_ | _ | _)
    · exact hf.fac
    · simp [ι, p, Category.assoc, hkL.fac, kL]
    · simp [ι, p, Category.assoc, hkR.fac, kR]
  · exact ⟨hf.hi,
      arrowLatching_legArrow_of_app_eq I WalkingSpan.Hom.fst hf.i hkL.i hf.hi hkL.hi
        ι rfl rfl rfl,
      arrowLatching_legArrow_of_app_eq I WalkingSpan.Hom.snd hf.i hkR.i hf.hi hkR.hi
        ι rfl rfl rfl⟩
  · rintro (_ | _ | _); exacts [hf.hp, hkL.hp, hkR.hp]

/-- The projective factorization of a map of spans. The first map is both `I`-latching and
levelwise in `I`, and the second map is levelwise in `J`. -/
noncomputable def spanFactorization (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    MapFactorizationData (I.spanLatching ⊓ I.functorCategory WalkingSpan)
      (J.functorCategory WalkingSpan) φ := by
  let d := spanFactorizationAux I J φ
  refine { Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := ⟨d.hi, ?_⟩, hp := d.hp }
  dsimp only [d, spanFactorizationAux]
  rintro (_ | _ | _)
  · exact (factorizationData I J (φ.app WalkingSpan.zero)).hi
  · exact I.comp_mem _ _ (MorphismProperty.of_isPushout (.of_hasPushout _ _)
      (factorizationData I J (φ.app WalkingSpan.zero)).hi) (factorizationData I J _).hi
  · exact I.comp_mem _ _ (MorphismProperty.of_isPushout (.of_hasPushout _ _)
      (factorizationData I J (φ.app WalkingSpan.zero)).hi) (factorizationData I J _).hi

instance (I J : MorphismProperty C) [HasPushouts C] [HasFactorization I J] :
    HasFactorization I.spanLatching (J.functorCategory WalkingSpan) where
  nonempty_mapFactorizationData φ := ⟨spanFactorizationAux I J φ⟩

instance (I : MorphismProperty C) [HasPushouts C] [I.IsStableUnderRetracts] :
    I.spanLatching.IsStableUnderRetracts where
  of_retract h hψ := by
    refine ⟨I.of_retract (h.map ((evaluation WalkingSpan C).obj WalkingSpan.zero)) hψ.1,
      (I.arrowLatching).of_retract ?_ hψ.2.1, (I.arrowLatching).of_retract ?_ hψ.2.2⟩
    · exact Retract.map h (legArrowFunctor WalkingSpan.Hom.fst)
    · exact Retract.map h (legArrowFunctor WalkingSpan.Hom.snd)

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- Every object of an initial diagram is initial. -/
private noncomputable def initialObjIsInitial [HasInitial C]
    {K : Type*} [Category* K] (j : K) : IsInitial ((⊥_ (K ⥤ C)).obj j) :=
  initialIsInitial.isInitialObj ((evaluation K C).obj j) (⊥_ (K ⥤ C))

/-- For any leg of the map from an initial diagram, the source object is a pushout and the corner
is the corresponding map of the target diagram. -/
private noncomputable def initialLegData [HasInitial C]
    {K : Type*} [Category* K] {i j : K} (f : i ⟶ j) (S : K ⥤ C) :
    ArrowLatchingData (legArrow f (initial.to S)) where
  P := S.obj i
  inl := (initialObjIsInitial j).to (S.obj i)
  inr := 𝟙 _
  isPushout := by
    have : IsIso (Arrow.mk ((⊥_ (K ⥤ C)).map f)).hom := by
      -- Expose the underlying map of `Arrow.mk` for the `IsIso` hypothesis.
      change IsIso ((⊥_ (K ⥤ C)).map f)
      exact isIso_of_isInitial (initialObjIsInitial i) (initialObjIsInitial j) _
    exact IsPushout.of_horiz_isIso ⟨(initialObjIsInitial i).hom_ext _ _⟩
  corner := S.map f
  inl_corner := (initialObjIsInitial j).hom_ext _ _
  inr_corner := by simp

end HomotopicalAlgebra.Projective

namespace CategoryTheory.MorphismProperty

open HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

private lemma arrowLatching_initial_leg_iff [HasInitial C]
    {K : Type*} [Category* K] {i j : K} (f : i ⟶ j) (I : MorphismProperty C)
    [I.RespectsIso] (S : K ⥤ C) :
    I.arrowLatching (legArrow f (initial.to S)) ↔
      I ((initial.to S).app i) ∧ I (S.map f) := by
  simpa only [initialLegData, Arrow.homMk_left] using
    (arrowLatching_iff_data I (initialLegData f S))

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- Weak equivalences of spans are defined levelwise. -/
scoped instance categoryWithWeakEquivalencesSpan :
    CategoryWithWeakEquivalences (WalkingSpan ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory WalkingSpan

lemma weakEquivalences_span_def : weakEquivalences (WalkingSpan ⥤ C) =
    (weakEquivalences C).functorCategory WalkingSpan := rfl

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (WalkingSpan ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_span_def]
  infer_instance

/-- A map of spans is a weak equivalence exactly when every component is a weak equivalence. -/
@[simp]
lemma weakEquivalence_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔ ∀ j, WeakEquivalence (φ.app j) := by
  simp only [weakEquivalence_iff, weakEquivalences_span_def]
  exact Iff.rfl

end WeakEquivalences

section Fibrations

variable [CategoryWithFibrations C]

/-- Fibrations of spans are defined levelwise. -/
scoped instance categoryWithFibrationsSpan : CategoryWithFibrations (WalkingSpan ⥤ C) where
  fibrations := (fibrations C).functorCategory WalkingSpan

lemma fibrations_span_def : fibrations (WalkingSpan ⥤ C) =
    (fibrations C).functorCategory WalkingSpan := rfl

/-- A map of spans is a fibration exactly when every component is a fibration. -/
@[simp]
lemma fibration_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Fibration φ ↔ ∀ j, Fibration (φ.app j) := by
  simp only [fibration_iff, fibrations_span_def]
  exact Iff.rfl

end Fibrations

section TrivialFibrations

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Projective cofibrations of spans are defined by their left lifting property against levelwise
trivial fibrations; `cofibration_span_iff` gives their latching characterization. -/
scoped instance categoryWithCofibrationsSpan : CategoryWithCofibrations (WalkingSpan ⥤ C) where
  cofibrations := ((trivialFibrations C).functorCategory WalkingSpan).llp

lemma cofibrations_span_def : cofibrations (WalkingSpan ⥤ C) =
    ((trivialFibrations C).functorCategory WalkingSpan).llp := rfl

/-- A map of spans is a trivial fibration exactly when every component is a trivial fibration. -/
lemma trivialFibrations_span_eq : trivialFibrations (WalkingSpan ⥤ C) =
    (trivialFibrations C).functorCategory WalkingSpan := by
  ext S T φ
  constructor
  · rintro ⟨hf, hw⟩ j
    exact ⟨hf j, hw j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

end TrivialFibrations

section Model

variable [ModelCategory C]

/-- Projective cofibrations of spans are the maps satisfying the cofibration latching condition. -/
lemma cofibrations_span_eq_spanLatching :
    cofibrations (WalkingSpan ⥤ C) = (cofibrations C).spanLatching := by
  rw [cofibrations_span_def]
  apply llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
  intro S T φ hφ X Y π hπ
  exact hasLiftingProperty_of_spanLatching _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

instance : IsWeakFactorizationSystem (cofibrations (WalkingSpan ⥤ C))
    (trivialFibrations (WalkingSpan ⥤ C)) := by
  rw [cofibrations_span_eq_spanLatching, trivialFibrations_span_eq]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact hasLiftingProperty_of_spanLatching _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

/-- A map of spans is a projective trivial cofibration exactly when its vertex component and its
two relative latching maps are trivial cofibrations. -/
lemma trivialCofibrations_span_eq_spanLatching :
    trivialCofibrations (WalkingSpan ⥤ C) = (trivialCofibrations C).spanLatching := by
  ext S T φ
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff,
    cofibrations_span_eq_spanLatching, weakEquivalences_span_def,
    mem_spanLatching_iff, mem_spanLatching_iff,
    ← trivialCofibrations_arrow_eq_arrowLatching]
  simp only [mem_trivialCofibrations_iff, weakEquivalence_iff,
    cofibration_iff, cofibrations_arrow_eq_arrowLatching]
  constructor
  · rintro ⟨⟨hc0, hcL, hcR⟩, hw⟩
    exact ⟨⟨hc0, hw WalkingSpan.zero⟩,
      ⟨hcL, ⟨hw WalkingSpan.zero, hw WalkingSpan.left⟩⟩,
      ⟨hcR, ⟨hw WalkingSpan.zero, hw WalkingSpan.right⟩⟩⟩
  · rintro ⟨⟨hc0, hw0⟩, ⟨hcL, ⟨_, hwL⟩⟩, ⟨hcR, ⟨_, hwR⟩⟩⟩
    refine ⟨⟨hc0, hcL, hcR⟩, ?_⟩
    rintro (_ | _ | _)
    exacts [hw0, hwL, hwR]

instance : IsWeakFactorizationSystem (trivialCofibrations (WalkingSpan ⥤ C))
    (fibrations (WalkingSpan ⥤ C)) := by
  rw [trivialCofibrations_span_eq_spanLatching, fibrations_span_def]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact hasLiftingProperty_of_spanLatching _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

/-- The projective model structure on the category of spans. -/
scoped instance modelCategorySpan : ModelCategory (WalkingSpan ⥤ C) :=
  ModelCategory.mk' (WalkingSpan ⥤ C)

/-- A map of spans is a projective cofibration exactly when its vertex component and its two
actual relative-latching maps are cofibrations. -/
@[simp]
lemma cofibration_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Cofibration φ ↔ Cofibration (φ.app WalkingSpan.zero) ∧
      Cofibration (arrowLatchingMap (spanLeftArrow φ)) ∧
      Cofibration (arrowLatchingMap (spanRightArrow φ)) := by
  simp only [cofibration_iff, cofibrations_span_eq_spanLatching, spanLatching_iff]

/-- Every component of a projective cofibration of spans is a cofibration. -/
lemma cofibration_span_app {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hφ : Cofibration φ) (j : WalkingSpan) : Cofibration (φ.app j) := by
  rw [cofibration_iff, cofibrations_span_eq_spanLatching] at hφ
  rcases j with (_ | _ | _)
  · exact (cofibration_iff _).2 hφ.1
  · apply cofibration_arrow_right (spanLeftArrow φ)
    rw [cofibration_iff, cofibrations_arrow_eq_arrowLatching]
    exact hφ.2.1
  · apply cofibration_arrow_right (spanRightArrow φ)
    rw [cofibration_iff, cofibrations_arrow_eq_arrowLatching]
    exact hφ.2.2

/-- A span is projectively cofibrant exactly when its three objects are cofibrant and its two legs
are cofibrations. -/
@[simp high]
lemma isCofibrant_span_iff (S : WalkingSpan ⥤ C) :
    IsCofibrant S ↔
      (IsCofibrant (S.obj WalkingSpan.zero) ∧ IsCofibrant (S.obj WalkingSpan.left) ∧
        IsCofibrant (S.obj WalkingSpan.right)) ∧
      Cofibration (S.map WalkingSpan.Hom.fst) ∧ Cofibration (S.map WalkingSpan.Hom.snd) := by
  have h0 := initialObjIsInitial (C := C) WalkingSpan.zero
  constructor
  · intro hS
    have h : (cofibrations C).spanLatching (initial.to S) := by
      rw [← cofibrations_span_eq_spanLatching, ← cofibration_iff]
      exact hS
    rcases h with ⟨hc0, hcL, hcR⟩
    rw [arrowLatching_initial_leg_iff] at hcL hcR
    have hcof0 : IsCofibrant (S.obj WalkingSpan.zero) :=
      (isCofibrant_iff_of_isInitial ((initial.to S).app WalkingSpan.zero) h0).2
        ((cofibration_iff _).2 hc0)
    have : IsCofibrant (S.obj WalkingSpan.zero) := hcof0
    have : Cofibration (S.map WalkingSpan.Hom.fst) := (cofibration_iff _).2 hcL.2
    have : Cofibration (S.map WalkingSpan.Hom.snd) := (cofibration_iff _).2 hcR.2
    exact ⟨⟨hcof0, isCofibrant_of_cofibration (S.map WalkingSpan.Hom.fst),
      isCofibrant_of_cofibration (S.map WalkingSpan.Hom.snd)⟩, inferInstance, inferInstance⟩
  · rintro ⟨⟨hcof0, _hcofL, _hcofR⟩, hfst, hsnd⟩
    rw [isCofibrant_iff, cofibration_iff, cofibrations_span_eq_spanLatching]
    have hc0 : cofibrations C ((initial.to S).app WalkingSpan.zero) :=
      (cofibration_iff _).1
        ((isCofibrant_iff_of_isInitial ((initial.to S).app WalkingSpan.zero) h0).1 hcof0)
    refine ⟨hc0, ?_, ?_⟩
    · exact (arrowLatching_initial_leg_iff WalkingSpan.Hom.fst (cofibrations C) S).2
        ⟨hc0, (cofibration_iff _).1 hfst⟩
    · exact (arrowLatching_initial_leg_iff WalkingSpan.Hom.snd (cofibrations C) S).2
        ⟨hc0, (cofibration_iff _).1 hsnd⟩

end Model

end HomotopicalAlgebra.Projective
