/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Arrow
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# The projective model structure on spans

Spans are diagrams indexed by `WalkingSpan`. Their projective cofibrations have a cofibrant central
component and a cofibration condition at each of the two outer vertices. Both conditions use the
actual relative-latching maps developed for arrows.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- The arrow associated to the left leg of a map of spans. -/
abbrev spanLeftArrow {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Arrow.mk (S.map WalkingSpan.Hom.fst) ⟶ Arrow.mk (T.map WalkingSpan.Hom.fst) :=
  Arrow.homMk (φ.app WalkingSpan.zero) (φ.app WalkingSpan.left)
    (φ.naturality WalkingSpan.Hom.fst).symm

/-- The arrow associated to the right leg of a map of spans. -/
abbrev spanRightArrow {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Arrow.mk (S.map WalkingSpan.Hom.snd) ⟶ Arrow.mk (T.map WalkingSpan.Hom.snd) :=
  Arrow.homMk (φ.app WalkingSpan.zero) (φ.app WalkingSpan.right)
    (φ.naturality WalkingSpan.Hom.snd).symm

instance {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    [HasPushout (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero)] :
    HasPushout (Arrow.mk (S.map WalkingSpan.Hom.fst)).hom (spanLeftArrow φ).left :=
  inferInstanceAs (HasPushout (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero))

instance {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    [HasPushout (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero)] :
    HasPushout (Arrow.mk (S.map WalkingSpan.Hom.snd)).hom (spanRightArrow φ).left :=
  inferInstanceAs (HasPushout (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero))

@[simp, reassoc]
lemma arrowLatchingMap_spanLeftArrow_inl {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    [HasPushout (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero)] :
    pushout.inl (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero) ≫
      arrowLatchingMap (spanLeftArrow φ) = φ.app WalkingSpan.left := by
  exact arrowLatchingMap_inl (spanLeftArrow φ)

@[simp, reassoc]
lemma arrowLatchingMap_spanRightArrow_inl {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    [HasPushout (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero)] :
    pushout.inl (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero) ≫
      arrowLatchingMap (spanRightArrow φ) = φ.app WalkingSpan.right := by
  exact arrowLatchingMap_inl (spanRightArrow φ)

/-- Relative projective maps of spans: one condition at the centre and one at each outer vertex. -/
def spanRelative (I : MorphismProperty C) : MorphismProperty (WalkingSpan ⥤ C) :=
  fun _ _ φ ↦ I (φ.app WalkingSpan.zero) ∧
    arrowRelative I (spanLeftArrow φ) ∧ arrowRelative I (spanRightArrow φ)

lemma spanRelative_iff (I : MorphismProperty C) [HasPushouts C] [I.RespectsIso]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    spanRelative I φ ↔ I (φ.app WalkingSpan.zero) ∧
      I (arrowLatchingMap (spanLeftArrow φ)) ∧ I (arrowLatchingMap (spanRightArrow φ)) := by
  constructor
  · rintro ⟨h0, hL, hR⟩
    rw [arrowRelative_iff] at hL hR
    exact ⟨h0, hL.2, hR.2⟩
  · rintro ⟨h0, hL, hR⟩
    exact ⟨h0, (arrowRelative_iff _ _).2 ⟨h0, hL⟩,
      (arrowRelative_iff _ _).2 ⟨h0, hR⟩⟩

/-- Produce the left component of a lift of spans from a prescribed central lift. -/
lemma exists_lift_spanLeft (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {S T X Y : WalkingSpan ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (d : ArrowLatchingData (spanLeftArrow φ)) (hd : I d.corner)
    (hπ : J.functorCategory WalkingSpan π) {a : S ⟶ X} {b : T ⟶ Y}
    (sq : CommSq a φ π b) (l : T.obj WalkingSpan.zero ⟶ X.obj WalkingSpan.zero)
    (hl : φ.app WalkingSpan.zero ≫ l = a.app WalkingSpan.zero)
    (hp : l ≫ π.app WalkingSpan.zero = b.app WalkingSpan.zero) :
    ∃ lL : T.obj WalkingSpan.left ⟶ X.obj WalkingSpan.left,
      φ.app WalkingSpan.left ≫ lL = a.app WalkingSpan.left ∧
      T.map WalkingSpan.Hom.fst ≫ lL = l ≫ X.map WalkingSpan.Hom.fst ∧
      lL ≫ π.app WalkingSpan.left = b.app WalkingSpan.left := by
  let φL := spanLeftArrow φ
  let πL := spanLeftArrow π
  let aL := spanLeftArrow a
  let bL := spanLeftArrow b
  have sqL : CommSq aL φL πL bL := by
    constructor
    apply Arrow.hom_ext
    · exact congr_app sq.w WalkingSpan.zero
    · exact congr_app sq.w WalkingSpan.left
  obtain ⟨r, hr₁, hr₂, hr₃⟩ :=
    d.exists_lift aL bL sqL l hl hp (hlift _ _ hd (hπ WalkingSpan.left))
  exact ⟨r, hr₁, hr₂, hr₃⟩

/-- Produce the right component of a lift of spans from a prescribed central lift. -/
lemma exists_lift_spanRight (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {S T X Y : WalkingSpan ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (d : ArrowLatchingData (spanRightArrow φ)) (hd : I d.corner)
    (hπ : J.functorCategory WalkingSpan π) {a : S ⟶ X} {b : T ⟶ Y}
    (sq : CommSq a φ π b) (l : T.obj WalkingSpan.zero ⟶ X.obj WalkingSpan.zero)
    (hl : φ.app WalkingSpan.zero ≫ l = a.app WalkingSpan.zero)
    (hp : l ≫ π.app WalkingSpan.zero = b.app WalkingSpan.zero) :
    ∃ lR : T.obj WalkingSpan.right ⟶ X.obj WalkingSpan.right,
      φ.app WalkingSpan.right ≫ lR = a.app WalkingSpan.right ∧
      T.map WalkingSpan.Hom.snd ≫ lR = l ≫ X.map WalkingSpan.Hom.snd ∧
      lR ≫ π.app WalkingSpan.right = b.app WalkingSpan.right := by
  let φR := spanRightArrow φ
  let πR := spanRightArrow π
  let aR := spanRightArrow a
  let bR := spanRightArrow b
  have sqR : CommSq aR φR πR bR := by
    constructor
    apply Arrow.hom_ext
    · exact congr_app sq.w WalkingSpan.zero
    · exact congr_app sq.w WalkingSpan.right
  obtain ⟨r, hr₁, hr₂, hr₃⟩ :=
    d.exists_lift aR bR sqR l hl hp (hlift _ _ hd (hπ WalkingSpan.right))
  exact ⟨r, hr₁, hr₂, hr₃⟩

/-- Lift a relative map of spans against a levelwise map. -/
lemma hasLiftingProperty_of_spanRelative (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {S T X Y : WalkingSpan ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (hφ : spanRelative I φ) (hπ : J.functorCategory WalkingSpan π) :
    HasLiftingProperty φ π := by
  rcases hφ with ⟨h0, ⟨_, dL, hdL⟩, ⟨_, dR, hdR⟩⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq0 : CommSq (a.app WalkingSpan.zero) (φ.app WalkingSpan.zero)
      (π.app WalkingSpan.zero) (b.app WalkingSpan.zero) :=
    ⟨congr_app sq.w WalkingSpan.zero⟩
  have : HasLiftingProperty (φ.app WalkingSpan.zero) (π.app WalkingSpan.zero) :=
    hlift _ _ h0 (hπ WalkingSpan.zero)
  obtain ⟨lL, hfacL, hcommL, hpL⟩ := exists_lift_spanLeft I J hlift φ π dL hdL hπ
    sq sq0.lift sq0.fac_left sq0.fac_right
  obtain ⟨lR, hfacR, hcommR, hpR⟩ := exists_lift_spanRight I J hlift φ π dR hdR hπ
    sq sq0.lift sq0.fac_left sq0.fac_right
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

/-- The left factor of `spanFactorization` is relative for the chosen left class. -/
lemma spanFactorization_relativeLeft (I J : MorphismProperty C) [HasPushouts C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hf : I.MapFactorizationData J (φ.app WalkingSpan.zero))
    (kL : pushout (S.map WalkingSpan.Hom.fst) hf.i ⟶ T.obj WalkingSpan.left)
    (hkL : I.MapFactorizationData J kL)
    (kR : pushout (S.map WalkingSpan.Hom.snd) hf.i ⟶ T.obj WalkingSpan.right)
    (hkR : I.MapFactorizationData J kR)
    (i : S ⟶ span (pushout.inr (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i)
      (pushout.inr (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i))
    (hi0 : i.app WalkingSpan.zero = hf.i)
    (hiL : i.app WalkingSpan.left = pushout.inl (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i) :
    arrowRelative I (spanLeftArrow i) := by
  refine ⟨?_, ⟨
    { P := pushout (S.map WalkingSpan.Hom.fst) hf.i
      inl := pushout.inl (S.map WalkingSpan.Hom.fst) hf.i
      inr := pushout.inr (S.map WalkingSpan.Hom.fst) hf.i
      isPushout := by
        rw [show (spanLeftArrow i).left = hf.i from hi0]
        exact .of_hasPushout _ _
      corner := hkL.i
      inl_corner := hiL.symm
      inr_corner := rfl }, hkL.hi⟩⟩
  rw [show (spanLeftArrow i).left = hf.i from hi0]
  exact hf.hi

/-- The right factor of `spanFactorization` is relative for the chosen left class. -/
lemma spanFactorization_relativeRight (I J : MorphismProperty C) [HasPushouts C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hf : I.MapFactorizationData J (φ.app WalkingSpan.zero))
    (kR : pushout (S.map WalkingSpan.Hom.snd) hf.i ⟶ T.obj WalkingSpan.right)
    (hkR : I.MapFactorizationData J kR)
    (kL : pushout (S.map WalkingSpan.Hom.fst) hf.i ⟶ T.obj WalkingSpan.left)
    (hkL : I.MapFactorizationData J kL)
    (i : S ⟶ span (pushout.inr (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i)
      (pushout.inr (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i))
    (hi0 : i.app WalkingSpan.zero = hf.i)
    (hiR : i.app WalkingSpan.right = pushout.inl (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i) :
    arrowRelative I (spanRightArrow i) := by
  refine ⟨?_, ⟨
    { P := pushout (S.map WalkingSpan.Hom.snd) hf.i
      inl := pushout.inl (S.map WalkingSpan.Hom.snd) hf.i
      inr := pushout.inr (S.map WalkingSpan.Hom.snd) hf.i
      isPushout := by
        rw [show (spanRightArrow i).left = hf.i from hi0]
        exact .of_hasPushout _ _
      corner := hkR.i
      inl_corner := hiR.symm
      inr_corner := rfl }, hkR.hi⟩⟩
  rw [show (spanRightArrow i).left = hf.i from hi0]
  exact hf.hi

/-- The projective factorization of a map of spans. -/
noncomputable def spanFactorization (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    MapFactorizationData ((spanRelative I) ⊓ I.functorCategory WalkingSpan)
      (J.functorCategory WalkingSpan) φ := by
  let hf := factorizationData I J (φ.app WalkingSpan.zero)
  let kL : pushout (S.map WalkingSpan.Hom.fst) hf.i ⟶ T.obj WalkingSpan.left :=
    pushout.desc (φ.app WalkingSpan.left) (hf.p ≫ T.map WalkingSpan.Hom.fst) (by
      rw [← Category.assoc, hf.fac, φ.naturality])
  let hkL := factorizationData I J kL
  let kR : pushout (S.map WalkingSpan.Hom.snd) hf.i ⟶ T.obj WalkingSpan.right :=
    pushout.desc (φ.app WalkingSpan.right) (hf.p ≫ T.map WalkingSpan.Hom.snd) (by
      rw [← Category.assoc, hf.fac, φ.naturality])
  let hkR := factorizationData I J kR
  let Z : WalkingSpan ⥤ C :=
    span (pushout.inr (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i)
      (pushout.inr (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i)
  let i : S ⟶ Z := spanHomMk hf.i
    (pushout.inl (S.map WalkingSpan.Hom.fst) hf.i ≫ hkL.i)
    (pushout.inl (S.map WalkingSpan.Hom.snd) hf.i ≫ hkR.i)
    (by dsimp [Z]; rw [← Category.assoc, ← Category.assoc, pushout.condition])
    (by dsimp [Z]; rw [← Category.assoc, ← Category.assoc, pushout.condition])
  let p : Z ⟶ T := spanHomMk hf.p hkL.p hkR.p
    (by dsimp [Z]; rw [Category.assoc, hkL.fac]; simp [kL])
    (by dsimp [Z]; rw [Category.assoc, hkR.fac]; simp [kR])
  refine { Z := Z, i := i, p := p, fac := ?_, hi := ?_, hp := ?_ }
  · apply NatTrans.ext
    funext j
    rcases j with (_ | _ | _)
    · exact hf.fac
    · simp [i, p, Category.assoc, hkL.fac, kL]
    · simp [i, p, Category.assoc, hkR.fac, kR]
  · refine ⟨⟨hf.hi, ?_, ?_⟩, ?_⟩
    · exact spanFactorization_relativeLeft I J φ hf kL hkL kR hkR i rfl rfl
    · exact spanFactorization_relativeRight I J φ hf kR hkR kL hkL i rfl rfl
    · rintro (_ | _ | _)
      · exact hf.hi
      · exact I.comp_mem _ _
          (MorphismProperty.of_isPushout (.of_hasPushout _ _) hf.hi) hkL.hi
      · exact I.comp_mem _ _
          (MorphismProperty.of_isPushout (.of_hasPushout _ _) hf.hi) hkR.hi
  · rintro (_ | _ | _); exacts [hf.hp, hkL.hp, hkR.hp]

/-- Forget the additional levelwise conclusion of `spanFactorization`. -/
noncomputable def spanFactorization.relative (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    MapFactorizationData (spanRelative I) (J.functorCategory WalkingSpan) φ :=
  let d := spanFactorization I J φ
  { Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := d.hi.1, hp := d.hp }

instance (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition] :
    HasFactorization (spanRelative I) (J.functorCategory WalkingSpan) where
  nonempty_mapFactorizationData φ := ⟨spanFactorization.relative I J φ⟩


/-- The left-leg functor on the category of maps of spans. -/
def spanLeftArrowFunctor : Arrow (WalkingSpan ⥤ C) ⥤ Arrow (Arrow C) where
  obj Φ := Arrow.mk (spanLeftArrow Φ.hom)
  map τ := Arrow.homMk (spanLeftArrow τ.left) (spanLeftArrow τ.right) (by
    apply Arrow.hom_ext
    · exact congr_app τ.w WalkingSpan.zero
    · exact congr_app τ.w WalkingSpan.left)
  map_id Φ := by apply Arrow.hom_ext <;> rfl
  map_comp τ υ := by apply Arrow.hom_ext <;> rfl

/-- The right-leg functor on the category of maps of spans. -/
def spanRightArrowFunctor : Arrow (WalkingSpan ⥤ C) ⥤ Arrow (Arrow C) where
  obj Φ := Arrow.mk (spanRightArrow Φ.hom)
  map τ := Arrow.homMk (spanRightArrow τ.left) (spanRightArrow τ.right) (by
    apply Arrow.hom_ext
    · exact congr_app τ.w WalkingSpan.zero
    · exact congr_app τ.w WalkingSpan.right)
  map_id Φ := by apply Arrow.hom_ext <;> rfl
  map_comp τ υ := by apply Arrow.hom_ext <;> rfl

instance (I : MorphismProperty C) [HasPushouts C] [I.IsStableUnderRetracts] :
    (spanRelative I).IsStableUnderRetracts where
  of_retract h hψ := by
    refine ⟨I.of_retract (h.map ((evaluation WalkingSpan C).obj WalkingSpan.zero)) hψ.1,
      (arrowRelative I).of_retract ?_ hψ.2.1, (arrowRelative I).of_retract ?_ hψ.2.2⟩
    · exact Retract.map h spanLeftArrowFunctor
    · exact Retract.map h spanRightArrowFunctor

instance (W : MorphismProperty C) [W.IsStableUnderComposition] (J : Type*) [Category* J] :
    (W.functorCategory J).IsStableUnderComposition where
  comp_mem f g hf hg j := by
    simpa only [NatTrans.comp_app] using W.comp_mem (f.app j) (g.app j) (hf j) (hg j)

instance (W W' : MorphismProperty C) [W.HasOfPostcompProperty W']
    (J : Type*) [Category* J] :
    (W.functorCategory J).HasOfPostcompProperty (W'.functorCategory J) where
  of_postcomp f g hg hfg j := by
    simpa only [NatTrans.comp_app] using W.of_postcomp (f.app j) (g.app j) (hg j) (hfg j)

instance (W W' : MorphismProperty C) [W.HasOfPrecompProperty W']
    (J : Type*) [Category* J] :
    (W.functorCategory J).HasOfPrecompProperty (W'.functorCategory J) where
  of_precomp f g hf hfg j := by
    simpa only [NatTrans.comp_app] using W.of_precomp (f.app j) (g.app j) (hf j) (hfg j)

instance (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    (J : Type*) [Category* J] : (W.functorCategory J).HasTwoOutOfThreeProperty where

section Model

variable [ModelCategory C]

instance categoryWithWeakEquivalencesSpan : CategoryWithWeakEquivalences (WalkingSpan ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory WalkingSpan

instance categoryWithFibrationsSpan : CategoryWithFibrations (WalkingSpan ⥤ C) where
  fibrations := (fibrations C).functorCategory WalkingSpan

instance categoryWithCofibrationsSpan : CategoryWithCofibrations (WalkingSpan ⥤ C) where
  cofibrations := ((trivialFibrations C).functorCategory WalkingSpan).llp

lemma weakEquivalences_span_def : weakEquivalences (WalkingSpan ⥤ C) =
    (weakEquivalences C).functorCategory WalkingSpan := rfl

lemma fibrations_span_def : fibrations (WalkingSpan ⥤ C) =
    (fibrations C).functorCategory WalkingSpan := rfl

lemma cofibrations_span_def : cofibrations (WalkingSpan ⥤ C) =
    ((trivialFibrations C).functorCategory WalkingSpan).llp := rfl

lemma trivialFibrations_span_eq : trivialFibrations (WalkingSpan ⥤ C) =
    (trivialFibrations C).functorCategory WalkingSpan := by
  ext S T φ
  constructor
  · rintro ⟨hf, hw⟩ j
    exact ⟨hf j, hw j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

lemma cofibrations_span_eq_relative :
    cofibrations (WalkingSpan ⥤ C) = spanRelative (cofibrations C) := by
  change ((trivialFibrations C).functorCategory WalkingSpan).llp = _
  apply llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
  intro S T φ hφ X Y π hπ
  exact hasLiftingProperty_of_spanRelative _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

instance : IsWeakFactorizationSystem (cofibrations (WalkingSpan ⥤ C))
    (trivialFibrations (WalkingSpan ⥤ C)) := by
  rw [cofibrations_span_eq_relative, trivialFibrations_span_eq]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact hasLiftingProperty_of_spanRelative _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

lemma trivialCofibrations_span_eq_relative :
    trivialCofibrations (WalkingSpan ⥤ C) = spanRelative (trivialCofibrations C) := by
  ext S T φ
  change cofibrations (WalkingSpan ⥤ C) φ ∧
    (weakEquivalences C).functorCategory WalkingSpan φ ↔ _
  rw [cofibrations_span_eq_relative, spanRelative_iff, spanRelative_iff]
  constructor
  · rintro ⟨⟨hc0, hcL, hcR⟩, hw⟩
    have hinlL : trivialCofibrations C
        (pushout.inl (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero)) :=
      MorphismProperty.of_isPushout (.of_hasPushout _ _) ⟨hc0, hw WalkingSpan.zero⟩
    have hinlR : trivialCofibrations C
        (pushout.inl (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero)) :=
      MorphismProperty.of_isPushout (.of_hasPushout _ _) ⟨hc0, hw WalkingSpan.zero⟩
    have hcompL : weakEquivalences C
        (pushout.inl (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero) ≫
          arrowLatchingMap (spanLeftArrow φ)) := by
      rw [arrowLatchingMap_spanLeftArrow_inl]
      exact hw WalkingSpan.left
    have hcompR : weakEquivalences C
        (pushout.inl (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero) ≫
          arrowLatchingMap (spanRightArrow φ)) := by
      rw [arrowLatchingMap_spanRightArrow_inl]
      exact hw WalkingSpan.right
    exact ⟨⟨hc0, hw WalkingSpan.zero⟩,
      ⟨hcL, (weakEquivalences C).of_precomp _ _ hinlL.2 hcompL⟩,
      ⟨hcR, (weakEquivalences C).of_precomp _ _ hinlR.2 hcompR⟩⟩
  · rintro ⟨⟨hc0, hw0⟩, ⟨hcL, hwcL⟩, hcR, hwcR⟩
    have hinlL : trivialCofibrations C
        (pushout.inl (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero)) :=
      MorphismProperty.of_isPushout (.of_hasPushout _ _) ⟨hc0, hw0⟩
    have hinlR : trivialCofibrations C
        (pushout.inl (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero)) :=
      MorphismProperty.of_isPushout (.of_hasPushout _ _) ⟨hc0, hw0⟩
    have hwL : weakEquivalences C (φ.app WalkingSpan.left) := by
      rw [← arrowLatchingMap_spanLeftArrow_inl (φ := φ)]
      exact (weakEquivalences C).comp_mem _ _ hinlL.2 hwcL
    have hwR : weakEquivalences C (φ.app WalkingSpan.right) := by
      rw [← arrowLatchingMap_spanRightArrow_inl (φ := φ)]
      exact (weakEquivalences C).comp_mem _ _ hinlR.2 hwcR
    refine ⟨⟨hc0, hcL, hcR⟩, ?_⟩
    rintro (_ | _ | _)
    · exact hw0
    · exact hwL
    · exact hwR

instance : IsWeakFactorizationSystem (trivialCofibrations (WalkingSpan ⥤ C))
    (fibrations (WalkingSpan ⥤ C)) := by
  rw [trivialCofibrations_span_eq_relative, fibrations_span_def]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact hasLiftingProperty_of_spanRelative _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

instance : (weakEquivalences (WalkingSpan ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_span_def]
  infer_instance

/-- The projective model structure on the category of spans. -/
instance ModelCategory.span : ModelCategory (WalkingSpan ⥤ C) :=
  ModelCategory.mk' (WalkingSpan ⥤ C)

lemma weakEquivalence_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔ ∀ j, WeakEquivalence (φ.app j) := by
  simp only [weakEquivalence_iff, weakEquivalences_span_def]
  exact Iff.rfl

lemma fibration_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Fibration φ ↔ ∀ j, Fibration (φ.app j) := by
  simp only [fibration_iff, fibrations_span_def]
  exact Iff.rfl

/-- A map of spans is a projective cofibration exactly when its central component and its two
actual relative-latching maps are cofibrations. -/
lemma cofibration_span_iff {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    Cofibration φ ↔ Cofibration (φ.app WalkingSpan.zero) ∧
      Cofibration (arrowLatchingMap (spanLeftArrow φ)) ∧
      Cofibration (arrowLatchingMap (spanRightArrow φ)) := by
  simp only [cofibration_iff, cofibrations_span_eq_relative, spanRelative_iff]


/-- Every object of the initial span diagram is initial. -/
noncomputable def initialSpanObjIsInitial [HasInitial C] (j : WalkingSpan) :
    IsInitial ((⊥_ (WalkingSpan ⥤ C)).obj j) :=
  initialIsInitial.isInitialObj ((evaluation WalkingSpan C).obj j) (⊥_ (WalkingSpan ⥤ C))

/-- For the left leg of the map from the initial span, choose the central object as the pushout.
The corner is then exactly the left leg. -/
noncomputable def initialSpanLeftData (S : WalkingSpan ⥤ C) :
    ArrowLatchingData (spanLeftArrow (initial.to S)) where
  P := S.obj WalkingSpan.zero
  inl := (initialSpanObjIsInitial WalkingSpan.left).to (S.obj WalkingSpan.zero)
  inr := 𝟙 _
  isPushout := by
    have h0 := initialSpanObjIsInitial (C := C) WalkingSpan.zero
    have hL := initialSpanObjIsInitial (C := C) WalkingSpan.left
    let e := h0.uniqueUpToIso hL
    have he : (⊥_ (WalkingSpan ⥤ C)).map WalkingSpan.Hom.fst = e.hom := h0.hom_ext _ _
    have : IsIso (Arrow.mk ((⊥_ (WalkingSpan ⥤ C)).map WalkingSpan.Hom.fst)).hom := by
      change IsIso ((⊥_ (WalkingSpan ⥤ C)).map WalkingSpan.Hom.fst)
      rw [he]
      infer_instance
    exact IsPushout.of_horiz_isIso ⟨h0.hom_ext _ _⟩
  corner := S.map WalkingSpan.Hom.fst
  inl_corner := by
    exact (initialSpanObjIsInitial (C := C) WalkingSpan.left).hom_ext _ _
  inr_corner := by simp

/-- For the right leg of the map from the initial span, choose the central object as the pushout.
The corner is then exactly the right leg. -/
noncomputable def initialSpanRightData (S : WalkingSpan ⥤ C) :
    ArrowLatchingData (spanRightArrow (initial.to S)) where
  P := S.obj WalkingSpan.zero
  inl := (initialSpanObjIsInitial WalkingSpan.right).to (S.obj WalkingSpan.zero)
  inr := 𝟙 _
  isPushout := by
    have h0 := initialSpanObjIsInitial (C := C) WalkingSpan.zero
    have hR := initialSpanObjIsInitial (C := C) WalkingSpan.right
    let e := h0.uniqueUpToIso hR
    have he : (⊥_ (WalkingSpan ⥤ C)).map WalkingSpan.Hom.snd = e.hom := h0.hom_ext _ _
    have : IsIso (Arrow.mk ((⊥_ (WalkingSpan ⥤ C)).map WalkingSpan.Hom.snd)).hom := by
      change IsIso ((⊥_ (WalkingSpan ⥤ C)).map WalkingSpan.Hom.snd)
      rw [he]
      infer_instance
    exact IsPushout.of_horiz_isIso ⟨h0.hom_ext _ _⟩
  corner := S.map WalkingSpan.Hom.snd
  inl_corner := by
    exact (initialSpanObjIsInitial (C := C) WalkingSpan.right).hom_ext _ _
  inr_corner := by simp

lemma arrowRelative_initial_spanLeft_iff (I : MorphismProperty C) [I.RespectsIso]
    (S : WalkingSpan ⥤ C) :
    arrowRelative I (spanLeftArrow (initial.to S)) ↔
      I ((initial.to S).app WalkingSpan.zero) ∧ I (S.map WalkingSpan.Hom.fst) := by
  simpa only [initialSpanLeftData, spanLeftArrow, Arrow.homMk_left] using
    (arrowRelative_iff_data I (initialSpanLeftData S))

lemma arrowRelative_initial_spanRight_iff (I : MorphismProperty C) [I.RespectsIso]
    (S : WalkingSpan ⥤ C) :
    arrowRelative I (spanRightArrow (initial.to S)) ↔
      I ((initial.to S).app WalkingSpan.zero) ∧ I (S.map WalkingSpan.Hom.snd) := by
  simpa only [initialSpanRightData, spanRightArrow, Arrow.homMk_left] using
    (arrowRelative_iff_data I (initialSpanRightData S))

/-- A span is projectively cofibrant exactly when its three objects are cofibrant and its two legs
are cofibrations. -/
lemma isCofibrant_span_iff (S : WalkingSpan ⥤ C) :
    IsCofibrant S ↔
      (IsCofibrant (S.obj WalkingSpan.zero) ∧ IsCofibrant (S.obj WalkingSpan.left) ∧
        IsCofibrant (S.obj WalkingSpan.right)) ∧
      Cofibration (S.map WalkingSpan.Hom.fst) ∧ Cofibration (S.map WalkingSpan.Hom.snd) := by
  have h0 := initialSpanObjIsInitial (C := C) WalkingSpan.zero
  constructor
  · intro hS
    have h : spanRelative (cofibrations C) (initial.to S) := by
      rw [← cofibrations_span_eq_relative, ← cofibration_iff]
      exact hS
    rcases h with ⟨hc0, hcL, hcR⟩
    rw [arrowRelative_initial_spanLeft_iff] at hcL
    rw [arrowRelative_initial_spanRight_iff] at hcR
    have hcof0 : IsCofibrant (S.obj WalkingSpan.zero) :=
      (isCofibrant_iff_of_isInitial ((initial.to S).app WalkingSpan.zero) h0).2
        ((cofibration_iff _).2 hc0)
    have : IsCofibrant (S.obj WalkingSpan.zero) := hcof0
    have : Cofibration (S.map WalkingSpan.Hom.fst) := (cofibration_iff _).2 hcL.2
    have : Cofibration (S.map WalkingSpan.Hom.snd) := (cofibration_iff _).2 hcR.2
    exact ⟨⟨hcof0, isCofibrant_of_cofibration (S.map WalkingSpan.Hom.fst),
      isCofibrant_of_cofibration (S.map WalkingSpan.Hom.snd)⟩, inferInstance, inferInstance⟩
  · rintro ⟨⟨hcof0, _hcofL, _hcofR⟩, hfst, hsnd⟩
    change Cofibration (initial.to S)
    rw [cofibration_iff, cofibrations_span_eq_relative]
    have hc0 : cofibrations C ((initial.to S).app WalkingSpan.zero) :=
      (cofibration_iff _).1
        ((isCofibrant_iff_of_isInitial ((initial.to S).app WalkingSpan.zero) h0).1 hcof0)
    refine ⟨hc0, ?_, ?_⟩
    · exact (arrowRelative_initial_spanLeft_iff (cofibrations C) S).2
        ⟨hc0, (cofibration_iff _).1 hfst⟩
    · exact (arrowRelative_initial_spanRight_iff (cofibrations C) S).2
        ⟨hc0, (cofibration_iff _).1 hsnd⟩

end Model

end HomotopicalAlgebra.Projective
