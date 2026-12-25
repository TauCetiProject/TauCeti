/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# The projective model structure on arrows

This file develops the relative-latching characterization of projective cofibrations in an arrow
category. The construction is organized around the functor sending a morphism of arrows to its
relative latching map. This makes stability under retracts a formal consequence of functoriality.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- The relative latching map of a morphism `φ : f ⟶ g` of arrows. Its source is the pushout of
`f.hom` and `φ.left`, and its two restrictions are `φ.right` and `g.hom`, in that order. -/
noncomputable def arrowLatchingMap {f g : Arrow C} (φ : f ⟶ g)
    [HasPushout f.hom φ.left] : pushout f.hom φ.left ⟶ g.right :=
  pushout.desc φ.right g.hom φ.w.symm

@[simp, reassoc]
lemma arrowLatchingMap_inl {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    pushout.inl f.hom φ.left ≫ arrowLatchingMap φ = φ.right := by
  simp [arrowLatchingMap]

@[simp, reassoc]
lemma arrowLatchingMap_inr {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    pushout.inr f.hom φ.left ≫ arrowLatchingMap φ = g.hom := by
  simp [arrowLatchingMap]

/-- A relative latching square, with an arbitrary choice of pushout rather than the chosen one. -/
structure ArrowLatchingData {f g : Arrow C} (φ : f ⟶ g) where
  /-- The object completing the pushout square. -/
  P : C
  /-- The inclusion of the source arrow's target. -/
  inl : f.right ⟶ P
  /-- The inclusion of the target arrow's source. -/
  inr : g.left ⟶ P
  /-- The two inclusions form a pushout. -/
  isPushout : IsPushout f.hom φ.left inl inr
  /-- The comparison map from the pushout to the target arrow's target. -/
  corner : P ⟶ g.right
  /-- The left inclusion followed by the corner is the right component of the map. -/
  inl_corner : inl ≫ corner = φ.right
  /-- The right inclusion followed by the corner is the target arrow. -/
  inr_corner : inr ≫ corner = g.hom

/-- The chosen pushout supplies relative latching data. -/
noncomputable def ArrowLatchingData.canonical {f g : Arrow C} (φ : f ⟶ g)
    [HasPushout f.hom φ.left] : ArrowLatchingData φ where
  P := pushout f.hom φ.left
  inl := pushout.inl f.hom φ.left
  inr := pushout.inr f.hom φ.left
  isPushout := .of_hasPushout _ _
  corner := arrowLatchingMap φ
  inl_corner := by simp
  inr_corner := by simp

/-- A morphism of arrows is relative for `I` if its source component and a relative latching map
belong to `I`. The existential pushout presentation is useful in factorization proofs. -/
def arrowRelative (I : MorphismProperty C) : MorphismProperty (Arrow C) :=
  fun _ _ φ ↦ I φ.left ∧ ∃ d : ArrowLatchingData φ, I d.corner

lemma arrowRelative_iff (I : MorphismProperty C) [I.RespectsIso]
    {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    arrowRelative I φ ↔ I φ.left ∧ I (arrowLatchingMap φ) := by
  constructor
  · rintro ⟨hl, d, hd⟩
    refine ⟨hl, ?_⟩
    have eq : d.corner = d.isPushout.isoPushout.hom ≫ arrowLatchingMap φ := by
      apply d.isPushout.hom_ext
      · rw [← Category.assoc, d.isPushout.inl_isoPushout_hom, arrowLatchingMap_inl,
          d.inl_corner]
      · rw [← Category.assoc, d.isPushout.inr_isoPushout_hom, arrowLatchingMap_inr,
          d.inr_corner]
    rw [eq] at hd
    exact (I.cancel_left_of_respectsIso _ _).1 hd
  · rintro ⟨hl, hc⟩
    exact ⟨hl, ArrowLatchingData.canonical φ, hc⟩

lemma ArrowLatchingData.corner_mem_iff (I : MorphismProperty C) [I.RespectsIso]
    {f g : Arrow C} {φ : f ⟶ g} (d d' : ArrowLatchingData φ) :
    I d.corner ↔ I d'.corner := by
  have eq : d.corner =
      (d.isPushout.isoIsPushout _ _ d'.isPushout).hom ≫ d'.corner := by
    apply d.isPushout.hom_ext
    · rw [← Category.assoc, d.isPushout.inl_isoIsPushout_hom, d'.inl_corner, d.inl_corner]
    · rw [← Category.assoc, d.isPushout.inr_isoIsPushout_hom, d'.inr_corner, d.inr_corner]
  rw [eq]
  exact I.cancel_left_of_respectsIso _ _

lemma arrowRelative_iff_data (I : MorphismProperty C) [I.RespectsIso]
    {f g : Arrow C} {φ : f ⟶ g} (d : ArrowLatchingData φ) :
    arrowRelative I φ ↔ I φ.left ∧ I d.corner := by
  constructor
  · rintro ⟨hl, d', hd'⟩
    exact ⟨hl, (d'.corner_mem_iff I d).1 hd'⟩
  · rintro ⟨hl, hd⟩
    exact ⟨hl, d, hd⟩

/-- Map relative latching objects along a morphism in `Arrow (Arrow C)`. -/
noncomputable def arrowLatchingObjMap {Φ Ψ : Arrow (Arrow C)} (τ : Φ ⟶ Ψ)
    [HasPushout Φ.left.hom Φ.hom.left] [HasPushout Ψ.left.hom Ψ.hom.left] :
    pushout Φ.left.hom Φ.hom.left ⟶ pushout Ψ.left.hom Ψ.hom.left :=
  pushout.desc
    (τ.left.right ≫ pushout.inl Ψ.left.hom Ψ.hom.left)
    (τ.right.left ≫ pushout.inr Ψ.left.hom Ψ.hom.left) (by
      have hw : τ.left.left ≫ Ψ.hom.left = Φ.hom.left ≫ τ.right.left :=
        congrArg (fun k ↦ k.left) τ.w
      rw [← Category.assoc, ← Category.assoc, ← τ.left.w, Category.assoc,
        pushout.condition, ← Category.assoc, hw])

@[simp, reassoc]
lemma arrowLatchingObjMap_inl {Φ Ψ : Arrow (Arrow C)} (τ : Φ ⟶ Ψ)
    [HasPushout Φ.left.hom Φ.hom.left] [HasPushout Ψ.left.hom Ψ.hom.left] :
    pushout.inl Φ.left.hom Φ.hom.left ≫ arrowLatchingObjMap τ =
      τ.left.right ≫ pushout.inl Ψ.left.hom Ψ.hom.left := by
  simp [arrowLatchingObjMap]

@[simp, reassoc]
lemma arrowLatchingObjMap_inr {Φ Ψ : Arrow (Arrow C)} (τ : Φ ⟶ Ψ)
    [HasPushout Φ.left.hom Φ.hom.left] [HasPushout Ψ.left.hom Ψ.hom.left] :
    pushout.inr Φ.left.hom Φ.hom.left ≫ arrowLatchingObjMap τ =
      τ.right.left ≫ pushout.inr Ψ.left.hom Ψ.hom.left := by
  simp [arrowLatchingObjMap]

/-- Relative latching maps are functorial in morphisms of arrows. -/
noncomputable def arrowLatchingFunctor [HasPushouts C] : Arrow (Arrow C) ⥤ Arrow C where
  obj Φ := Arrow.mk (arrowLatchingMap Φ.hom)
  map {Φ Ψ} τ := Arrow.homMk (arrowLatchingObjMap τ) τ.right.right (by
    -- Expose the structural maps of the two arrow objects made by the functor.
    change arrowLatchingObjMap τ ≫ arrowLatchingMap Ψ.hom =
      arrowLatchingMap Φ.hom ≫ τ.right.right
    apply pushout.hom_ext
    · rw [arrowLatchingObjMap_inl_assoc, arrowLatchingMap_inl,
        arrowLatchingMap_inl_assoc]
      exact congrArg (fun k ↦ k.right) τ.w
    · rw [arrowLatchingObjMap_inr_assoc, arrowLatchingMap_inr,
        arrowLatchingMap_inr_assoc]
      exact τ.right.w)
  map_id Φ := by
    apply Arrow.hom_ext
    · apply pushout.hom_ext <;> simp [arrowLatchingObjMap]
    · rfl
  map_comp τ υ := by
    apply Arrow.hom_ext
    · apply pushout.hom_ext <;> simp [arrowLatchingObjMap]
    · rfl

instance (I : MorphismProperty C) [HasPushouts C] [I.IsStableUnderRetracts] :
    (arrowRelative I).IsStableUnderRetracts where
  of_retract {f g x y} {φ ψ} h hψ := by
    rw [arrowRelative_iff] at hψ ⊢
    have hleft : I φ.left := I.of_retract (h.map Arrow.leftFunc) hψ.1
    have hlat : I (arrowLatchingMap φ) := by
      apply I.of_retract (g := arrowLatchingMap ψ) _ hψ.2
      exact Retract.map h arrowLatchingFunctor
    exact ⟨hleft, hlat⟩


/-- Extend a prescribed source lift through a relative latching square. -/
lemma ArrowLatchingData.exists_lift {f g x y : Arrow C} {φ : f ⟶ g} {π : x ⟶ y}
    (d : ArrowLatchingData φ) (a : f ⟶ x) (b : g ⟶ y) (sq : CommSq a φ π b)
    (l : g.left ⟶ x.left) (hl₁ : φ.left ≫ l = a.left) (hl₂ : l ≫ π.left = b.left)
    (hlift : HasLiftingProperty d.corner π.right) :
    ∃ r : g.right ⟶ x.right,
      φ.right ≫ r = a.right ∧ g.hom ≫ r = l ≫ x.hom ∧ r ≫ π.right = b.right := by
  have := hlift
  let t : d.P ⟶ x.right := d.isPushout.desc a.right (l ≫ x.hom) (by
    rw [← a.w]
    simpa only [Category.assoc] using congrArg (fun q ↦ q ≫ x.hom) hl₁.symm)
  have sqR : CommSq t d.corner π.right b.right := by
    constructor
    apply d.isPushout.hom_ext
    · simp only [t, ← Category.assoc, d.isPushout.inl_desc, d.inl_corner]
      simpa only [Arrow.comp_right] using congrArg (fun k ↦ k.right) sq.w
    · simp only [t, ← Category.assoc, d.isPushout.inr_desc, d.inr_corner]
      rw [Category.assoc, ← π.w, ← Category.assoc, hl₂, b.w]
  refine ⟨sqR.lift, ?_, ?_, sqR.fac_right⟩
  · simp only [← d.inl_corner, Category.assoc, sqR.fac_left, t, d.isPushout.inl_desc]
  · simp only [← d.inr_corner, Category.assoc, sqR.fac_left, t, d.isPushout.inr_desc]

/-- Lift a relative-latching map against a levelwise map. The source lift is used to define a
lifting problem for the relative latching map. -/
lemma hasLiftingProperty_of_arrowRelative (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {f g x y : Arrow C} (φ : f ⟶ g) (π : x ⟶ y)
    (hφ : arrowRelative I φ) (hπ : J.arrow π) : HasLiftingProperty φ π := by
  rcases hφ with ⟨hφl, d, hd⟩
  rcases hπ with ⟨hπl, hπr⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sqL : CommSq a.left φ.left π.left b.left :=
    ⟨congrArg (fun k ↦ k.left) sq.w⟩
  have : HasLiftingProperty φ.left π.left := hlift _ _ hφl hπl
  let t : d.P ⟶ x.right := d.isPushout.desc a.right (sqL.lift ≫ x.hom) (by
    rw [← a.w]
    simpa only [Category.assoc] using
      congrArg (fun q ↦ q ≫ x.hom) sqL.fac_left.symm)
  have : HasLiftingProperty d.corner π.right := hlift _ _ hd hπr
  have sqR : CommSq t d.corner π.right b.right := by
    constructor
    apply d.isPushout.hom_ext
    · simp only [t, ← Category.assoc, d.isPushout.inl_desc, d.inl_corner]
      simpa only [Arrow.comp_right] using congrArg (fun k ↦ k.right) sq.w
    · simp only [t, ← Category.assoc, d.isPushout.inr_desc, d.inr_corner]
      rw [Category.assoc, ← π.w, ← Category.assoc, sqL.fac_right, b.w]
  have hright₁ : φ.right ≫ sqR.lift = a.right := by
    simp only [← d.inl_corner, Category.assoc, sqR.fac_left, t, d.isPushout.inl_desc]
  have hright₂ : g.hom ≫ sqR.lift = sqL.lift ≫ x.hom := by
    simp only [← d.inr_corner, Category.assoc, sqR.fac_left, t, d.isPushout.inr_desc]
  exact CommSq.HasLift.mk'
    { l := Arrow.homMk sqL.lift sqR.lift hright₂.symm
      fac_left := by
        apply Arrow.hom_ext
        · exact sqL.fac_left
        · exact hright₁
      fac_right := by
        apply Arrow.hom_ext
        · exact sqL.fac_right
        · exact sqR.fac_right }

/-- The projective factorization of a morphism of arrows. First factor the source component, then
factor the map from the resulting pushout to the target. The first map is levelwise in `I` as well
as relative for `I`. -/
noncomputable def arrowFactorization (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition]
    {f g : Arrow C} (φ : f ⟶ g) :
    MapFactorizationData ((arrowRelative I) ⊓ I.arrow) J.arrow φ := by
  let hf := factorizationData I J φ.left
  let k : pushout f.hom hf.i ⟶ g.right :=
    pushout.desc φ.right (hf.p ≫ g.hom) (by
      rw [← Category.assoc, hf.fac, φ.w])
  let hk := factorizationData I J k
  let h : Arrow C := Arrow.mk (pushout.inr f.hom hf.i ≫ hk.i)
  let i : f ⟶ h := Arrow.homMk hf.i (pushout.inl f.hom hf.i ≫ hk.i) (by
    dsimp [h]
    rw [← Category.assoc, ← Category.assoc, pushout.condition])
  let p : h ⟶ g := Arrow.homMk hf.p hk.p (by
    dsimp [h]
    rw [Category.assoc, hk.fac]
    simp [k])
  refine { Z := h, i := i, p := p, fac := ?_, hi := ?_, hp := ⟨hf.hp, hk.hp⟩ }
  · apply Arrow.hom_ext
    · exact hf.fac
    · change (pushout.inl f.hom hf.i ≫ hk.i) ≫ hk.p = φ.right
      rw [Category.assoc, hk.fac]
      simp [k]
  · refine ⟨⟨hf.hi, ?_⟩, hf.hi, ?_⟩
    · exact ⟨
        { P := pushout f.hom hf.i
          inl := pushout.inl f.hom hf.i
          inr := pushout.inr f.hom hf.i
          isPushout := .of_hasPushout _ _
          corner := hk.i
          inl_corner := by simp [i]
          inr_corner := by simp [h] }, hk.hi⟩
    · exact I.comp_mem _ _
        (MorphismProperty.of_isPushout (.of_hasPushout f.hom hf.i) hf.hi) hk.hi

/-- Forget the additional levelwise conclusion of `arrowFactorization`. -/
noncomputable def arrowFactorization.relative (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition]
    {f g : Arrow C} (φ : f ⟶ g) : MapFactorizationData (arrowRelative I) J.arrow φ :=
  let d := arrowFactorization I J φ
  { Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := d.hi.1, hp := d.hp }

instance (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] [I.IsStableUnderCobaseChange] [I.IsStableUnderComposition] :
    HasFactorization (arrowRelative I) J.arrow where
  nonempty_mapFactorizationData φ := ⟨arrowFactorization.relative I J φ⟩


instance (W : MorphismProperty C) [W.IsStableUnderComposition] :
    W.arrow.IsStableUnderComposition where
  comp_mem f g hf hg := by
    constructor
    · simpa only [Arrow.comp_left] using W.comp_mem f.left g.left hf.1 hg.1
    · simpa only [Arrow.comp_right] using W.comp_mem f.right g.right hf.2 hg.2

instance (W W' : MorphismProperty C) [W.HasOfPostcompProperty W'] :
    W.arrow.HasOfPostcompProperty W'.arrow where
  of_postcomp f g hg hfg :=
    ⟨W.of_postcomp f.left g.left hg.1 hfg.1, W.of_postcomp f.right g.right hg.2 hfg.2⟩

instance (W W' : MorphismProperty C) [W.HasOfPrecompProperty W'] :
    W.arrow.HasOfPrecompProperty W'.arrow where
  of_precomp f g hf hfg :=
    ⟨W.of_precomp f.left g.left hf.1 hfg.1, W.of_precomp f.right g.right hf.2 hfg.2⟩

instance (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty] :
    W.arrow.HasTwoOutOfThreeProperty where

instance (W : MorphismProperty C) [W.IsStableUnderRetracts] :
    W.arrow.IsStableUnderRetracts where
  of_retract h hw :=
    ⟨W.of_retract (h.map Arrow.leftFunc) hw.1, W.of_retract (h.map Arrow.rightFunc) hw.2⟩

section Model

variable [ModelCategory C]

instance categoryWithWeakEquivalencesArrow : CategoryWithWeakEquivalences (Arrow C) where
  weakEquivalences := (weakEquivalences C).arrow

instance categoryWithFibrationsArrow : CategoryWithFibrations (Arrow C) where
  fibrations := (fibrations C).arrow

/-- Projective cofibrations are initially described by their left lifting property against
levelwise trivial fibrations. They are identified with relative-latching cofibrations below. -/
instance categoryWithCofibrationsArrow : CategoryWithCofibrations (Arrow C) where
  cofibrations := ((trivialFibrations C).arrow).llp

lemma weakEquivalences_arrow_def :
    weakEquivalences (Arrow C) = (weakEquivalences C).arrow := rfl

lemma fibrations_arrow_def : fibrations (Arrow C) = (fibrations C).arrow := rfl

lemma cofibrations_arrow_def :
    cofibrations (Arrow C) = ((trivialFibrations C).arrow).llp := rfl

lemma trivialFibrations_arrow_eq :
    trivialFibrations (Arrow C) = (trivialFibrations C).arrow := by
  ext X Y φ
  constructor
  · rintro ⟨⟨hfX, hfY⟩, hwX, hwY⟩
    exact ⟨⟨hfX, hwX⟩, hfY, hwY⟩
  · rintro ⟨⟨hfX, hwX⟩, hfY, hwY⟩
    exact ⟨⟨hfX, hfY⟩, hwX, hwY⟩

lemma cofibrations_arrow_eq_relative :
    cofibrations (Arrow C) = arrowRelative (cofibrations C) := by
  change ((trivialFibrations C).arrow).llp = _
  apply llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
  intro f g φ hφ x y π hπ
  exact hasLiftingProperty_of_arrowRelative _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

instance : IsWeakFactorizationSystem (cofibrations (Arrow C))
    (trivialFibrations (Arrow C)) := by
  rw [cofibrations_arrow_eq_relative, trivialFibrations_arrow_eq]
  apply IsWeakFactorizationSystem.mk'
  intro f g x y φ π hφ hπ
  exact hasLiftingProperty_of_arrowRelative _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

lemma trivialCofibrations_arrow_eq_relative :
    trivialCofibrations (Arrow C) = arrowRelative (trivialCofibrations C) := by
  ext f g φ
  change cofibrations (Arrow C) φ ∧ (weakEquivalences C).arrow φ ↔ _
  rw [cofibrations_arrow_eq_relative, arrowRelative_iff, arrowRelative_iff]
  constructor
  · rintro ⟨⟨hcl, hcc⟩, hwl, hwr⟩
    have hinl : trivialCofibrations C (pushout.inl f.hom φ.left) :=
      MorphismProperty.of_isPushout (.of_hasPushout f.hom φ.left) ⟨hcl, hwl⟩
    have hcomp : weakEquivalences C (pushout.inl f.hom φ.left ≫ arrowLatchingMap φ) := by
      rw [arrowLatchingMap_inl]
      exact hwr
    exact ⟨⟨hcl, hwl⟩, hcc, (weakEquivalences C).of_precomp _ _ hinl.2 hcomp⟩
  · rintro ⟨hl, hc⟩
    have hinl : trivialCofibrations C (pushout.inl f.hom φ.left) :=
      MorphismProperty.of_isPushout (.of_hasPushout f.hom φ.left) hl
    have hwr : weakEquivalences C φ.right := by
      rw [← arrowLatchingMap_inl φ]
      exact (weakEquivalences C).comp_mem _ _ hinl.2 hc.2
    exact ⟨⟨hl.1, hc.1⟩, hl.2, hwr⟩

instance : IsWeakFactorizationSystem (trivialCofibrations (Arrow C))
    (fibrations (Arrow C)) := by
  rw [trivialCofibrations_arrow_eq_relative, fibrations_arrow_def]
  apply IsWeakFactorizationSystem.mk'
  intro f g x y φ π hφ hπ
  exact hasLiftingProperty_of_arrowRelative _ _
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

instance : (weakEquivalences (Arrow C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_arrow_def]
  infer_instance

/-- The projective model structure on the category of arrows. -/
instance ModelCategory.arrow : ModelCategory (Arrow C) := ModelCategory.mk' (Arrow C)

lemma weakEquivalence_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    WeakEquivalence φ ↔ WeakEquivalence φ.left ∧ WeakEquivalence φ.right := by
  simp only [weakEquivalence_iff, weakEquivalences_arrow_def]
  exact Iff.rfl

lemma fibration_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    Fibration φ ↔ Fibration φ.left ∧ Fibration φ.right := by
  simp only [fibration_iff, fibrations_arrow_def]
  exact Iff.rfl

/-- A map of arrows is a projective cofibration exactly when its source component and its actual
relative-latching map are cofibrations. -/
lemma cofibration_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    Cofibration φ ↔ Cofibration φ.left ∧ Cofibration (arrowLatchingMap φ) := by
  simp only [cofibration_iff, cofibrations_arrow_eq_relative, arrowRelative_iff]

end Model

end HomotopicalAlgebra.Projective
