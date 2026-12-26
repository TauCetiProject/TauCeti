/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Comma
public import TauCeti.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# The projective model structure on arrows

This file constructs the projective model structure on `Arrow C`. Weak equivalences and fibrations
are levelwise. A cofibration is characterized by its source component and its relative latching
map, and an object is cofibrant exactly when its source is cofibrant and its map is a cofibration.

The instances are scoped in `HomotopicalAlgebra.Projective`, since `Arrow C` carries other model
structures as well; use `open scoped HomotopicalAlgebra.Projective` to activate them.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.11.
-/

public section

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
lemma inl_arrowLatchingMap {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    pushout.inl f.hom φ.left ≫ arrowLatchingMap φ = φ.right := by
  simp [arrowLatchingMap]

@[simp, reassoc]
lemma inr_arrowLatchingMap {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    pushout.inr f.hom φ.left ≫ arrowLatchingMap φ = g.hom := by
  simp [arrowLatchingMap]

/-- The map of arrows induced by a natural transformation along an index morphism `f : i ⟶ j`. -/
abbrev legArrow {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) : Arrow.mk (S.map f) ⟶ Arrow.mk (T.map f) :=
  Arrow.homMk (φ.app i) (φ.app j) (φ.naturality f).symm

instance {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) [HasPushout (S.map f) (φ.app i)] :
    HasPushout (Arrow.mk (S.map f)).hom (legArrow f φ).left :=
  inferInstanceAs (HasPushout (S.map f) (φ.app i))

@[simp, reassoc]
lemma inl_arrowLatchingMap_legArrow {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) [HasPushout (S.map f) (φ.app i)] :
    pushout.inl (S.map f) (φ.app i) ≫ arrowLatchingMap (legArrow f φ) = φ.app j :=
  inl_arrowLatchingMap (legArrow f φ)

@[simp, reassoc]
lemma inr_arrowLatchingMap_legArrow {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) [HasPushout (S.map f) (φ.app i)] :
    pushout.inr (S.map f) (φ.app i) ≫ arrowLatchingMap (legArrow f φ) = T.map f :=
  inr_arrowLatchingMap (legArrow f φ)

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
noncomputable def ArrowLatchingData.ofHasPushout {f g : Arrow C} (φ : f ⟶ g)
    [HasPushout f.hom φ.left] : ArrowLatchingData φ where
  P := pushout f.hom φ.left
  inl := pushout.inl f.hom φ.left
  inr := pushout.inr f.hom φ.left
  isPushout := .of_hasPushout _ _
  corner := arrowLatchingMap φ
  inl_corner := by simp
  inr_corner := by simp

/-- If the source of a map of arrows `φ : f ⟶ g` consists of initial objects, then `g.left`
completes the relative latching square and the corner is `g.hom`. -/
def ArrowLatchingData.ofIsInitial {f g : Arrow C} (φ : f ⟶ g) (hl : IsInitial f.left)
    (hr : IsInitial f.right) : ArrowLatchingData φ where
  P := g.left
  inl := hr.to g.left
  inr := 𝟙 _
  isPushout := by
    have : IsIso f.hom := isIso_of_isInitial hl hr _
    exact IsPushout.of_horiz_isIso ⟨hl.hom_ext _ _⟩
  corner := g.hom
  inl_corner := hr.hom_ext _ _
  inr_corner := Category.id_comp _

/-- Membership in a morphism property at the corner is independent of the pushout presentation. -/
lemma ArrowLatchingData.corner_mem_iff {f g : Arrow C} {φ : f ⟶ g}
    (d d' : ArrowLatchingData φ) (I : MorphismProperty C) [I.RespectsIso] :
    I d.corner ↔ I d'.corner := by
  have eq : d.corner = (d.isPushout.isoIsPushout _ _ d'.isPushout).hom ≫ d'.corner := by
    apply d.isPushout.hom_ext
    · rw [← Category.assoc, d.isPushout.inl_isoIsPushout_hom, d'.inl_corner, d.inl_corner]
    · rw [← Category.assoc, d.isPushout.inr_isoIsPushout_hom, d'.inr_corner, d.inr_corner]
  rw [eq]
  exact I.cancel_left_of_respectsIso _ _

/-- Map relative latching objects along a morphism in `Arrow (Arrow C)`. -/
noncomputable def arrowLatchingObjMap {Φ Ψ : Arrow (Arrow C)} (τ : Φ ⟶ Ψ)
    [HasPushout Φ.left.hom Φ.hom.left] [HasPushout Ψ.left.hom Ψ.hom.left] :
    pushout Φ.left.hom Φ.hom.left ⟶ pushout Ψ.left.hom Ψ.hom.left :=
  pushout.map Φ.left.hom Φ.hom.left Ψ.left.hom Ψ.hom.left
    τ.left.right τ.right.left τ.left.left τ.left.w (congrArg (fun k ↦ k.left) τ.w)

@[simp, reassoc]
lemma inl_arrowLatchingObjMap {Φ Ψ : Arrow (Arrow C)} (τ : Φ ⟶ Ψ)
    [HasPushout Φ.left.hom Φ.hom.left] [HasPushout Ψ.left.hom Ψ.hom.left] :
    pushout.inl Φ.left.hom Φ.hom.left ≫ arrowLatchingObjMap τ =
      τ.left.right ≫ pushout.inl Ψ.left.hom Ψ.hom.left := by
  simp [arrowLatchingObjMap]

@[simp, reassoc]
lemma inr_arrowLatchingObjMap {Φ Ψ : Arrow (Arrow C)} (τ : Φ ⟶ Ψ)
    [HasPushout Φ.left.hom Φ.hom.left] [HasPushout Ψ.left.hom Ψ.hom.left] :
    pushout.inr Φ.left.hom Φ.hom.left ≫ arrowLatchingObjMap τ =
      τ.right.left ≫ pushout.inr Ψ.left.hom Ψ.hom.left := by
  simp [arrowLatchingObjMap]

/-- Relative latching maps are functorial in morphisms of arrows. -/
@[expose, simps]
noncomputable def arrowLatchingFunctor [HasPushouts C] : Arrow (Arrow C) ⥤ Arrow C where
  obj Φ := Arrow.mk (arrowLatchingMap Φ.hom)
  map {Φ Ψ} τ := Arrow.homMk (arrowLatchingObjMap τ) τ.right.right (by
    -- This is precisely the commutativity condition for the two `Arrow.homMk` constructions.
    change arrowLatchingObjMap τ ≫ arrowLatchingMap Ψ.hom =
      arrowLatchingMap Φ.hom ≫ τ.right.right
    apply pushout.hom_ext
    · rw [inl_arrowLatchingObjMap_assoc, inl_arrowLatchingMap,
        inl_arrowLatchingMap_assoc]
      exact congrArg (fun k ↦ k.right) τ.w
    · rw [inr_arrowLatchingObjMap_assoc, inr_arrowLatchingMap,
        inr_arrowLatchingMap_assoc]
      exact τ.right.w)
  map_id Φ := by
    apply Arrow.hom_ext
    · simp [arrowLatchingObjMap]
    · rfl
  map_comp τ υ := by
    apply Arrow.hom_ext
    · simpa [arrowLatchingObjMap] using
        (pushout.map_comp υ.left.right τ.left.right υ.right.left τ.right.left
          υ.left.left τ.left.left υ.left.w (congrArg (fun k ↦ k.left) υ.w)
          τ.left.w (congrArg (fun k ↦ k.left) τ.w)).symm
    · rfl

end HomotopicalAlgebra.Projective

namespace CategoryTheory.MorphismProperty

open HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- A morphism of arrows satisfies the `I`-latching condition if its source component belongs to
`I` and some relative latching presentation has its corner in `I`. When `I` respects isomorphisms,
this holds for every presentation, see `arrowLatching_iff_data`. -/
def arrowLatching (I : MorphismProperty C) : MorphismProperty (Arrow C) :=
  fun _ _ φ ↦ I φ.left ∧ ∃ d : ArrowLatchingData φ, I d.corner

/-- Membership in `I.arrowLatching`, without choosing a pushout or an isomorphism-respect proof. -/
lemma mem_arrowLatching_iff (I : MorphismProperty C) {f g : Arrow C} (φ : f ⟶ g) :
    I.arrowLatching φ ↔ I φ.left ∧ ∃ d : ArrowLatchingData φ, I d.corner := Iff.rfl

/-- The latching condition can be tested on any relative latching presentation. -/
lemma arrowLatching_iff_data (I : MorphismProperty C) [I.RespectsIso]
    {f g : Arrow C} {φ : f ⟶ g} (d : ArrowLatchingData φ) :
    I.arrowLatching φ ↔ I φ.left ∧ I d.corner := by
  constructor
  · rintro ⟨hl, d', hd'⟩
    exact ⟨hl, (d'.corner_mem_iff d I).1 hd'⟩
  · rintro ⟨hl, hd⟩
    exact ⟨hl, d, hd⟩

/-- The latching condition can be tested on the chosen pushout. -/
lemma arrowLatching_iff (I : MorphismProperty C) [I.RespectsIso]
    {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    I.arrowLatching φ ↔ I φ.left ∧ I (arrowLatchingMap φ) :=
  arrowLatching_iff_data I (ArrowLatchingData.ofHasPushout φ)

/-- For a map of arrows whose source consists of initial objects, the latching condition concerns
only its source component and the target arrow. -/
lemma arrowLatching_iff_of_isInitial (I : MorphismProperty C) [I.RespectsIso] {f g : Arrow C}
    (φ : f ⟶ g) (hl : IsInitial f.left) (hr : IsInitial f.right) :
    I.arrowLatching φ ↔ I φ.left ∧ I g.hom :=
  -- The corner of `ArrowLatchingData.ofIsInitial φ hl hr` is `g.hom` by definition.
  arrowLatching_iff_data I (ArrowLatchingData.ofIsInitial φ hl hr)

/-- If `I` is stable under cobase change and composition, then both components of an `I`-latching
map of arrows belong to `I`. -/
lemma arrowLatching_le_arrow (I : MorphismProperty C) [I.IsStableUnderCobaseChange]
    [I.IsStableUnderComposition] : I.arrowLatching ≤ I.arrow := by
  rintro f g φ ⟨hl, d, hd⟩
  refine ⟨hl, ?_⟩
  rw [← d.inl_corner]
  exact I.comp_mem _ _ (I.of_isPushout d.isPushout hl) hd

instance (I : MorphismProperty C) [HasPushouts C] [I.IsStableUnderRetracts] :
    I.arrowLatching.IsStableUnderRetracts where
  of_retract {f g x y} {φ ψ} h hψ := by
    rw [arrowLatching_iff] at hψ ⊢
    have hleft : I φ.left := I.of_retract (h.map Arrow.leftFunc) hψ.1
    have hlat : I (arrowLatchingMap φ) := by
      apply I.of_retract (g := arrowLatchingMap ψ) _ hψ.2
      exact Retract.map h arrowLatchingFunctor
    exact ⟨hleft, hlat⟩

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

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

end HomotopicalAlgebra.Projective

namespace CategoryTheory.MorphismProperty

open HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- If maps in `I` lift against maps in `J`, then `I`-latching maps of arrows lift against
levelwise `J`-maps. -/
lemma hasLiftingProperty_of_arrowLatching (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {f g x y : Arrow C} (φ : f ⟶ g) (π : x ⟶ y)
    (hφ : I.arrowLatching φ) (hπ : J.arrow π) : HasLiftingProperty φ π := by
  rcases hφ with ⟨hφl, d, hd⟩
  rcases hπ with ⟨hπl, hπr⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sqL : CommSq a.left φ.left π.left b.left := ⟨congrArg (fun k ↦ k.left) sq.w⟩
  have : HasLiftingProperty φ.left π.left := hlift _ _ hφl hπl
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := d.exists_lift a b sq sqL.lift sqL.fac_left sqL.fac_right
    (hlift _ _ hd hπr)
  exact CommSq.HasLift.mk'
    { l := Arrow.homMk sqL.lift r hr₂.symm
      fac_left := by
        apply Arrow.hom_ext
        · exact sqL.fac_left
        · exact hr₁
      fac_right := by
        apply Arrow.hom_ext
        · exact sqL.fac_right
        · exact hr₃ }

/-- A factorization of the source component of a map of arrows `φ` extends to a factorization of `φ`
into an `I`-latching map followed by a levelwise `J`-map: factor the induced map out of the
pushout. -/
@[expose]
noncomputable def arrowFactorizationOfLeft (I J : MorphismProperty C) [HasPushouts C]
    [HasFactorization I J] {f g : Arrow C} (φ : f ⟶ g) (hf : MapFactorizationData I J φ.left) :
    MapFactorizationData I.arrowLatching J.arrow φ :=
  have w : f.hom ≫ φ.right = hf.i ≫ hf.p ≫ g.hom := by rw [← Category.assoc, hf.fac, φ.w]
  let hk := factorizationData I J (pushout.desc φ.right (hf.p ≫ g.hom) w)
  { Z := Arrow.mk (pushout.inr f.hom hf.i ≫ hk.i)
    i := Arrow.homMk hf.i (pushout.inl f.hom hf.i ≫ hk.i) (by
      dsimp
      rw [← Category.assoc, ← Category.assoc, pushout.condition])
    p := Arrow.homMk hf.p hk.p (by
      dsimp
      rw [Category.assoc, hk.fac, pushout.inr_desc])
    fac := by
      apply Arrow.hom_ext
      · exact hf.fac
      · dsimp
        rw [Category.assoc, hk.fac, pushout.inl_desc]
    hi := by
      exact ⟨hf.hi,
        { P := pushout f.hom hf.i
          inl := pushout.inl f.hom hf.i
          inr := pushout.inr f.hom hf.i
          isPushout := .of_hasPushout _ _
          corner := hk.i
          inl_corner := rfl
          inr_corner := rfl }, hk.hi⟩
    hp := ⟨hf.hp, hk.hp⟩ }

instance (I J : MorphismProperty C) [HasPushouts C] [HasFactorization I J] :
    HasFactorization I.arrowLatching J.arrow where
  nonempty_mapFactorizationData φ :=
    ⟨arrowFactorizationOfLeft I J φ (factorizationData I J φ.left)⟩

/-- A weak factorization system `(I, J)` on `C` induces one on `Arrow C`, whose left class consists
of the `I`-latching maps and whose right class consists of the levelwise `J`-maps. -/
instance (I J : MorphismProperty C) [HasPushouts C] [IsWeakFactorizationSystem I J] :
    IsWeakFactorizationSystem I.arrowLatching J.arrow := by
  have : I.IsStableUnderRetracts := by rw [← llp_eq_of_wfs I J]; infer_instance
  have : J.IsStableUnderRetracts := by rw [← rlp_eq_of_wfs I J]; infer_instance
  exact .mk' _ _ fun φ π hφ hπ ↦ hasLiftingProperty_of_arrowLatching I J
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- Weak equivalences of arrows are defined levelwise. -/
scoped instance categoryWithWeakEquivalencesArrow : CategoryWithWeakEquivalences (Arrow C) where
  weakEquivalences := (weakEquivalences C).arrow

lemma weakEquivalences_arrow_def :
    weakEquivalences (Arrow C) = (weakEquivalences C).arrow := rfl

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (Arrow C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_arrow_def]
  infer_instance

/-- A map of arrows is a weak equivalence exactly when both components are weak equivalences. -/
@[simp]
lemma weakEquivalence_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    WeakEquivalence φ ↔ WeakEquivalence φ.left ∧ WeakEquivalence φ.right := by
  simp only [weakEquivalence_iff, weakEquivalences_arrow_def]
  exact Iff.rfl

end WeakEquivalences

section Fibrations

variable [CategoryWithFibrations C]

/-- Fibrations of arrows are defined levelwise. -/
scoped instance categoryWithFibrationsArrow : CategoryWithFibrations (Arrow C) where
  fibrations := (fibrations C).arrow

lemma fibrations_arrow_def : fibrations (Arrow C) = (fibrations C).arrow := rfl

/-- A map of arrows is a fibration exactly when both components are fibrations. -/
@[simp]
lemma fibration_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    Fibration φ ↔ Fibration φ.left ∧ Fibration φ.right := by
  simp only [fibration_iff, fibrations_arrow_def]
  exact Iff.rfl

end Fibrations

section TrivialFibrations

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Projective cofibrations are initially defined by their left lifting property against levelwise
trivial fibrations; `cofibration_arrow_iff` gives their latching characterization. -/
scoped instance categoryWithCofibrationsArrow : CategoryWithCofibrations (Arrow C) where
  cofibrations := ((trivialFibrations C).arrow).llp

lemma cofibrations_arrow_def :
    cofibrations (Arrow C) = ((trivialFibrations C).arrow).llp := rfl

/-- A map of arrows is a trivial fibration exactly when both components are trivial fibrations. -/
lemma trivialFibrations_arrow_eq :
    trivialFibrations (Arrow C) = (trivialFibrations C).arrow := by
  ext X Y φ
  constructor
  · rintro ⟨⟨hfX, hfY⟩, hwX, hwY⟩
    exact ⟨⟨hfX, hwX⟩, hfY, hwY⟩
  · rintro ⟨⟨hfX, hwX⟩, hfY, hwY⟩
    exact ⟨⟨hfX, hfY⟩, hwX, hwY⟩

end TrivialFibrations

section Model

variable [ModelCategory C]

/-- Projective cofibrations of arrows are the maps satisfying the cofibration latching condition. -/
lemma cofibrations_arrow_eq_arrowLatching :
    cofibrations (Arrow C) = (cofibrations C).arrowLatching := by
  rw [cofibrations_arrow_def]
  exact llp_eq_of_wfs _ _

instance : IsWeakFactorizationSystem (cofibrations (Arrow C))
    (trivialFibrations (Arrow C)) := by
  rw [cofibrations_arrow_eq_arrowLatching, trivialFibrations_arrow_eq]
  infer_instance

/-- A map of arrows is a projective trivial cofibration exactly when its source component and
relative latching map are trivial cofibrations. -/
lemma trivialCofibrations_arrow_eq_arrowLatching :
    trivialCofibrations (Arrow C) = (trivialCofibrations C).arrowLatching := by
  ext f g φ
  rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff,
    cofibrations_arrow_eq_arrowLatching, weakEquivalences_arrow_def,
    arrowLatching_iff, arrowLatching_iff]
  constructor
  · rintro ⟨⟨hcl, hcc⟩, hwl, hwr⟩
    have hinl : trivialCofibrations C (pushout.inl f.hom φ.left) :=
      MorphismProperty.of_isPushout (.of_hasPushout f.hom φ.left) ⟨hcl, hwl⟩
    have hcomp : weakEquivalences C (pushout.inl f.hom φ.left ≫ arrowLatchingMap φ) := by
      rw [inl_arrowLatchingMap]
      exact hwr
    exact ⟨⟨hcl, hwl⟩, hcc, (weakEquivalences C).of_precomp _ _ hinl.2 hcomp⟩
  · rintro ⟨hl, hc⟩
    have h := (trivialCofibrations C).arrowLatching_le_arrow φ ((arrowLatching_iff _ φ).2 ⟨hl, hc⟩)
    exact ⟨⟨hl.1, hc.1⟩, hl.2, h.2.2⟩

instance : IsWeakFactorizationSystem (trivialCofibrations (Arrow C))
    (fibrations (Arrow C)) := by
  rw [trivialCofibrations_arrow_eq_arrowLatching, fibrations_arrow_def]
  infer_instance

/-- The projective model structure on the category of arrows. -/
scoped instance modelCategoryArrow : ModelCategory (Arrow C) := ModelCategory.mk' (Arrow C)

/-- A map of arrows is a projective cofibration exactly when its source component and its actual
relative-latching map are cofibrations. -/
@[simp]
lemma cofibration_arrow_iff {f g : Arrow C} (φ : f ⟶ g) :
    Cofibration φ ↔ Cofibration φ.left ∧ Cofibration (arrowLatchingMap φ) := by
  simp only [cofibration_iff, cofibrations_arrow_eq_arrowLatching, arrowLatching_iff]

/-- The target component of a projective cofibration of arrows is a cofibration. -/
lemma cofibration_arrow_right {f g : Arrow C} (φ : f ⟶ g) (hφ : Cofibration φ) :
    Cofibration φ.right := by
  rw [cofibration_iff, cofibrations_arrow_eq_arrowLatching] at hφ
  exact (cofibration_iff _).2 ((cofibrations C).arrowLatching_le_arrow φ hφ).2

/-- An arrow is projectively cofibrant exactly when its source is cofibrant and its map is a
cofibration. -/
@[simp high]
lemma isCofibrant_arrow_iff (f : Arrow C) :
    IsCofibrant f ↔ IsCofibrant f.left ∧ Cofibration f.hom := by
  have h0 : IsInitial (⊥_ (Arrow C)).left := initialIsInitial.isInitialObj Arrow.leftFunc _
  have h1 : IsInitial (⊥_ (Arrow C)).right := initialIsInitial.isInitialObj Arrow.rightFunc _
  rw [isCofibrant_iff, cofibration_iff, cofibrations_arrow_eq_arrowLatching,
    arrowLatching_iff_of_isInitial _ _ h0 h1]
  constructor
  · rintro ⟨hleft, hhom⟩
    exact ⟨(isCofibrant_iff_of_isInitial ((initial.to f).left) h0).2
      ((cofibration_iff _).2 hleft), (cofibration_iff _).2 hhom⟩
  · rintro ⟨hleft, hhom⟩
    exact ⟨(cofibration_iff _).1
      ((isCofibrant_iff_of_isInitial ((initial.to f).left) h0).1 hleft),
      (cofibration_iff _).1 hhom⟩

end Model

end HomotopicalAlgebra.Projective
