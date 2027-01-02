/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Latching.Arrow
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Latching maps of spans

For a class `I` of morphisms of `C`, the `I`-latching maps of spans
(`CategoryTheory.MorphismProperty.spanLatching`) are the maps of spans whose component at the vertex
belongs to `I` and whose restrictions to both legs are `I`-latching maps of arrows.

If `C` has pushouts of the maps in `I`, then a weak factorization system `(I, J)` on `C` induces one
on `WalkingSpan ⥤ C`, whose left class consists of the `I`-latching maps and whose right class
consists of the levelwise `J`-maps. This is the combinatorial part of the projective model structure
on spans.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.12.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The map of arrows from the left leg of `S` to the left leg of `T` induced by `φ : S ⟶ T`. -/
abbrev spanLeftArrow {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :=
  NatTrans.mapArrow φ WalkingSpan.Hom.fst

/-- The map of arrows from the right leg of `S` to the right leg of `T` induced by
`φ : S ⟶ T`. -/
abbrev spanRightArrow {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :=
  NatTrans.mapArrow φ WalkingSpan.Hom.snd

end CategoryTheory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Maps of spans satisfying the `I`-latching condition at the vertex and along both legs. -/
def spanLatching (I : MorphismProperty C) : MorphismProperty (WalkingSpan ⥤ C) :=
  fun _ _ φ ↦ I (φ.app WalkingSpan.zero) ∧
    I.arrowLatching (spanLeftArrow φ) ∧ I.arrowLatching (spanRightArrow φ)

/-- Membership in `I.spanLatching`, without pushout or isomorphism-respect assumptions. -/
lemma mem_spanLatching_iff (I : MorphismProperty C) {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    I.spanLatching φ ↔ I (φ.app WalkingSpan.zero) ∧
      I.arrowLatching (spanLeftArrow φ) ∧ I.arrowLatching (spanRightArrow φ) := Iff.rfl

/-- If the pushouts of the component at the vertex along the two legs exist, the span latching
condition can be tested on the chosen ones. -/
lemma spanLatching_iff (I : MorphismProperty C) [I.RespectsIso] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    [HasPushout (S.map WalkingSpan.Hom.fst) (φ.app WalkingSpan.zero)]
    [HasPushout (S.map WalkingSpan.Hom.snd) (φ.app WalkingSpan.zero)] :
    I.spanLatching φ ↔ I (φ.app WalkingSpan.zero) ∧
      I (arrowRelativeLatchingMap (spanLeftArrow φ)) ∧
      I (arrowRelativeLatchingMap (spanRightArrow φ)) := by
  constructor
  · rintro ⟨h0, hL, hR⟩
    rw [arrowLatching_iff] at hL hR
    exact ⟨h0, hL.2, hR.2⟩
  · rintro ⟨h0, hL, hR⟩
    exact ⟨h0, (arrowLatching_iff _ _).2 ⟨h0, hL⟩,
      (arrowLatching_iff _ _).2 ⟨h0, hR⟩⟩

/-- Produce the component at `j` of a lift from a prescribed component at `i`. -/
private lemma exists_lift_of_hom (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T X Y : K ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (d : ArrowLatchingData (NatTrans.mapArrow φ f)) (hd : I d.ι)
    (hπ : J.functorCategory K π) {a : S ⟶ X} {b : T ⟶ Y}
    (sq : CommSq a φ π b) (l : T.obj i ⟶ X.obj i)
    (hl : φ.app i ≫ l = a.app i) (hp : l ≫ π.app i = b.app i) :
    ∃ lj : T.obj j ⟶ X.obj j, φ.app j ≫ lj = a.app j ∧
      T.map f ≫ lj = l ≫ X.map f ∧ lj ≫ π.app j = b.app j := by
  -- By definition `F` sends `φ` to `NatTrans.mapArrow φ f`, with components `φ.app i`, `φ.app j`.
  let F := Functor.mapArrowFunctor K C ⋙ (evaluation _ _).obj (CategoryTheory.Arrow.mk f)
  exact d.exists_lift (F.map a) (F.map b) (F.map_commSq sq) l hl hp (hlift _ _ hd (hπ j))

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
  obtain ⟨lL, hfacL, hcommL, hpL⟩ := exists_lift_of_hom I J hlift WalkingSpan.Hom.fst
    φ π dL hdL hπ sq sq0.lift sq0.fac_left sq0.fac_right
  obtain ⟨lR, hfacR, hcommR, hpR⟩ := exists_lift_of_hom I J hlift WalkingSpan.Hom.snd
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

/-- If `I` is stable under cobase change and composition, then all components of an `I`-latching map
of spans belong to `I`. -/
lemma spanLatching_le_functorCategory (I : MorphismProperty C) [I.IsStableUnderCobaseChange]
    [I.IsStableUnderComposition] : I.spanLatching ≤ I.functorCategory WalkingSpan := by
  rintro S T φ ⟨h0, hL, hR⟩ (_ | _ | _)
  exacts [h0, (I.arrowLatching_le_arrow _ hL).2, (I.arrowLatching_le_arrow _ hR).2]

/-- The projective factorization of a map of spans: factor the component at the vertex, and extend
this factorization along each leg. -/
private noncomputable def spanFactorization (I J : MorphismProperty C) [I.HasPushouts]
    [HasFactorization I J] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) :
    MapFactorizationData I.spanLatching (J.functorCategory WalkingSpan) φ :=
  let hf := factorizationData I J (φ.app WalkingSpan.zero)
  have h {j : WalkingSpan} (f : WalkingSpan.zero ⟶ j) :
      HasPushout (CategoryTheory.Arrow.mk (S.map f)).hom hf.i :=
    have : HasPushout hf.i (S.map f) := HasPushouts.hasPushout (P := I) _ hf.hi
    hasPushout_symmetry hf.i (S.map f)
  have := h WalkingSpan.Hom.fst
  have := h WalkingSpan.Hom.snd
  let dL := arrowFactorizationOfLeft I J (spanLeftArrow φ) hf
  let dR := arrowFactorizationOfLeft I J (spanRightArrow φ) hf
  { Z := span dL.Z.hom dR.Z.hom
    i := spanHomMk hf.i dL.i.right dR.i.right dL.i.w.symm dR.i.w.symm
    p := spanHomMk hf.p dL.p.right dR.p.right dL.p.w.symm dR.p.w.symm
    -- The components of `i ≫ p` are by definition the composites of the components.
    fac := by
      apply NatTrans.ext
      funext j
      rcases j with (_ | _ | _)
      · exact hf.fac
      · exact congrArg (fun k ↦ k.right) dL.fac
      · exact congrArg (fun k ↦ k.right) dR.fac
    -- The restrictions of the first map to the two legs are the maps `dL.i` and `dR.i`.
    hi := ⟨hf.hi, dL.hi, dR.hi⟩
    hp := by rintro (_ | _ | _); exacts [hf.hp, dL.hp.2, dR.hp.2] }

instance (I J : MorphismProperty C) [I.HasPushouts] [HasFactorization I J] :
    HasFactorization I.spanLatching (J.functorCategory WalkingSpan) where
  nonempty_mapFactorizationData φ := ⟨spanFactorization I J φ⟩

instance (I : MorphismProperty C) [I.HasPushouts] [I.IsStableUnderRetracts] :
    I.spanLatching.IsStableUnderRetracts where
  of_retract h hψ := by
    refine ⟨I.of_retract (h.map ((evaluation WalkingSpan C).obj WalkingSpan.zero)) hψ.1,
      (I.arrowLatching).of_retract ?_ hψ.2.1, (I.arrowLatching).of_retract ?_ hψ.2.2⟩
    -- Evaluating at a leg `f` sends a map `φ` of spans to `NatTrans.mapArrow φ f` by definition.
    · exact Retract.map h (Functor.mapArrowFunctor WalkingSpan C ⋙
        (evaluation _ _).obj (CategoryTheory.Arrow.mk WalkingSpan.Hom.fst)).mapArrow
    · exact Retract.map h (Functor.mapArrowFunctor WalkingSpan C ⋙
        (evaluation _ _).obj (CategoryTheory.Arrow.mk WalkingSpan.Hom.snd)).mapArrow

/-- If `C` has pushouts of the maps in `I`, a weak factorization system `(I, J)` on `C` induces one
on spans in `C`, whose left class consists of the `I`-latching maps and whose right class consists
of the levelwise `J`-maps. -/
instance (I J : MorphismProperty C) [I.HasPushouts] [IsWeakFactorizationSystem I J] :
    IsWeakFactorizationSystem I.spanLatching (J.functorCategory WalkingSpan) := by
  have := isStableUnderRetracts_left_of_wfs I J
  have := isStableUnderRetracts_right_of_wfs J I
  exact .mk' _ _ fun φ π hφ hπ ↦ hasLiftingProperty_of_spanLatching I J
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

end CategoryTheory.MorphismProperty
