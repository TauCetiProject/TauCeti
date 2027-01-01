/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import TauCeti.CategoryTheory.MorphismProperty.Retract
public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Latching maps of arrows

The relative latching map of a morphism `φ : f ⟶ g` of arrows is the map
`f.right ⨿_{f.left} g.left ⟶ g.right` out of the pushout. For a class `I` of morphisms of `C`, the
`I`-latching maps of arrows (`CategoryTheory.MorphismProperty.arrowLatching`) are the morphisms `φ`
such that `φ.left` and the relative latching map of `φ` belong to `I`.

The relative latching map is the Leibniz pushout (`CategoryTheory.Functor.PushoutObjObj`) of the
natural transformation `Arrow.leftToRight` and `φ`, for the evaluation bifunctor
`𝟭 (Arrow C ⥤ C)`.

If `C` has pushouts of the maps in `I`, then a weak factorization system `(I, J)` on `C` induces one
on `Arrow C`, whose left class consists of the `I`-latching maps and whose right class consists of
the levelwise `J`-maps. This is the combinatorial part of the projective model structure on
`Arrow C`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.11.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A relative latching square of a morphism `φ : f ⟶ g` of arrows: a pushout of `f.hom` and
`φ.left` that need not be the chosen one, with its induced map `ι` to `g.right`. -/
abbrev ArrowLatchingData {f g : Arrow C} (φ : f ⟶ g) :=
  (𝟭 (Arrow C ⥤ C)).PushoutObjObj Arrow.leftToRight φ

/-- The relative latching square of `φ : f ⟶ g` given by the chosen pushout of `f.hom` and
`φ.left`. -/
private noncomputable def ArrowLatchingData.ofHasPushout {f g : Arrow C} (φ : f ⟶ g)
    [HasPushout f.hom φ.left] : ArrowLatchingData φ :=
  -- The evaluation bifunctor `𝟭 (Arrow C ⥤ C)` sends `Arrow.leftToRight` and `φ` to `f.hom` and
  -- `φ.left` by definition, so the two pushouts are the same.
  have : HasPushout (((𝟭 (Arrow C ⥤ C)).map Arrow.leftToRight).app f)
    (((𝟭 (Arrow C ⥤ C)).obj Arrow.leftFunc).map φ) :=
    inferInstanceAs (HasPushout f.hom φ.left)
  Functor.PushoutObjObj.ofHasPushout (𝟭 (Arrow C ⥤ C)) Arrow.leftToRight φ

/-- The relative latching map of a morphism `φ : f ⟶ g` of arrows. Its source is the pushout of
`f.hom` and `φ.left`, and its two restrictions are `φ.right` and `g.hom`, in that order. -/
noncomputable def arrowLatchingMap {f g : Arrow C} (φ : f ⟶ g)
    [HasPushout f.hom φ.left] : pushout f.hom φ.left ⟶ g.right :=
  -- The source and target of `ι` are `pushout f.hom φ.left` and `g.right` by definition of
  -- `ArrowLatchingData.ofHasPushout` and of the evaluation bifunctor.
  (ArrowLatchingData.ofHasPushout φ).ι

/-- The relative latching map of `φ` is the map out of the pushout induced by `φ.right` and
`g.hom`. -/
lemma arrowLatchingMap_def {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    arrowLatchingMap φ = pushout.desc φ.right g.hom φ.w.symm := (rfl)

@[simp, reassoc]
lemma inl_arrowLatchingMap {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    pushout.inl f.hom φ.left ≫ arrowLatchingMap φ = φ.right := by
  rw [arrowLatchingMap_def, pushout.inl_desc]

@[simp, reassoc]
lemma inr_arrowLatchingMap {f g : Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    pushout.inr f.hom φ.left ≫ arrowLatchingMap φ = g.hom := by
  rw [arrowLatchingMap_def, pushout.inr_desc]

instance {W X Y Z : C} {a : W ⟶ X} {b : Y ⟶ Z} (l : W ⟶ Y) (r : X ⟶ Z) (w : l ≫ b = a ≫ r)
    [HasPushout a l] : HasPushout (Arrow.mk a).hom (Arrow.homMk l r w : .mk a ⟶ .mk b).left :=
  inferInstanceAs (HasPushout a l)

@[simp, reassoc]
lemma inl_arrowLatchingMap_homMk {W X Y Z : C} {a : W ⟶ X} {b : Y ⟶ Z} (l : W ⟶ Y) (r : X ⟶ Z)
    (w : l ≫ b = a ≫ r) [HasPushout a l] :
    pushout.inl a l ≫ arrowLatchingMap (Arrow.homMk l r w : .mk a ⟶ .mk b) = r :=
  inl_arrowLatchingMap (Arrow.homMk l r w : .mk a ⟶ .mk b)

@[simp, reassoc]
lemma inr_arrowLatchingMap_homMk {W X Y Z : C} {a : W ⟶ X} {b : Y ⟶ Z} (l : W ⟶ Y) (r : X ⟶ Z)
    (w : l ≫ b = a ≫ r) [HasPushout a l] :
    pushout.inr a l ≫ arrowLatchingMap (Arrow.homMk l r w : .mk a ⟶ .mk b) = b :=
  inr_arrowLatchingMap (Arrow.homMk l r w : .mk a ⟶ .mk b)

/-- The map of arrows `S.map f ⟶ T.map f` which a natural transformation `φ : S ⟶ T` induces at a
morphism `f` of the index category: the component at `f` of the image of `φ` under Mathlib's
`Functor.mapArrowFunctor`. -/
abbrev NatTrans.mapArrow {K : Type*} [Category* K] {S T : K ⥤ C} (φ : S ⟶ T) {i j : K}
    (f : i ⟶ j) : Arrow.mk (S.map f) ⟶ Arrow.mk (T.map f) :=
  ((Functor.mapArrowFunctor K C).map φ).app (Arrow.mk f)

instance {K : Type*} [Category* K] {i j : K} (f : i ⟶ j)
    {S T : K ⥤ C} (φ : S ⟶ T) [HasPushout (S.map f) (φ.app i)] :
    HasPushout (Arrow.mk (S.map f)).hom (NatTrans.mapArrow φ f).left :=
  inferInstanceAs (HasPushout (S.map f) (φ.app i))

/-- The pushout square and the two triangles of a relative latching square, in terms of the
components of `φ`. -/
lemma ArrowLatchingData.exists_isPushout {f g : Arrow C} {φ : f ⟶ g}
    (d : ArrowLatchingData φ) :
    ∃ (inl : f.right ⟶ d.pt) (inr : g.left ⟶ d.pt), IsPushout f.hom φ.left inl inr ∧
      inl ≫ d.ι = φ.right ∧ inr ≫ d.ι = g.hom :=
  -- The evaluation bifunctor `𝟭 (Arrow C ⥤ C)` is unfolded by definition.
  ⟨d.inl, d.inr, d.isPushout, d.inl_ι, d.inr_ι⟩

/-- The relative latching square given by a pushout square and two triangles in terms of the
components of `φ`, the converse of `ArrowLatchingData.exists_isPushout`. -/
private def ArrowLatchingData.ofIsPushout {f g : Arrow C} {φ : f ⟶ g} {pt : C}
    {inl : f.right ⟶ pt} {inr : g.left ⟶ pt} (h : IsPushout f.hom φ.left inl inr)
    (ι : pt ⟶ g.right) (h₁ : inl ≫ ι = φ.right) (h₂ : inr ≫ ι = g.hom) : ArrowLatchingData φ where
  -- The evaluation bifunctor `𝟭 (Arrow C ⥤ C)` is unfolded by definition.
  pt := pt
  inl := inl
  inr := inr
  isPushout := h
  ι := ι
  inl_ι := h₁
  inr_ι := h₂

end CategoryTheory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A morphism of arrows satisfies the `I`-latching condition if its source component belongs to
`I` and some relative latching square has its induced map in `I`. When `I` respects isomorphisms,
this holds for every such square, see `arrowLatching_iff_data`. -/
def arrowLatching (I : MorphismProperty C) : MorphismProperty (CategoryTheory.Arrow C) :=
  fun _ _ φ ↦ I φ.left ∧ ∃ d : ArrowLatchingData φ, I d.ι

/-- Membership in `I.arrowLatching`, without choosing a pushout or an isomorphism-respect proof. -/
lemma mem_arrowLatching_iff (I : MorphismProperty C) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    I.arrowLatching φ ↔ I φ.left ∧ ∃ d : ArrowLatchingData φ, I d.ι := Iff.rfl

/-- The latching condition can be tested on any relative latching square. -/
lemma arrowLatching_iff_data (I : MorphismProperty C) [I.RespectsIso]
    {f g : CategoryTheory.Arrow C} {φ : f ⟶ g} (d : ArrowLatchingData φ) :
    I.arrowLatching φ ↔ I φ.left ∧ I d.ι := by
  constructor
  · rintro ⟨hl, d', hd'⟩
    exact ⟨hl, (I.arrow_mk_iso_iff (Functor.PushoutObjObj.ι_iso_of_iso_right
      (f₁ := CategoryTheory.Arrow.mk CategoryTheory.Arrow.leftToRight)
      (f₂ := CategoryTheory.Arrow.mk φ) (f₂' := CategoryTheory.Arrow.mk φ)
      d' d (Iso.refl _))).1 hd'⟩
  · rintro ⟨hl, hd⟩
    exact ⟨hl, d, hd⟩

/-- The latching condition can be tested on any pushout square of `f.hom` and `φ.left` in `C`, with
the map `ι` that it induces to `g.right`. -/
lemma arrowLatching_iff_of_isPushout (I : MorphismProperty C) [I.RespectsIso]
    {f g : CategoryTheory.Arrow C} {φ : f ⟶ g} {pt : C} {inl : f.right ⟶ pt} {inr : g.left ⟶ pt}
    (h : IsPushout f.hom φ.left inl inr) (ι : pt ⟶ g.right) (h₁ : inl ≫ ι = φ.right)
    (h₂ : inr ≫ ι = g.hom) : I.arrowLatching φ ↔ I φ.left ∧ I ι :=
  -- `ι` is the induced map of `ArrowLatchingData.ofIsPushout` by definition.
  arrowLatching_iff_data I (.ofIsPushout h ι h₁ h₂)

/-- The latching condition can be tested on the chosen pushout. -/
lemma arrowLatching_iff (I : MorphismProperty C) [I.RespectsIso]
    {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) [HasPushout f.hom φ.left] :
    I.arrowLatching φ ↔ I φ.left ∧ I (arrowLatchingMap φ) :=
  -- `arrowLatchingMap φ` is the map `ι` of the chosen latching square by definition.
  arrowLatching_iff_data I (ArrowLatchingData.ofHasPushout φ)

/-- For a map of arrows whose source consists of initial objects, the latching condition concerns
only its source component and the target arrow. -/
lemma arrowLatching_iff_of_isInitial (I : MorphismProperty C) [I.RespectsIso]
    {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) (hl : IsInitial f.left) (hr : IsInitial f.right) :
    I.arrowLatching φ ↔ I φ.left ∧ I g.hom := by
  have := hl.hasInitial
  have hf : IsInitial f := IsInitial.ofUniqueHom
    (fun _ ↦ CategoryTheory.Arrow.homMk (hl.to _) (hr.to _) (hl.hom_ext _ _))
    fun _ _ ↦ CategoryTheory.Arrow.hom_ext _ _ (hl.hom_ext _ _) (hr.hom_ext _ _)
  -- The evaluation bifunctor `𝟭 (Arrow C ⥤ C)` sends the source and the target of
  -- `Arrow.leftToRight` to the two projections by definition.
  have : PreservesColimitsOfShape (Discrete PEmpty.{1})
      ((𝟭 (CategoryTheory.Arrow C ⥤ C)).obj CategoryTheory.Arrow.leftFunc) :=
    CategoryTheory.Arrow.preservesColimitsOfShape_leftFunc
  have : PreservesColimitsOfShape (Discrete PEmpty.{1})
      ((𝟭 (CategoryTheory.Arrow C ⥤ C)).obj CategoryTheory.Arrow.rightFunc) :=
    CategoryTheory.Arrow.preservesColimitsOfShape_rightFunc
  -- The map `ι` of this latching square is `g.hom` by definition.
  exact arrowLatching_iff_data I
    (.ofIsInitialRight (𝟭 _) CategoryTheory.Arrow.leftToRight φ hf)

/-- If `I` is stable under cobase change and composition, then both components of an `I`-latching
map of arrows belong to `I`. -/
lemma arrowLatching_le_arrow (I : MorphismProperty C) [I.IsStableUnderCobaseChange]
    [I.IsStableUnderComposition] : I.arrowLatching ≤ I.arrow := by
  rintro f g φ ⟨hl, d, hd⟩
  obtain ⟨inl, inr, hd', h₁, -⟩ := d.exists_isPushout
  refine ⟨hl, ?_⟩
  rw [← h₁]
  exact I.comp_mem _ _ (I.of_isPushout hd' hl) hd

instance (I : MorphismProperty C) [I.HasPushouts] [I.IsStableUnderRetracts] :
    I.arrowLatching.IsStableUnderRetracts where
  of_retract {f g x y} {φ ψ} h hψ := by
    obtain ⟨hl, d, hd⟩ := hψ
    have hleft : I φ.left := I.of_retract (h.map CategoryTheory.Arrow.leftFunc) hl
    have : HasPushout φ.left f.hom := HasPushouts.hasPushout (P := I) _ hleft
    have : HasPushout f.hom φ.left := hasPushout_symmetry _ _
    let d' := ArrowLatchingData.ofHasPushout φ
    let a := CategoryTheory.Arrow.mk (CategoryTheory.Arrow.leftToRight (C := C))
    refine ⟨hleft, d', I.of_retract (g := d.ι)
      { i := Functor.PushoutObjObj.mapArrowRight (f₁ := a) (f₂ := .mk φ) (f₂' := .mk ψ) d' d h.i
        r := Functor.PushoutObjObj.mapArrowRight (f₁ := a) (f₂ := .mk ψ) (f₂' := .mk φ) d d' h.r
        retract := ?_ } hd⟩
    rw [Functor.PushoutObjObj.mapArrowRight_comp, h.retract,
      Functor.PushoutObjObj.mapArrowRight_id]

end CategoryTheory.MorphismProperty

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Extend a prescribed source lift through a relative latching square. -/
lemma ArrowLatchingData.exists_lift {f g x y : Arrow C} {φ : f ⟶ g} {π : x ⟶ y}
    (d : ArrowLatchingData φ) (a : f ⟶ x) (b : g ⟶ y) (sq : CommSq a φ π b)
    (l : g.left ⟶ x.left) (hl₁ : φ.left ≫ l = a.left) (hl₂ : l ≫ π.left = b.left)
    (hlift : HasLiftingProperty d.ι π.right) :
    ∃ r : g.right ⟶ x.right,
      φ.right ≫ r = a.right ∧ g.hom ≫ r = l ≫ x.hom ∧ r ≫ π.right = b.right := by
  obtain ⟨inl, inr, hd, h₁, h₂⟩ := d.exists_isPushout
  let t : d.pt ⟶ x.right := hd.desc a.right (l ≫ x.hom) (by
    rw [← a.w]
    simpa only [Category.assoc] using congrArg (fun q ↦ q ≫ x.hom) hl₁.symm)
  have sqR : CommSq t d.ι π.right b.right := by
    constructor
    apply hd.hom_ext
    · simp only [t, ← Category.assoc, hd.inl_desc, h₁]
      simpa only [Arrow.comp_right] using congrArg (fun k ↦ k.right) sq.w
    · simp only [t, ← Category.assoc, hd.inr_desc, h₂]
      rw [Category.assoc, ← π.w, ← Category.assoc, hl₂, b.w]
  refine ⟨sqR.lift, ?_, ?_, sqR.fac_right⟩
  · simp only [← h₁, Category.assoc, sqR.fac_left, t, hd.inl_desc]
  · simp only [← h₂, Category.assoc, sqR.fac_left, t, hd.inr_desc]

end CategoryTheory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- If maps in `I` lift against maps in `J`, then `I`-latching maps of arrows lift against
levelwise `J`-maps. -/
lemma hasLiftingProperty_of_arrowLatching (I J : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → J p → HasLiftingProperty i p)
    {f g x y : CategoryTheory.Arrow C} (φ : f ⟶ g) (π : x ⟶ y)
    (hφ : I.arrowLatching φ) (hπ : J.arrow π) : HasLiftingProperty φ π := by
  rcases hφ with ⟨hφl, d, hd⟩
  rcases hπ with ⟨hπl, hπr⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sqL : CommSq a.left φ.left π.left b.left := ⟨congrArg (fun k ↦ k.left) sq.w⟩
  have : HasLiftingProperty φ.left π.left := hlift _ _ hφl hπl
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := d.exists_lift a b sq sqL.lift sqL.fac_left sqL.fac_right
    (hlift _ _ hd hπr)
  exact CommSq.HasLift.mk'
    { l := CategoryTheory.Arrow.homMk sqL.lift r hr₂.symm
      fac_left := by
        apply CategoryTheory.Arrow.hom_ext
        · exact sqL.fac_left
        · exact hr₁
      fac_right := by
        apply CategoryTheory.Arrow.hom_ext
        · exact sqL.fac_right
        · exact hr₃ }

/-- A factorization of the source component of a map of arrows `φ` extends to a factorization of `φ`
into an `I`-latching map followed by a levelwise `J`-map: factor the induced map out of the
pushout. -/
@[expose]
noncomputable def arrowFactorizationOfLeft (I J : MorphismProperty C) [HasFactorization I J]
    {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) (hf : MapFactorizationData I J φ.left)
    [HasPushout f.hom hf.i] :
    MapFactorizationData I.arrowLatching J.arrow φ :=
  have w : f.hom ≫ φ.right = hf.i ≫ hf.p ≫ g.hom := by rw [← Category.assoc, hf.fac, φ.w]
  let hk := factorizationData I J (pushout.desc φ.right (hf.p ≫ g.hom) w)
  { Z := CategoryTheory.Arrow.mk (pushout.inr f.hom hf.i ≫ hk.i)
    i := CategoryTheory.Arrow.homMk hf.i (pushout.inl f.hom hf.i ≫ hk.i) (by
      dsimp
      rw [← Category.assoc, ← Category.assoc, pushout.condition])
    p := CategoryTheory.Arrow.homMk hf.p hk.p (by
      dsimp
      rw [Category.assoc, hk.fac, pushout.inr_desc])
    fac := by
      apply CategoryTheory.Arrow.hom_ext
      · exact hf.fac
      · dsimp
        rw [Category.assoc, hk.fac, pushout.inl_desc]
    hi := by
      -- The two triangles are the definition of the components of `i` and of `Z`.
      exact ⟨hf.hi, .ofIsPushout (.of_hasPushout f.hom hf.i) hk.i rfl rfl, hk.hi⟩
    hp := ⟨hf.hp, hk.hp⟩ }

instance (I J : MorphismProperty C) [I.HasPushouts] [HasFactorization I J] :
    HasFactorization I.arrowLatching J.arrow where
  nonempty_mapFactorizationData {f g} φ := by
    let hf := factorizationData I J φ.left
    have : HasPushout hf.i f.hom := HasPushouts.hasPushout (P := I) _ hf.hi
    have : HasPushout f.hom hf.i := hasPushout_symmetry _ _
    exact ⟨arrowFactorizationOfLeft I J φ hf⟩

/-- If `C` has pushouts of the maps in `I`, a weak factorization system `(I, J)` on `C` induces one
on `Arrow C`, whose left class consists of the `I`-latching maps and whose right class consists of
the levelwise `J`-maps. -/
instance (I J : MorphismProperty C) [I.HasPushouts] [IsWeakFactorizationSystem I J] :
    IsWeakFactorizationSystem I.arrowLatching J.arrow := by
  have := isStableUnderRetracts_left_of_wfs I J
  have := isStableUnderRetracts_right_of_wfs J I
  exact .mk' _ _ fun φ π hφ hπ ↦ hasLiftingProperty_of_arrowLatching I J
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) φ π hφ hπ

end CategoryTheory.MorphismProperty
