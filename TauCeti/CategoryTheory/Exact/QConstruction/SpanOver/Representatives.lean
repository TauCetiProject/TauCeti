/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.SpanOver.Basic
public import TauCeti.CategoryTheory.Localization.Representatives
import TauCeti.CategoryTheory.Category.Cat.Colimit

/-!
# The isomorphic comma model as a union over representatives

Let `F : C ⥤ D` be an exact functor between exact categories, `W` the class of the morphisms of `C`
which `F` inverts, and `V` an object of `D`. The *isomorphic comma model* of `V` is the full
subcategory of the comma category `StructuredArrow V (map hF)` on the objects `X` of `Q(C)` with a
Q-morphism `V ⟶ F X` which is an isomorphism.

An isomorphism `e : F N ≅ V` makes `N` a representative of `V`, and gives a functor from the
category `SpanOver E W N` of the morphisms `X ⟶ N` in `W` to the isomorphic comma model: it sends
`h : X ⟶ N` to the isomorphism `F X ≅ F N ≅ V`. We show that the isomorphic comma model is the
colimit of the categories `SpanOver E W N` along these functors, over the category of the
representatives of `V`. This colimit is filtered if `F` is a localization with a calculus of left
fractions, by `CategoryTheory.Functor.Representatives.isFiltered`.

In the proof of Quillen's localization theorem, `F` is the quotient functor of an abelian category
by a Serre class, and `SpanOver E W N` is the category which Quillen and Weibel call `E_N`.

## The proof

An isomorphism `F X ≅ V` makes `X` itself a representative, and a Q-morphism `X ↞ M ↣ Y` between two
such objects is a span of representatives. Since `F` preserves the pushout of an inflation, the
pushout of this span is a representative `R` of `V`. So the Q-morphism lies over `R`, and whenever
it lies over a representative, this is induced by a morphism from `R`. Two composable Q-morphisms
lie over a common representative, which is again a pushout. These lifts determine the colimit, by
`CategoryTheory.Cat.nonempty_isColimit_of_exists_lift`.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.SpanOver.toIsoUnder`: the functor from `SpanOver E W N` to
  the isomorphic comma model given by an isomorphism `F N ≅ V`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.representativesDiagram`: the diagram of the
  categories `SpanOver E W N` over the representatives of `V`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.representativesCocone`: its cocone given by the
  functors `toIsoUnder`.

## Main results

* `TauCeti.ExactStructure.IsConflationExact.exists_isPushout_representatives`: the category of
  representatives has pushouts of inflations.
* `TauCeti.ExactStructure.QConstruction.SpanOver.exists_isOver_of_isOver_map`: a Q-morphism whose
  image lies over `V` lies over a representative of `V`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.nonempty_isColimit_representativesCocone`: the
  isomorphic comma model is the colimit.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Claim 5.1.7 and
  the end of the proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction.SpanOver

/-! ### The functor to the isomorphic comma model -/

section ToIsoUnder

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {W W' : MorphismProperty C}
  {N N' : C} {V : D}

variable [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] {E' : ExactStructure D}

/-- Let `F` be a functor which inverts the morphisms in `W`, and `e : F N ≅ V` an isomorphism. The
morphism `F X ⟶ V` induced by a morphism `X ⟶ N` in `W` is a deflation, as an isomorphism. -/
theorem isDeflation_map_hom_comp (hW : W ≤ (MorphismProperty.isomorphisms D).inverseImage F)
    (e : F.obj N ≅ V) (X : SpanOver E W N) : E'.IsDeflation (F.map X.hom ≫ e.hom) :=
  have : IsIso (F.map X.hom) := hW _ X.prop
  E'.isDeflation_of_isIso _

variable [F.Additive] (hF : E.IsConflationExact E' F)

/-- The image under `F` of a Q-morphism over `N` is compatible with the isomorphisms to `V` induced
by an isomorphism `e : F N ≅ V`. -/
theorem ofDeflation_comp_map_hom (hW : W ≤ (MorphismProperty.isomorphisms D).inverseImage F)
    (e : F.obj N ≅ V) {X Y : SpanOver E W N} (f : X ⟶ Y) :
    ofDeflation (F.map X.hom ≫ e.hom) (isDeflation_map_hom_comp hW e X) ≫
        (QConstruction.map hF).map f.hom =
      ofDeflation (F.map Y.hom ≫ e.hom) (isDeflation_map_hom_comp hW e Y) :=
  have : IsIso (F.map Y.hom) := hW _ Y.prop
  (ofDeflation_comp_eq_ofDeflation_iff (X := F.obj X.left) (Y := F.obj Y.left) _ _).2
    ((f.isOver.map hF).comp_right e.hom)

-- The body is exposed because the type of `toIsoUnder_map_hom_right` depends on the values on
-- objects.
/-- Let `F` be an exact functor which inverts the morphisms in `W`, and `e : F N ≅ V` an
isomorphism. The functor which sends a morphism `h : X ⟶ N` in `W` to the object `X` of `Q(E)` with
the isomorphism `V ≅ F X` given by `F h` and `e`. Its target is the full subcategory of the comma
category `StructuredArrow V (map hF)` on the isomorphisms. -/
@[expose]
noncomputable def toIsoUnder (hW : W ≤ (MorphismProperty.isomorphisms D).inverseImage F)
    (e : F.obj N ≅ V) :
    SpanOver E W N ⥤ ((MorphismProperty.isomorphisms _).structuredArrowObj
      (QConstruction.map hF) (X := QConstruction.mk E' V)).FullSubcategory :=
  ObjectProperty.lift _
    ((forget E N W).toStructuredArrow (QConstruction.mk E' V) (QConstruction.map hF)
      (fun X ↦ ofDeflation (F.map X.hom ≫ e.hom) (isDeflation_map_hom_comp hW e X))
      (ofDeflation_comp_map_hom hF hW e))
    fun X ↦ (MorphismProperty.structuredArrowObj_iff _ _).2 <|
      (MorphismProperty.isomorphisms.iff _).2 <|
        have : IsIso (F.map X.hom) := hW _ X.prop
        isIso_ofDeflation_iff.2 (IsIso.comp_isIso' this e.isIso_hom)

variable (hW : W ≤ (MorphismProperty.isomorphisms D).inverseImage F)
  (hW' : W' ≤ (MorphismProperty.isomorphisms D).inverseImage F)

/-- The functor `toIsoUnder` sends `h : X ⟶ N` to the reversed Q-morphism of the isomorphism
`F X ≅ F N ≅ V`. -/
@[simp]
theorem toIsoUnder_obj_obj (e : F.obj N ≅ V) (X : SpanOver E W N) :
    ((toIsoUnder hF hW e).obj X).obj = StructuredArrow.mk (T := QConstruction.map hF)
      (Y := QConstruction.mk E X.left)
      (ofDeflation (F.map X.hom ≫ e.hom) (isDeflation_map_hom_comp hW e X)) :=
  (rfl)

/-- On morphisms, the functor `toIsoUnder` is the underlying Q-morphism. -/
@[simp]
theorem toIsoUnder_map_hom_right (e : F.obj N ≅ V) {X Y : SpanOver E W N} (f : X ⟶ Y) :
    ((toIsoUnder hF hW e).map f).hom.right = f.hom :=
  (rfl)

/-- On the underlying objects of `Q(E)`, the functor `toIsoUnder` is the forgetful functor. -/
@[simp]
theorem toIsoUnder_comp_ι_comp_proj (e : F.obj N ≅ V) :
    toIsoUnder hF hW e ⋙ ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _ = forget E N W :=
  (rfl)

/-- Two functors to a full subcategory of a comma category agree if they are given by the same
functor and the same morphisms. -/
private theorem lift_toStructuredArrow_congr {K A B : Type*} [Category* K] [Category* A]
    [Category* B] {Z : B} {T : A ⥤ B} {G : K ⥤ A} {P : ObjectProperty (StructuredArrow Z T)}
    {f f' : ∀ X, Z ⟶ T.obj (G.obj X)} (hff' : ∀ X, f X = f' X)
    (h : ∀ {X Y : K} (g : X ⟶ Y), f X ≫ T.map (G.map g) = f Y)
    (h' : ∀ {X Y : K} (g : X ⟶ Y), f' X ≫ T.map (G.map g) = f' Y)
    (p : ∀ X, P ((G.toStructuredArrow Z T f h).obj X))
    (p' : ∀ X, P ((G.toStructuredArrow Z T f' h').obj X)) :
    P.lift (G.toStructuredArrow Z T f h) p = P.lift (G.toStructuredArrow Z T f' h') p' := by
  obtain rfl := funext hff'
  rfl

/-- Composition with a morphism `g : N ⟶ N'` compatible with the isomorphisms `F N ≅ V` and
`F N' ≅ V` does not change the image under `toIsoUnder`. -/
theorem map_comp_toIsoUnder (g : N ⟶ N') (hg : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W' (h ≫ g))
    (e : F.obj N ≅ V) (e' : F.obj N' ≅ V) (w : F.map g ≫ e'.hom = e.hom) :
    map g hg ⋙ toIsoUnder hF hW' e' = toIsoUnder hF hW e :=
  have H (X : SpanOver E W N) : F.map (X.hom ≫ g) ≫ e'.hom = F.map X.hom ≫ e.hom := by
    rw [F.map_comp, Category.assoc, w]
  -- Both functors are given by `forget E N W`, by definition.
  lift_toStructuredArrow_congr (G := forget E N W) (T := QConstruction.map hF)
    (Z := QConstruction.mk E' V)
    (f := fun X ↦ ofDeflation (F.map (X.hom ≫ g) ≫ e'.hom)
      (isDeflation_map_hom_comp hW' e' ((map g hg).obj X)))
    (f' := fun X ↦ ofDeflation (F.map X.hom ≫ e.hom) (isDeflation_map_hom_comp hW e X))
    (fun X ↦ ofDeflation_inj.2 (H X))
    (fun f ↦ ofDeflation_comp_map_hom hF hW' e' ((map g hg).map f))
    (ofDeflation_comp_map_hom hF hW e) _ _

end ToIsoUnder

/-! ### The union of the models over the representatives of an object -/

section Diagram

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {W : MorphismProperty C}
  (hW : W = (MorphismProperty.isomorphisms D).inverseImage F) (V : D)

include hW in
omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Composition with a morphism of representatives preserves the class of the morphisms which `F`
inverts. -/
theorem prop_comp_hom_left {R S : F.Representatives V} (g : R ⟶ S) ⦃X : C⦄ (h : X ⟶ R.obj.left)
    (hh : W h) : W (h ≫ g.hom.left) := by
  subst hW
  exact MorphismProperty.comp_mem _ h g.hom.left hh
    (Functor.Representatives.isIso_map_hom_left g)

-- `representativesDiagram` and `representativesCocone` are exposed because `simps` proves its
-- lemmas by `rfl`.

/-- Let `W` be the class of the morphisms which `F` inverts. The diagram of the categories
`SpanOver E W N`, indexed by the representatives `F N ≅ V` of `V`. Its transition functors are given
by composition with the morphisms of representatives. -/
@[expose, simps]
noncomputable def representativesDiagram : F.Representatives V ⥤ Cat.{max u v, max u v} where
  obj R := Cat.of (SpanOver E W R.obj.left)
  map g := (map g.hom.left (prop_comp_hom_left hW V g)).toCatHom
  map_id R := Cat.ext (map_id (prop_comp_hom_left hW V (𝟙 R)))
  map_comp f g := Cat.ext (map_comp _ (prop_comp_hom_left hW V f) _ (prop_comp_hom_left hW V g)
    (prop_comp_hom_left hW V (f ≫ g)))

end Diagram

/-! ### The arrows of the isomorphic comma model -/

section Arrow

/-- Two arrows of a full subcategory of a comma category agree if they are given by the same
morphism and the same objects. -/
private theorem arrow_homMk_eq {A B : Type*} [Category* A] [Category* B] {Z : B} {T : A ⥤ B}
    {P : ObjectProperty (StructuredArrow Z T)} {X Y : P.FullSubcategory} (f : X ⟶ Y)
    {a : Z ⟶ T.obj X.obj.right} {b : Z ⟶ T.obj Y.obj.right} (ha : a = X.obj.hom)
    (hb : b = Y.obj.hom) (w : a ≫ T.map f.hom.right = b) (pa : P (.mk a)) (pb : P (.mk b)) :
    Arrow.mk (P.homMk (X := ⟨_, pa⟩) (Y := ⟨_, pb⟩) (StructuredArrow.homMk f.hom.right w)) =
      Arrow.mk f := by
  subst ha hb
  rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {W : MorphismProperty C} {N : C}

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
  (hF : E.IsConflationExact E' F) (hW : W = (MorphismProperty.isomorphisms D).inverseImage F)
  {V : D}

/-- An object of the isomorphic comma model is given by an isomorphism `F X ≅ V`. -/
private theorem exists_hom_eq_ofDeflation (X : ((MorphismProperty.isomorphisms _).structuredArrowObj
      (QConstruction.map hF) (X := QConstruction.mk E' V)).FullSubcategory) :
    ∃ φ : F.obj X.obj.right.obj ≅ V,
      ofDeflation φ.hom (E'.isDeflation_of_isIso _) = X.obj.hom := by
  obtain ⟨e, he⟩ := (isIso_iff_exists_iso (Y := F.obj X.obj.right.obj) X.obj.hom).1
    ((MorphismProperty.isomorphisms.iff _).1
      ((MorphismProperty.structuredArrowObj_iff _ _).1 X.property))
  exact ⟨e.symm, (ofDeflation_inv e).trans he.symm⟩

include hF in
/-- **Pushouts of representatives.** Let `p : M ⟶ X` and `i : M ⟶ Y` be morphisms of
representatives of `V`. If `i` is an inflation, then the pushout of `p` and `i` is a representative
of `V`, and it is the pushout in the category of representatives. -/
theorem _root_.TauCeti.ExactStructure.IsConflationExact.exists_isPushout_representatives
    {M X Y : F.Representatives V} (p : M ⟶ X) (i : M ⟶ Y)
    (hi : E.IsInflation i.hom.left) :
    ∃ (R : F.Representatives V) (a : X ⟶ R) (b : Y ⟶ R), IsPushout p i a b ∧
      IsPushout p.hom.left i.hom.left a.hom.left b.hom.left := by
  have := E.hasPushouts_inflations.hasPushout p.hom.left hi
  have sq := IsPushout.of_hasPushout i.hom.left p.hom.left
  have sq' := hF.map_isPushout hi sq
  have := sq'.isIso_inl_of_isIso (Functor.Representatives.isIso_map_hom_left p)
  let e := (asIso (F.map (pushout.inl i.hom.left p.hom.left))).symm ≪≫ Y.iso
  have hb : F.map (pushout.inl i.hom.left p.hom.left) ≫ e.hom = Y.obj.hom := by simp [e]
  have ha : F.map (pushout.inr i.hom.left p.hom.left) ≫ e.hom = X.obj.hom := by
    rw [← cancel_epi (F.map p.hom.left), ← reassoc_of% sq'.w, hb,
      Functor.Representatives.w, Functor.Representatives.w]
  have he (S : F.Representatives V) (d : pushout i.hom.left p.hom.left ⟶ S.obj.left)
      (hd : F.map (pushout.inl i.hom.left p.hom.left ≫ d) ≫ S.obj.hom = Y.obj.hom) :
      F.map d ≫ S.obj.hom = e.hom := by
    rw [← cancel_epi (F.map (pushout.inl i.hom.left p.hom.left)), ← F.map_comp_assoc, hd, hb]
  refine ⟨.mk _ e, Functor.Representatives.homMk _ ha, Functor.Representatives.homMk _ hb,
    ⟨⟨Functor.Representatives.hom_ext sq.w.symm⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ Functor.Representatives.homMk (sq.flip.desc s.inl.hom.left s.inr.hom.left
        congr(($(s.condition)).hom.left)) ?_)
      (fun s ↦ Functor.Representatives.hom_ext (sq.flip.inl_desc _ _ _))
      (fun s ↦ Functor.Representatives.hom_ext (sq.flip.inr_desc _ _ _))
      fun s m h₁ h₂ ↦ Functor.Representatives.hom_ext (sq.flip.hom_ext ?_ ?_)⟩⟩, sq.flip⟩
  · refine he _ _ ?_
    rw [sq.flip.inr_desc]
    exact Functor.Representatives.w s.inr
  · exact congr(($h₁).hom.left).trans (sq.flip.inl_desc _ _ _).symm
  · exact congr(($h₂).hom.left).trans (sq.flip.inr_desc _ _ _).symm

/-- If the image of a Q-morphism `X ⟶ Y` lies over `V`, with respect to isomorphisms `F X ≅ V` and
`F Y ≅ V`, then the Q-morphism lies over a representative `R` of `V`, with respect to morphisms of
representatives `a` and `b`. Here `a` is an inflation, and if the Q-morphism also lies over a
representative `S`, then this is induced by a morphism `R ⟶ S`. -/
theorem exists_isOver_of_isOver_map {X Y : C} {f : QConstruction.mk E X ⟶ QConstruction.mk E Y}
    (φ : F.obj X ≅ V) (ψ : F.obj Y ≅ V)
    (hf : IsOver (X := F.obj X) (Y := F.obj Y) ((QConstruction.map hF).map f) φ.hom ψ.hom) :
    ∃ (R : F.Representatives V) (a : .mk X φ ⟶ R) (b : .mk Y ψ ⟶ R),
      IsOver f a.hom.left b.hom.left ∧ E.IsInflation a.hom.left ∧
        ∀ (S : F.Representatives V) (a' : .mk X φ ⟶ S) (b' : .mk Y ψ ⟶ S),
          IsOver f a'.hom.left b'.hom.left → ∃ t : R ⟶ S, a ≫ t = a' ∧ b ≫ t = b' := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  rw [map_map_homMk, isOver_homMk_iff] at hf
  -- The deflation `F p` is a monomorphism, so that the span `X ↞ M ↣ Y` is one of representatives.
  have := (hF.map_isInflation hi).mono
  have := (hF.map_isDeflation hp).isRegularEpi
  have : Mono (F.map p ≫ φ.hom) := by rw [hf]; infer_instance
  have : Mono (F.map p) := mono_of_mono _ φ.hom
  have : IsIso (F.map p) := isIso_of_mono_of_strongEpi _
  let p' : Functor.Representatives.mk M (asIso (F.map p) ≪≫ φ) ⟶ .mk X φ :=
    Functor.Representatives.homMk p rfl
  let i' : Functor.Representatives.mk M (asIso (F.map p) ≪≫ φ) ⟶ .mk Y ψ :=
    Functor.Representatives.homMk i hf.symm
  obtain ⟨R, a, b, sq, sq'⟩ := hF.exists_isPushout_representatives p' i' hi
  refine ⟨R, a, b, isOver_homMk_iff.2 sq'.w, MorphismProperty.of_isPushout sq' hi,
    fun S a' b' h ↦ ?_⟩
  have h' : p' ≫ a' = i' ≫ b' := Functor.Representatives.hom_ext (isOver_homMk_iff.1 h)
  exact ⟨sq.desc a' b' h', sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩

/-- The object `X ⟶ N` of `SpanOver E W N` given by a morphism of representatives. -/
private abbrev ofHom {X : C} {φ : F.obj X ≅ V} {S : F.Representatives V} (a : .mk X φ ⟶ S) :
    SpanOver E W S.obj.left :=
  ⟨X, a.hom.left, hW ▸ Functor.Representatives.isIso_map_hom_left a⟩

section

variable {X Y : ((MorphismProperty.isomorphisms _).structuredArrowObj (QConstruction.map hF)
  (X := QConstruction.mk E' V)).FullSubcategory}
  {φ : F.obj X.obj.right.obj ≅ V} {ψ : F.obj Y.obj.right.obj ≅ V}

/-- A morphism of the isomorphic comma model is given by a Q-morphism whose image lies over `V`. -/
private theorem isOver_map_hom_right
    (hφ : ofDeflation φ.hom (E'.isDeflation_of_isIso _) = X.obj.hom)
    (hψ : ofDeflation ψ.hom (E'.isDeflation_of_isIso _) = Y.obj.hom) (f : X ⟶ Y) :
    IsOver (X := F.obj X.obj.right.obj) (Y := F.obj Y.obj.right.obj)
      ((QConstruction.map hF).map f.hom.right) φ.hom ψ.hom :=
  (ofDeflation_comp_eq_ofDeflation_iff _ _).1 (by
    rw [hφ, hψ]
    exact StructuredArrow.w f.hom)

/-- If the Q-morphism of a morphism `f` of the isomorphic comma model lies over a representative,
then it is a morphism of `SpanOver E W N` whose image is `f`. -/
private theorem mapArrow_toIsoUnder_mk
    (hφ : ofDeflation φ.hom (E'.isDeflation_of_isIso _) = X.obj.hom)
    (hψ : ofDeflation ψ.hom (E'.isDeflation_of_isIso _) = Y.obj.hom) (f : X ⟶ Y)
    {R : F.Representatives V} {a : .mk X.obj.right.obj φ ⟶ R} {b : .mk Y.obj.right.obj ψ ⟶ R}
    (h : IsOver f.hom.right a.hom.left b.hom.left) :
    (toIsoUnder hF hW.le R.iso).mapArrow.obj
      (.mk (⟨f.hom.right, h⟩ : ofHom (E := E) hW a ⟶ ofHom hW b)) = .mk f :=
  arrow_homMk_eq f
    ((ofDeflation_inj.2 (Functor.Representatives.w a)).trans hφ)
    ((ofDeflation_inj.2 (Functor.Representatives.w b)).trans hψ)
    (ofDeflation_comp_map_hom hF hW.le R.iso
      (⟨f.hom.right, h⟩ : ofHom (E := E) hW a ⟶ ofHom hW b))
    ((toIsoUnder hF hW.le R.iso).obj (ofHom hW a)).property
    ((toIsoUnder hF hW.le R.iso).obj (ofHom hW b)).property

/-- A morphism of `SpanOver E W N` whose image is `f` is given by the Q-morphism of `f` and
morphisms of representatives. -/
private theorem exists_eq_mk_of_mapArrow_toIsoUnder_eq
    (hφ : ofDeflation φ.hom (E'.isDeflation_of_isIso _) = X.obj.hom)
    (hψ : ofDeflation ψ.hom (E'.isDeflation_of_isIso _) = Y.obj.hom) {f : X ⟶ Y}
    {S : F.Representatives V} {g : Arrow (SpanOver E W S.obj.left)}
    (hg : (toIsoUnder hF hW.le S.iso).mapArrow.obj g = .mk f) :
    ∃ (a : .mk X.obj.right.obj φ ⟶ S) (b : .mk Y.obj.right.obj ψ ⟶ S)
      (h : IsOver f.hom.right a.hom.left b.hom.left),
      g = .mk (⟨f.hom.right, h⟩ : ofHom (E := E) hW a ⟶ ofHom hW b) := by
  obtain ⟨⟨A, h, hh⟩, ⟨B, k, hk⟩, g⟩ := g
  cases hg
  exact ⟨Functor.Representatives.homMk h (ofDeflation_inj.1 hφ).symm,
    Functor.Representatives.homMk k (ofDeflation_inj.1 hψ).symm, g.isOver, rfl⟩

end

end Arrow

section Cocone

variable {C : Type (max u u' v v')} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {D : Type u'} [Category.{v'} D] [Preadditive D]
  [HasZeroObject D] [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
  (hF : E.IsConflationExact E' F) {W : MorphismProperty C}
  (hW : W = (MorphismProperty.isomorphisms D).inverseImage F) (V : D)

/-- The cocone over `representativesDiagram` given by the functors `toIsoUnder`. Its point is the
category of the objects `X` of `Q(E)` with an isomorphism `V ≅ F X` in `Q(D)`. -/
@[expose, simps]
noncomputable def representativesCocone : Cocone (representativesDiagram E hW V) where
  pt := Cat.of ((MorphismProperty.isomorphisms _).structuredArrowObj
    (QConstruction.map hF) (X := QConstruction.mk E' V)).FullSubcategory
  ι :=
    { app R := (toIsoUnder hF hW.le R.iso).toCatHom
      naturality R S g := Cat.ext
        (map_comp_toIsoUnder hF hW.le hW.le g.hom.left
          (prop_comp_hom_left hW V g) R.iso S.iso
          (Functor.Representatives.w g)) }

/-- **The isomorphic comma model is the union of the models over the representatives.** Let `F` be
an exact functor, `W` the class of the morphisms which it inverts, and `V` an object of `D`. Then
the category of the objects `X` of `Q(E)` with an isomorphism `V ≅ F X` in `Q(D)` is the colimit of
the categories `SpanOver E W N` over the representatives `F N ≅ V`. -/
theorem nonempty_isColimit_representativesCocone :
    Nonempty (IsColimit (representativesCocone.{v, v', u, u'} hF hW V)) := by
  refine Cat.nonempty_isColimit_of_exists_lift (fun ⟨X, Y, f⟩ ↦ ?_) fun {X Y Z} f g ↦ ?_
  · obtain ⟨φ, hφ⟩ := exists_hom_eq_ofDeflation hF X
    obtain ⟨ψ, hψ⟩ := exists_hom_eq_ofDeflation hF Y
    obtain ⟨R, a, b, h, -, H⟩ :=
      exists_isOver_of_isOver_map hF φ ψ (isOver_map_hom_right hF hφ hψ f)
    refine ⟨R, _, mapArrow_toIsoUnder_mk hF hW hφ hψ f h, fun S g hg ↦ ?_⟩
    obtain ⟨a', b', h', rfl⟩ := exists_eq_mk_of_mapArrow_toIsoUnder_eq hF hW hφ hψ hg
    obtain ⟨t, rfl, rfl⟩ := H S a' b' h'
    exact ⟨t, rfl⟩
  · obtain ⟨φ, hφ⟩ := exists_hom_eq_ofDeflation hF X
    obtain ⟨ψ, hψ⟩ := exists_hom_eq_ofDeflation hF Y
    obtain ⟨χ, hχ⟩ := exists_hom_eq_ofDeflation hF Z
    obtain ⟨R, a, b, h, -⟩ :=
      exists_isOver_of_isOver_map hF φ ψ (isOver_map_hom_right hF hφ hψ f)
    obtain ⟨S, c, d, k, hc, -⟩ :=
      exists_isOver_of_isOver_map hF ψ χ (isOver_map_hom_right hF hψ hχ g)
    -- The two Q-morphisms lie over the pushout of `R` and `S` under `Y`.
    obtain ⟨T, r, s, sq, -⟩ := hF.exists_isPushout_representatives b c hc
    have hT := h.comp_right r.hom.left
    have kT : IsOver g.hom.right (b ≫ r).hom.left (d ≫ s).hom.left :=
      sq.w ▸ k.comp_right s.hom.left
    exact ⟨T, _, _, _, _, _, mapArrow_toIsoUnder_mk hF hW hφ hψ f (a := a ≫ r) (b := b ≫ r) hT,
      mapArrow_toIsoUnder_mk hF hW hψ hχ g kT⟩

end Cocone

end TauCeti.ExactStructure.QConstruction.SpanOver
