/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.Factorization

/-!
# Morphisms to a fixed object and Q-morphisms over it

Let `E` be an exact category and `N` an object. A Q-morphism `X ⟶ Y`, given by a span
`X ↞ M ↣ Y`, lies *over* `N`, with respect to morphisms `h : X ⟶ N` and `k : Y ⟶ N` of the exact
category, if the two composites `M ⟶ N` agree. A class `W` of morphisms then gives a category
`QConstruction.SpanOver E W N`, whose objects are the morphisms `X ⟶ N` in `W` and whose morphisms
are the Q-morphisms over `N`.

If `P` is a Serre subcategory of an abelian category and `W` is the class of isomorphisms modulo
`P`, this is the category which Quillen and Weibel call `E_N` in the proof of the localization
theorem. Its objects are models of the image of `N` in the quotient category.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.IsOver`: a Q-morphism lies over `N`.
* `TauCeti.ExactStructure.QConstruction.SpanOver`: the category of the morphisms to `N` in `W` and
  the Q-morphisms over `N`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.homOfInflation`,
  `TauCeti.ExactStructure.QConstruction.SpanOver.homOfDeflation`: the morphisms given by inflations
  over `N`, and by reversed deflations over `N`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.forget`: the functor to `Q(E)`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.mapOfLE`: the inclusion for `W ≤ W'`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.map`: composition with a morphism `N ⟶ N'`, with
  the comparisons `SpanOver.mapId` and `SpanOver.mapComp`. It is strictly functorial in the
  morphism, by `SpanOver.map_id` and `SpanOver.map_comp`.

## Main results

* `TauCeti.ExactStructure.QConstruction.isOver_ofInflation_comp_ofDeflation_iff`: the Q-morphism of
  a cospan `X ↣ P ↞ Y` lies over `N` exactly when `X ⟶ N` and `Y ⟶ N` extend to `P`.
* `TauCeti.ExactStructure.QConstruction.ofDeflation_comp_eq_ofDeflation_iff`: for a deflation
  `h : X ⟶ N` and an isomorphism `k : Y ⟶ N`, a Q-morphism lies over `N` exactly when it carries the
  reversed Q-morphism of `h` to that of `k`.
* `TauCeti.ExactStructure.QConstruction.IsOver.map`: exact functors preserve the Q-morphisms over an
  object.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Section 5, proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {N N' N'' : C}

/-! ### Q-morphisms over an object -/

/-- The Q-morphism of a span `X ↞ M ↣ Y` lies over `N`, with respect to `h : X ⟶ N` and
`k : Y ⟶ N`, if the two composites `M ⟶ N` agree. -/
def IsOver {X Y : C} (f : mk E X ⟶ mk E Y) (h : X ⟶ N) (k : Y ⟶ N) : Prop :=
  homLift (fun _ p _ i _ ↦ p ≫ h = i ≫ k)
    (fun _ _ e _ _ _ _ _ _ _ _ hp hi ↦ by
      rw [← hp, ← hi, Category.assoc, Category.assoc, cancel_epi]) f

/-- The Q-morphism of a span lies over `N` when the composites of its legs with the two morphisms
to `N` agree. -/
@[simp]
theorem isOver_homMk_iff {X Y M : C} {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y}
    {hi : E.IsInflation i} {h : X ⟶ N} {k : Y ⟶ N} :
    IsOver (homMk p hp i hi) h k ↔ p ≫ h = i ≫ k := by
  rw [IsOver, homLift_homMk]

/-- The Q-morphism of an inflation `i` lies over `N` when `i` commutes with the morphisms to
`N`. -/
@[simp]
theorem isOver_ofInflation_iff {X Y : C} {i : X ⟶ Y} {hi : E.IsInflation i} {h : X ⟶ N}
    {k : Y ⟶ N} : IsOver (ofInflation i hi) h k ↔ i ≫ k = h := by
  rw [← homMk_id_left (E.isDeflation_id X) i hi, isOver_homMk_iff, Category.id_comp, eq_comm]

/-- The reversed Q-morphism of a deflation `p` lies over `N` when `p` commutes with the morphisms to
`N`. -/
@[simp]
theorem isOver_ofDeflation_iff {X Y : C} {p : Y ⟶ X} {hp : E.IsDeflation p} {h : X ⟶ N}
    {k : Y ⟶ N} : IsOver (ofDeflation p hp) h k ↔ p ≫ h = k := by
  rw [← homMk_id_right p hp (E.isInflation_id Y), isOver_homMk_iff, Category.id_comp]

/-- The identity Q-morphism lies over `N`. -/
@[simp]
theorem isOver_id {X : C} (h : X ⟶ N) : IsOver (𝟙 (mk E X)) h h := by
  rw [← homMk_id, isOver_homMk_iff]

/-- Q-morphisms over `N` compose. -/
theorem IsOver.comp {X Y Z : C} {f : mk E X ⟶ mk E Y} {g : mk E Y ⟶ mk E Z} {h : X ⟶ N}
    {k : Y ⟶ N} {l : Z ⟶ N} (hf : IsOver f h k) (hg : IsOver g k l) : IsOver (f ≫ g) h l := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  obtain ⟨M', q, hq, j, hj, rfl⟩ := homMk_surjective g
  have := E.hasPullbacks_deflations.hasPullback i hq
  have := hasPullback_symmetry q i
  rw [isOver_homMk_iff] at hf hg
  rw [homMk_comp_homMk hp hi hq hj (IsPullback.of_hasPullback i q), isOver_homMk_iff,
    Category.assoc, hf, pullback.condition_assoc, hg, Category.assoc]

/-- A Q-morphism over `N` lies over `N'` after composition with a morphism `N ⟶ N'`. -/
theorem IsOver.comp_right {X Y : C} {f : mk E X ⟶ mk E Y} {h : X ⟶ N} {k : Y ⟶ N}
    (hf : IsOver f h k) (g : N ⟶ N') : IsOver f (h ≫ g) (k ≫ g) := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  rw [isOver_homMk_iff] at hf ⊢
  rw [reassoc_of% hf]

/-- The Q-morphism of a cospan `X ↣ P ↞ Y` lies over `N` exactly when the morphisms `X ⟶ N` and
`Y ⟶ N` extend to a morphism `P ⟶ N`. -/
theorem isOver_ofInflation_comp_ofDeflation_iff {X Y P : C} {i : X ⟶ P} {hi : E.IsInflation i}
    {p : Y ⟶ P} {hp : E.IsDeflation p} {h : X ⟶ N} {k : Y ⟶ N} :
    IsOver (ofInflation i hi ≫ ofDeflation p hp) h k ↔ ∃ l : P ⟶ N, i ≫ l = h ∧ p ≫ l = k := by
  refine ⟨fun H ↦ ?_, fun ⟨l, h₁, h₂⟩ ↦
    (isOver_ofInflation_iff.2 h₁).comp (isOver_ofDeflation_iff.2 h₂)⟩
  -- The pullback of the cospan is a span which represents the same Q-morphism.
  have := E.hasPullbacks_deflations.hasPullback i hp
  have sq := IsPullback.of_hasPullback p i
  have po := E.isPushout_of_isPullback_of_isDeflation hp sq
  rw [ofInflation_comp_ofDeflation hi hp sq.flip, ofDeflation_comp_ofInflation,
    isOver_homMk_iff] at H
  exact ⟨po.desc k h H.symm, po.inr_desc _ _ _, po.inl_desc _ _ _⟩

/-- Let `h : X ⟶ N` be a deflation and `k : Y ⟶ N` an isomorphism. A Q-morphism `X ⟶ Y` lies over
`N` exactly when it carries the reversed Q-morphism `N ⟶ X` of `h` to that of `k`. -/
theorem ofDeflation_comp_eq_ofDeflation_iff {X Y : C} {f : mk E X ⟶ mk E Y} {h : X ⟶ N}
    (hh : E.IsDeflation h) {k : Y ⟶ N} (hk : E.IsDeflation k) [IsIso k] :
    ofDeflation h hh ≫ f = ofDeflation k hk ↔ IsOver f h k := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  rw [ofDeflation_comp_homMk, ← homMk_id_right k hk (E.isInflation_id Y), homMk_eq_homMk_iff,
    isOver_homMk_iff]
  refine ⟨fun ⟨e, h₁, h₂⟩ ↦ by rw [← h₁, ← h₂, Category.comp_id], fun w ↦ ?_⟩
  -- The deflation `p ≫ h` is a monomorphism, hence an isomorphism, and so is `i`.
  have := hi.mono
  have : Mono (p ≫ h) := by rw [w]; infer_instance
  have := (E.isDeflation_comp p h hp hh).isRegularEpi
  have : IsIso (p ≫ h) := isIso_of_mono_of_strongEpi _
  have : IsIso (i ≫ k) := w ▸ this
  have : IsIso i := IsIso.of_isIso_comp_right i k
  exact ⟨asIso i, w.symm, Category.comp_id i⟩

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- An exact functor sends Q-morphisms over `N` to Q-morphisms over the image of `N`. -/
theorem IsOver.map (hF : E.IsConflationExact E' F) {X Y : C} {f : mk E X ⟶ mk E Y} {h : X ⟶ N}
    {k : Y ⟶ N} (hf : IsOver f h k) :
    IsOver (X := F.obj X) (Y := F.obj Y) ((QConstruction.map hF).map f) (F.map h) (F.map k) := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  rw [map_map_homMk, isOver_homMk_iff, ← F.map_comp, isOver_homMk_iff.1 hf, F.map_comp]

end Map

/-! ### The category of morphisms to an object -/

/-- The morphisms to `N` in a class `W`, as the objects of a category whose morphisms are the
Q-morphisms over `N`. The exact structure `E` enters only through these morphisms. -/
structure SpanOver (E : ExactStructure C) (W : MorphismProperty C) (N : C) where
  /-- The source of the morphism to `N`. -/
  left : C
  /-- The morphism to `N`. -/
  hom : left ⟶ N
  /-- The morphism to `N` belongs to `W`. -/
  prop : W hom

namespace SpanOver

variable {W W' W'' : MorphismProperty C}

/-- A morphism of `SpanOver E W N` is a Q-morphism over `N`. -/
@[ext]
structure Hom (X Y : SpanOver E W N) where
  /-- The underlying Q-morphism. -/
  hom : QConstruction.mk E X.left ⟶ QConstruction.mk E Y.left
  /-- The Q-morphism lies over `N`. -/
  isOver : IsOver hom X.hom Y.hom

/-- The composition is that of Q-morphisms. -/
@[simps id_hom comp_hom]
noncomputable instance instCategory : Category (SpanOver E W N) where
  Hom := Hom
  id X := ⟨𝟙 _, isOver_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.isOver.comp g.isOver⟩

/-- Morphisms of `SpanOver E W N` agree when their Q-morphisms do. -/
@[ext]
theorem hom_ext {X Y : SpanOver E W N} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The morphism given by an inflation over `N`. -/
noncomputable def homOfInflation {X Y : SpanOver E W N} (i : X.left ⟶ Y.left)
    (hi : E.IsInflation i) (w : i ≫ Y.hom = X.hom) : X ⟶ Y :=
  ⟨ofInflation i hi, isOver_ofInflation_iff.2 w⟩

/-- The Q-morphism of `homOfInflation` is that of the inflation. -/
@[simp]
theorem homOfInflation_hom {X Y : SpanOver E W N} (i : X.left ⟶ Y.left) (hi : E.IsInflation i)
    (w : i ≫ Y.hom = X.hom) : (homOfInflation i hi w).hom = ofInflation i hi :=
  (rfl)

/-- The reversed morphism given by a deflation over `N`. -/
noncomputable def homOfDeflation {X Y : SpanOver E W N} (p : Y.left ⟶ X.left)
    (hp : E.IsDeflation p) (w : p ≫ X.hom = Y.hom) : X ⟶ Y :=
  ⟨ofDeflation p hp, isOver_ofDeflation_iff.2 w⟩

/-- The Q-morphism of `homOfDeflation` is the reversed one of the deflation. -/
@[simp]
theorem homOfDeflation_hom {X Y : SpanOver E W N} (p : Y.left ⟶ X.left) (hp : E.IsDeflation p)
    (w : p ≫ X.hom = Y.hom) : (homOfDeflation p hp w).hom = ofDeflation p hp :=
  (rfl)

/-- An isomorphism of the exact category over `N` gives an isomorphism of `SpanOver E W N`. -/
noncomputable def isoMk {X Y : SpanOver E W N} (e : X.left ≅ Y.left)
    (w : e.hom ≫ Y.hom = X.hom) : X ≅ Y where
  hom := homOfInflation e.hom (E.isInflation_of_isIso _) w
  inv := homOfInflation e.inv (E.isInflation_of_isIso _) (by rw [← w, e.inv_hom_id_assoc])
  hom_inv_id := by ext; simp [← ofInflation_comp]
  inv_hom_id := by ext; simp [← ofInflation_comp]

/-- The morphism of `isoMk` is given by the isomorphism, as an inflation. -/
@[simp]
theorem isoMk_hom {X Y : SpanOver E W N} (e : X.left ≅ Y.left) (w : e.hom ≫ Y.hom = X.hom) :
    (isoMk e w).hom = homOfInflation e.hom (E.isInflation_of_isIso _) w :=
  (rfl)

/-- The inverse of `isoMk` is given by the inverse isomorphism, as an inflation. -/
@[simp]
theorem isoMk_inv {X Y : SpanOver E W N} (e : X.left ≅ Y.left) (w : e.hom ≫ Y.hom = X.hom) :
    (isoMk e w).inv = homOfInflation e.inv (E.isInflation_of_isIso _)
      (by rw [← w, e.inv_hom_id_assoc]) :=
  (rfl)

variable (E W N) in
/-- The functor to `Q(E)` which forgets the morphisms to `N`. Its body is exposed because the
statement of `forget_map` typechecks only by the values of the functor on objects. -/
@[expose, simps]
noncomputable def forget : SpanOver E W N ⥤ E.QConstruction where
  obj X := QConstruction.mk E X.left
  map f := f.hom

instance : (forget E N W).Faithful where
  map_injective h := hom_ext h

/-- For `W ≤ W'`, the inclusion of the morphisms to `N` in `W` into those in `W'`. -/
@[expose, simps]
noncomputable def mapOfLE (hW : W ≤ W') : SpanOver E W N ⥤ SpanOver E W' N where
  obj X := ⟨X.left, X.hom, hW _ X.prop⟩
  map f := ⟨f.hom, f.isOver⟩

/-- The inclusion for `W ≤ W'` is that of a full subcategory. -/
noncomputable def fullyFaithfulMapOfLE (hW : W ≤ W') :
    (mapOfLE (E := E) (N := N) hW).FullyFaithful where
  preimage f := ⟨f.hom, f.isOver⟩

instance (hW : W ≤ W') : (mapOfLE (E := E) (N := N) hW).Full :=
  (fullyFaithfulMapOfLE hW).full

instance (hW : W ≤ W') : (mapOfLE (E := E) (N := N) hW).Faithful :=
  (fullyFaithfulMapOfLE hW).faithful

/-- Composition with a morphism `g : N ⟶ N'` which carries `W` to `W'`. -/
@[expose, simps]
noncomputable def map (g : N ⟶ N') (hg : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W' (h ≫ g)) :
    SpanOver E W N ⥤ SpanOver E W' N' where
  obj X := ⟨X.left, X.hom ≫ g, hg _ X.prop⟩
  map f := ⟨f.hom, f.isOver.comp_right g⟩

/-- Two equal morphisms to `N` give isomorphic objects, by the identity. In the uses below, the two
objects have the same source only by unfolding `map`, so that `simp` needs the lemmas on the
components for this form of the isomorphism. -/
private noncomputable def isoOfEq {X : C} {h h' : X ⟶ N} (hh : W h) (hh' : W h') (e : h = h') :
    (⟨X, h, hh⟩ : SpanOver E W N) ≅ ⟨X, h', hh'⟩ :=
  isoMk (Iso.refl X) (by simp [e])

@[simp]
private theorem isoOfEq_hom_hom {X : C} {h h' : X ⟶ N} (hh : W h) (hh' : W h') (e : h = h') :
    (isoOfEq (E := E) hh hh' e).hom.hom = 𝟙 _ := by
  simp [isoOfEq]

@[simp]
private theorem isoOfEq_inv_hom {X : C} {h h' : X ⟶ N} (hh : W h) (hh' : W h') (e : h = h') :
    (isoOfEq (E := E) hh hh' e).inv.hom = 𝟙 _ := by
  simp [isoOfEq]

/-- Composition with the identity is isomorphic to the identity functor. -/
noncomputable def mapId (hW : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W (h ≫ 𝟙 N)) :
    map (E := E) (𝟙 N) hW ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ isoOfEq _ X.prop (Category.comp_id X.hom)) fun f ↦ by
    ext
    simp only [comp_hom, isoOfEq_hom_hom, map_map_hom, Functor.id_map]
    -- `simp` cannot remove the identities: their object is `X.left` only by unfolding `map`.
    exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm

/-- The components of `mapId` are identity Q-morphisms. -/
@[simp]
theorem mapId_hom_app_hom (hW : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W (h ≫ 𝟙 N)) (X : SpanOver E W N) :
    ((mapId hW).hom.app X).hom = 𝟙 (QConstruction.mk E X.left) :=
  isoOfEq_hom_hom _ _ (Category.comp_id X.hom)

/-- The components of the inverse of `mapId` are identity Q-morphisms. -/
@[simp]
theorem mapId_inv_app_hom (hW : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W (h ≫ 𝟙 N)) (X : SpanOver E W N) :
    ((mapId hW).inv.app X).hom = 𝟙 (QConstruction.mk E X.left) :=
  isoOfEq_inv_hom _ _ (Category.comp_id X.hom)

/-- The Q-morphism of an equality of objects is that of the equality of their sources. -/
@[simp]
theorem eqToHom_hom {X Y : SpanOver E W N} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg (fun Z ↦ QConstruction.mk E Z.left) h) := by
  subst h
  rfl

/-- Composition with the identity is the identity functor. -/
@[simp]
theorem map_id (hW : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W (h ≫ 𝟙 N)) :
    map (E := E) (𝟙 N) hW = 𝟭 _ :=
  Functor.ext_of_iso (mapId hW) (fun X ↦ by simp [map]) fun X ↦ by
    refine hom_ext ((mapId_hom_app_hom hW X).trans (Eq.symm ?_))
    -- The two objects have the same source by the definition of `map`, which is the `rfl` here.
    exact (eqToHom_hom _).trans (eqToHom_refl _ rfl)

section Comp

variable (g : N ⟶ N') (hg : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W' (h ≫ g)) (g' : N' ⟶ N'')
  (hg' : ∀ ⦃X : C⦄ (h : X ⟶ N'), W' h → W'' (h ≫ g'))
  (hgg' : ∀ ⦃X : C⦄ (h : X ⟶ N), W h → W'' (h ≫ g ≫ g'))

/-- Composition with a composite is isomorphic to the composite of the two functors. -/
noncomputable def mapComp : map (E := E) (g ≫ g') hgg' ≅ map g hg ⋙ map g' hg' :=
  NatIso.ofComponents
    (fun X ↦ isoOfEq _ (hg' _ (hg _ X.prop)) (Category.assoc X.hom g g').symm) fun f ↦ by
      ext
      simp only [comp_hom, isoOfEq_hom_hom, Functor.comp_map, map_map_hom]
      -- As for `mapId`, the objects of the identities are `X.left` only by unfolding `map`.
      exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm

/-- The components of `mapComp` are identity Q-morphisms. -/
@[simp]
theorem mapComp_hom_app_hom (X : SpanOver E W N) :
    ((mapComp g hg g' hg' hgg').hom.app X).hom = 𝟙 (QConstruction.mk E X.left) :=
  isoOfEq_hom_hom _ _ (Category.assoc X.hom g g').symm

/-- The components of the inverse of `mapComp` are identity Q-morphisms. -/
@[simp]
theorem mapComp_inv_app_hom (X : SpanOver E W N) :
    ((mapComp g hg g' hg' hgg').inv.app X).hom = 𝟙 (QConstruction.mk E X.left) :=
  isoOfEq_inv_hom _ _ (Category.assoc X.hom g g').symm

/-- Composition with a composite is the composite of the two functors. -/
theorem map_comp : map (E := E) (g ≫ g') hgg' = map g hg ⋙ map g' hg' :=
  Functor.ext_of_iso (mapComp g hg g' hg' hgg') (fun X ↦ by simp [map]) fun X ↦ by
    refine hom_ext ((mapComp_hom_app_hom g hg g' hg' hgg' X).trans (Eq.symm ?_))
    -- As for `map_id`, the two objects have the same source by the definition of `map`.
    exact (eqToHom_hom _).trans (eqToHom_refl _ rfl)

end Comp

end SpanOver

end TauCeti.ExactStructure.QConstruction
