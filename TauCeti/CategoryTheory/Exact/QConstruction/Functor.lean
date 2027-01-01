/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.CategoryTheory.Exact.AdmissibleBaseChange
public import TauCeti.CategoryTheory.Exact.QConstruction

/-!
# Functors out of Quillen's Q-construction

Every Q-morphism of an exact category factors as a reversed deflation followed by an inflation.
Hence a functor out of `Q(E)` is determined by its values on objects, its covariant values on
inflations and its contravariant values on deflations. Conversely, this file shows that such values
extend to a functor when both assignments preserve identities and composites and, for every
bicartesian square

```text
W --p--> X
|        |
j        i
v        v
Y --q--> Z
```

whose maps `p` and `q` are deflations and whose maps `j` and `i` are inflations, the value of `i`
followed by the value of `q` equals the value of `p` followed by the value of `j`. In `Q(E)` these
are the relations by which spans compose.

As an application, a conflation-exact functor induces a functor between Q-constructions,
compatible on the nose with identities and composites, and a natural isomorphism of
conflation-exact functors induces a natural isomorphism of the induced functors.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.FunctorData`: object values together with covariant
  values on inflations and contravariant values on deflations, subject to the relations of
  `Q(E)`.
* `TauCeti.ExactStructure.QConstruction.lift`: the functor out of `Q(E)` defined by such data.
* `TauCeti.ExactStructure.QConstruction.mkNatTrans` and
  `TauCeti.ExactStructure.QConstruction.mkNatIso`: natural transformations and isomorphisms
  between functors out of `Q(E)`, from components natural with respect to inflations and
  reversed deflations.
* `TauCeti.ExactStructure.QConstruction.map`: the functor `Q(E) ⥤ Q(E')` induced by a
  conflation-exact functor.
* `TauCeti.ExactStructure.QConstruction.mapZeroObject`: the induced functor sends the object
  `mk E 0` of `Q(E)` given by the zero object of `C` to an object isomorphic to `mk E' 0`.
* `TauCeti.ExactStructure.QConstruction.mapNatIso`: the natural isomorphism of induced functors
  attached to a natural isomorphism of conflation-exact functors.

## Main results

* `TauCeti.ExactStructure.QConstruction.lift_map_ofInflation` and
  `TauCeti.ExactStructure.QConstruction.lift_map_ofDeflation`: the functor `lift F` has the
  prescribed values on inflations and on reversed deflations.
* `TauCeti.ExactStructure.QConstruction.functor_ext`: two functors out of `Q(E)` which agree on
  objects, on inflations and on reversed deflations are equal.
* `TauCeti.ExactStructure.QConstruction.map_id` and
  `TauCeti.ExactStructure.QConstruction.map_comp`: the induced functors are strictly functorial.
* `TauCeti.ExactStructure.QConstruction.faithful_map`: a faithful conflation-exact functor induces
  a faithful functor.
* `TauCeti.ExactStructure.QConstruction.exists_homMk_map_eq`: if `F` is fully faithful, preserves
  and reflects conflations, and its essential image is closed under admissible subobjects, then
  every Q-morphism from `F X` to an object `Y` of the essential image is given by a span
  `F X ↞ F M ↣ Y`.
* `TauCeti.ExactStructure.QConstruction.full_map_of_isClosedUnderSubobjects`: a fully faithful exact
  functor between abelian categories whose essential image is closed under subobjects induces a full
  functor.

## Implementation notes

The interface follows Mathlib's universal property of the homotopy category of a 2-truncated
simplicial set: `SSet.Truncated.HomotopyCategory.lift`, `mkNatTrans`, `mkNatIso` and
`functor_ext`. The relations are imposed for bicartesian squares. A pullback square of a
deflation along an inflation is bicartesian by
`TauCeti.ExactStructure.bicartesianSq_of_isPullback_of_isDeflation`, so the relations include
those of the squares by which `Q(E)` composes spans.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV, 6.1 and
  the proof of Proposition 6.2, pp. IV.53--IV.54.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits ZeroObject

universe v v' v'' u u' u''

namespace ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

section Lift

variable {D : Type u'} [Category.{v'} D]

variable (E D) in
/-- The data of a functor out of the Q-construction `Q(E)`: values `obj` on objects, covariant
values `mapInflation` on inflations and contravariant values `mapDeflation` on deflations. Both
assignments preserve identities and composites, and for every bicartesian square whose maps
`p : W ⟶ X` and `q : Y ⟶ Z` are deflations and whose maps `j : W ⟶ Y` and `i : X ⟶ Z` are
inflations, the two composites `obj X ⟶ obj Y` through `obj Z` and through `obj W` agree. -/
structure FunctorData where
  /-- The value on objects. -/
  obj : C → D
  /-- The covariant value on an inflation. -/
  mapInflation {X Y : C} (i : X ⟶ Y) : E.IsInflation i → (obj X ⟶ obj Y)
  /-- The contravariant value on a deflation. -/
  mapDeflation {X Y : C} (p : X ⟶ Y) : E.IsDeflation p → (obj Y ⟶ obj X)
  /-- The covariant value of an identity is the identity. -/
  mapInflation_id (X : C) : mapInflation (𝟙 X) (E.isInflation_id X) = 𝟙 (obj X)
  /-- The covariant value of a composite of inflations is the composite of their values. -/
  mapInflation_comp {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z) (hi : E.IsInflation i)
    (hj : E.IsInflation j) :
    mapInflation (i ≫ j) (E.isInflation_comp i j hi hj) = mapInflation i hi ≫ mapInflation j hj
  /-- The contravariant value of an identity is the identity. -/
  mapDeflation_id (X : C) : mapDeflation (𝟙 X) (E.isDeflation_id X) = 𝟙 (obj X)
  /-- The contravariant value of a composite of deflations is the composite of their values, in
  the opposite order. -/
  mapDeflation_comp {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z) (hp : E.IsDeflation p)
    (hq : E.IsDeflation q) :
    mapDeflation (p ≫ q) (E.isDeflation_comp p q hp hq) = mapDeflation q hq ≫ mapDeflation p hp
  /-- For a bicartesian square with deflations `p`, `q` and inflations `j`, `i`, the value of `i`
  followed by the value of `q` is the value of `p` followed by the value of `j`. -/
  mapInflation_comp_mapDeflation {W X Y Z : C} {p : W ⟶ X} {j : W ⟶ Y} {i : X ⟶ Z}
    {q : Y ⟶ Z} (hp : E.IsDeflation p) (hj : E.IsInflation j) (hi : E.IsInflation i)
    (hq : E.IsDeflation q) (sq : BicartesianSq p j i q) :
    mapInflation i hi ≫ mapDeflation q hq = mapDeflation p hp ≫ mapInflation j hj

attribute [simp] FunctorData.mapInflation_id FunctorData.mapInflation_comp
  FunctorData.mapDeflation_id FunctorData.mapDeflation_comp
attribute [reassoc] FunctorData.mapInflation_comp_mapDeflation

namespace FunctorData

variable (F : FunctorData E D)

/-- On an isomorphism `e`, the contravariant value followed by the covariant value is the
identity. The relation of the bicartesian square with sides `e`, `e`, `𝟙` and `𝟙` forces this. -/
@[reassoc (attr := simp)]
theorem mapDeflation_comp_mapInflation_of_isIso {X Y : C} (e : X ⟶ Y) [IsIso e] :
    F.mapDeflation e (E.isDeflation_of_isIso e) ≫ F.mapInflation e (E.isInflation_of_isIso e) =
      𝟙 (F.obj Y) := by
  rw [← F.mapInflation_comp_mapDeflation (E.isDeflation_of_isIso e) (E.isInflation_of_isIso e)
    (E.isInflation_id Y) (E.isDeflation_id Y)
    (.of_isPullback_isPushout (.of_horiz_isIso ⟨rfl⟩) (.of_horiz_isIso ⟨rfl⟩)),
    F.mapInflation_id, F.mapDeflation_id, Category.comp_id]

/-- On an isomorphism `e`, the covariant value followed by the contravariant value is the
identity. The relation of the bicartesian square with sides `𝟙`, `𝟙`, `e` and `e` forces this. -/
@[reassoc (attr := simp)]
theorem mapInflation_comp_mapDeflation_of_isIso {X Y : C} (e : X ⟶ Y) [IsIso e] :
    F.mapInflation e (E.isInflation_of_isIso e) ≫ F.mapDeflation e (E.isDeflation_of_isIso e) =
      𝟙 (F.obj X) := by
  rw [F.mapInflation_comp_mapDeflation (E.isDeflation_id X) (E.isInflation_id X)
    (E.isInflation_of_isIso e) (E.isDeflation_of_isIso e)
    (.of_isPullback_isPushout (.of_horiz_isIso ⟨rfl⟩) (.of_horiz_isIso ⟨rfl⟩)),
    F.mapInflation_id, F.mapDeflation_id, Category.comp_id]

end FunctorData

/-- **The universal property of the Q-construction.** The functor out of `Q(E)` defined by
functor data `F`: it sends the Q-morphism of a span `X ↞ M ↣ Y`, with deflation leg `p` and
inflation leg `i`, to `F.mapDeflation p ≫ F.mapInflation i`. -/
@[expose] noncomputable def lift (F : FunctorData E D) : E.QConstruction ⥤ D where
  obj Z := F.obj Z.obj
  map {Z W} := homLift (X := Z.obj) (Y := W.obj)
    (fun _ p hp i hi => F.mapDeflation p hp ≫ F.mapInflation i hi)
    fun _ _ e _ _ _ _ _ hp' _ hi' hpe hie => by
      subst hpe hie
      rw [F.mapDeflation_comp _ _ (E.isDeflation_of_isIso _) hp',
        F.mapInflation_comp _ _ (E.isInflation_of_isIso _) hi', Category.assoc,
        F.mapDeflation_comp_mapInflation_of_isIso_assoc]
  -- `homLift` reads a morphism `Z ⟶ W` as one `mk E Z.obj ⟶ mk E W.obj`. These objects are `Z`
  -- and `W` only up to unfolding `mk` and `obj`, so the spans and composites below are taken
  -- between them, and each goal is first restated there.
  map_id Z := by
    change homLift _ _ (𝟙 (mk E Z.obj)) = _
    rw [← homMk_id, homLift_homMk, F.mapDeflation_id, F.mapInflation_id, Category.comp_id]
  map_comp {Z₁ Z₂ Z₃} f g := by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := Z₁.obj) (Y := Z₂.obj) f
    obtain ⟨N, q, hq, j, hj, rfl⟩ := homMk_surjective (X := Z₂.obj) (Y := Z₃.obj) g
    have := MorphismProperty.HasPullbacks.hasPullback (P := E.deflations) i hq
    have sq := (IsPullback.of_hasPullback q i).flip
    have ha := E.isStableUnderBaseChange_deflations.of_isPullback sq.flip hq
    have hb := E.isInflation_of_isPullback sq.flip hi hq
    change homLift _ _ (homMk p hp i hi ≫ homMk q hq j hj) = _
    rw [homMk_comp_homMk hp hi hq hj sq, homLift_homMk, homLift_homMk, homLift_homMk,
      F.mapDeflation_comp _ _ ha hp, F.mapInflation_comp _ _ hb hj, Category.assoc,
      Category.assoc, F.mapInflation_comp_mapDeflation_assoc ha hb hi hq
        (E.bicartesianSq_of_isPullback_of_isDeflation hq sq.flip).flip]

variable (F : FunctorData E D)

/-- The functor `lift F` has the prescribed values on objects. -/
@[simp]
theorem lift_obj_mk (X : C) : (lift F).obj (mk E X) = F.obj X :=
  rfl

/-- The functor `lift F` sends the Q-morphism of a span to the contravariant value of its
deflation leg followed by the covariant value of its inflation leg. -/
@[simp]
theorem lift_map_homMk {X Y M : C} (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y)
    (hi : E.IsInflation i) :
    (lift F).map (homMk p hp i hi) = F.mapDeflation p hp ≫ F.mapInflation i hi :=
  homLift_homMk _ _ p hp i hi

/-- The functor `lift F` has the prescribed covariant value on the Q-morphism of an inflation. -/
@[simp]
theorem lift_map_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (lift F).map (ofInflation i hi) = F.mapInflation i hi := by
  rw [← homMk_id_left (E.isDeflation_id X), lift_map_homMk, F.mapDeflation_id, Category.id_comp]

/-- The functor `lift F` has the prescribed contravariant value on the reversed Q-morphism of a
deflation. -/
@[simp]
theorem lift_map_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    (lift F).map (ofDeflation p hp) = F.mapDeflation p hp := by
  rw [← homMk_id_right p hp (E.isInflation_id X), lift_map_homMk, F.mapInflation_id,
    Category.comp_id]

variable {G₁ G₂ : E.QConstruction ⥤ D}

section NatTrans

variable (φ : ∀ X : C, G₁.obj (mk E X) ⟶ G₂.obj (mk E X))
  (h_inflation : ∀ ⦃X Y : C⦄ (i : X ⟶ Y) (hi : E.IsInflation i),
    G₁.map (ofInflation i hi) ≫ φ Y = φ X ≫ G₂.map (ofInflation i hi))
  (h_deflation : ∀ ⦃X Y : C⦄ (p : X ⟶ Y) (hp : E.IsDeflation p),
    G₁.map (ofDeflation p hp) ≫ φ X = φ Y ≫ G₂.map (ofDeflation p hp))

/-- A natural transformation between functors out of the Q-construction, from components which
are natural with respect to the Q-morphisms of inflations and the reversed Q-morphisms of
deflations. -/
@[expose] noncomputable def mkNatTrans : G₁ ⟶ G₂ where
  app Z := φ Z.obj
  naturality Z W f := by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := Z.obj) (Y := W.obj) f
    -- Stated between `mk E Z.obj` and `mk E W.obj`, which are `Z` and `W` only up to
    -- unfolding, so that rewriting sees the composite of the normal form.
    have h : G₁.map (homMk p hp i hi) ≫ φ W.obj = φ Z.obj ≫ G₂.map (homMk p hp i hi) := by
      rw [← ofDeflation_comp_ofInflation, G₁.map_comp, G₂.map_comp, Category.assoc,
        h_inflation i hi, ← Category.assoc, h_deflation p hp, Category.assoc]
    exact h

/-- The component of `mkNatTrans φ h_inflation h_deflation` at `mk E X` is `φ X`. -/
@[simp]
theorem mkNatTrans_app_mk (X : C) : (mkNatTrans φ h_inflation h_deflation).app (mk E X) = φ X :=
  rfl

end NatTrans

section NatIso

variable (φ : ∀ X : C, G₁.obj (mk E X) ≅ G₂.obj (mk E X))
  (h_inflation : ∀ ⦃X Y : C⦄ (i : X ⟶ Y) (hi : E.IsInflation i),
    G₁.map (ofInflation i hi) ≫ (φ Y).hom = (φ X).hom ≫ G₂.map (ofInflation i hi))
  (h_deflation : ∀ ⦃X Y : C⦄ (p : X ⟶ Y) (hp : E.IsDeflation p),
    G₁.map (ofDeflation p hp) ≫ (φ X).hom = (φ Y).hom ≫ G₂.map (ofDeflation p hp))

/-- A natural isomorphism between functors out of the Q-construction, from isomorphisms which are
natural with respect to the Q-morphisms of inflations and the reversed Q-morphisms of
deflations. -/
@[expose] noncomputable def mkNatIso : G₁ ≅ G₂ :=
  NatIso.ofComponents (fun Z => φ Z.obj)
    fun f => (mkNatTrans (fun X => (φ X).hom) h_inflation h_deflation).naturality f

/-- The component of `mkNatIso φ h_inflation h_deflation` at `mk E X` is `φ X`. -/
@[simp]
theorem mkNatIso_hom_app_mk (X : C) :
    (mkNatIso φ h_inflation h_deflation).hom.app (mk E X) = (φ X).hom :=
  rfl

/-- The inverse component of `mkNatIso φ h_inflation h_deflation` at `mk E X` is the inverse of
`φ X`. -/
@[simp]
theorem mkNatIso_inv_app_mk (X : C) :
    (mkNatIso φ h_inflation h_deflation).inv.app (mk E X) = (φ X).inv :=
  rfl

end NatIso

/-- **Uniqueness in the universal property of the Q-construction.** Two functors out of `Q(E)`
which agree on objects, on the Q-morphisms of inflations and on the reversed Q-morphisms of
deflations are equal. -/
theorem functor_ext (h_obj : ∀ X : C, G₁.obj (mk E X) = G₂.obj (mk E X))
    (h_inflation : ∀ ⦃X Y : C⦄ (i : X ⟶ Y) (hi : E.IsInflation i),
      G₁.map (ofInflation i hi) =
        eqToHom (h_obj X) ≫ G₂.map (ofInflation i hi) ≫ eqToHom (h_obj Y).symm)
    (h_deflation : ∀ ⦃X Y : C⦄ (p : X ⟶ Y) (hp : E.IsDeflation p),
      G₁.map (ofDeflation p hp) =
        eqToHom (h_obj Y) ≫ G₂.map (ofDeflation p hp) ≫ eqToHom (h_obj X).symm) :
    G₁ = G₂ :=
  Functor.ext_of_iso
    (mkNatIso (fun X => eqToIso (h_obj X)) (fun _ _ i hi => by simp [h_inflation i hi])
      fun _ _ p hp => by simp [h_deflation p hp])
    (fun Z => h_obj Z.obj) fun _ => rfl

end Lift

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- **Functoriality of the Q-construction.** The functor `Q(E) ⥤ Q(E')` induced by a
conflation-exact functor `F`: it sends the Q-morphism of a span `X ↞ M ↣ Y` to the Q-morphism of
the image span `F X ↞ F M ↣ F Y`. -/
@[expose] noncomputable def map (hF : E.IsConflationExact E' F) :
    E.QConstruction ⥤ E'.QConstruction :=
  lift
    { obj X := mk E' (F.obj X)
      mapInflation i hi := ofInflation (F.map i) (hF.map_isInflation hi)
      mapDeflation p hp := ofDeflation (F.map p) (hF.map_isDeflation hp)
      mapInflation_id X := by simp
      mapInflation_comp i j hi hj := by rw [← ofInflation_comp, ofInflation_inj, F.map_comp]
      mapDeflation_id X := by simp
      mapDeflation_comp p q hp hq := by rw [← ofDeflation_comp, ofDeflation_inj, F.map_comp]
      mapInflation_comp_mapDeflation _ _ hi hq sq :=
        ofInflation_comp_ofDeflation (hF.map_isInflation hi) (hF.map_isDeflation hq)
          (hF.map_isPullback hq sq.toIsPullback.flip).flip }

variable (hF : E.IsConflationExact E' F)

/-- The induced functor sends the object `mk E X` to `mk E' (F.obj X)`. -/
@[simp]
theorem map_obj_mk (X : C) : (map hF).obj (mk E X) = mk E' (F.obj X) :=
  rfl

/-- The induced functor sends the Q-morphism of a span to the Q-morphism of its image span. -/
@[simp]
theorem map_map_homMk {X Y M : C} (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y)
    (hi : E.IsInflation i) :
    (map hF).map (homMk p hp i hi) =
      homMk (F.map p) (hF.map_isDeflation hp) (F.map i) (hF.map_isInflation hi) :=
  (lift_map_homMk _ p hp i hi).trans (ofDeflation_comp_ofInflation _ _)

/-- The induced functor sends the Q-morphism of an inflation `i` to that of `F.map i`. -/
@[simp]
theorem map_map_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (map hF).map (ofInflation i hi) = ofInflation (F.map i) (hF.map_isInflation hi) :=
  lift_map_ofInflation _ i hi

/-- The induced functor sends the reversed Q-morphism of a deflation `p` to that of `F.map p`. -/
@[simp]
theorem map_map_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    (map hF).map (ofDeflation p hp) = ofDeflation (F.map p) (hF.map_isDeflation hp) :=
  lift_map_ofDeflation _ p hp

/-- The induced functor sends the object `mk E 0` of `Q(E)`, given by the zero object of `C`, to an
object isomorphic to `mk E' 0`, by the Q-isomorphism of `F.mapZeroObject : F 0 ≅ 0`. These objects
need not be zero objects of `Q(E)` and `Q(E')`. -/
noncomputable def mapZeroObject : (map hF).obj (mk E 0) ≅ mk E' 0 :=
  ofIso F.mapZeroObject

/-- The Q-isomorphism `mapZeroObject hF` is the Q-morphism of the inflation
`F.mapZeroObject.hom`. -/
@[simp]
theorem mapZeroObject_hom :
    (mapZeroObject hF).hom = ofInflation F.mapZeroObject.hom (E'.isInflation_of_isIso _) :=
  ofIso_hom _

/-- The inverse of `mapZeroObject hF` is the Q-morphism of the inflation
`F.mapZeroObject.inv`. -/
@[simp]
theorem mapZeroObject_inv :
    (mapZeroObject hF).inv = ofInflation F.mapZeroObject.inv (E'.isInflation_of_isIso _) :=
  ofIso_inv _

variable (E) in
/-- The identity functor induces the identity of the Q-construction. -/
@[simp]
theorem map_id : map (IsConflationExact.id (E := E)) = 𝟭 E.QConstruction :=
  Functor.ext_of_iso (mkNatIso (fun X => Iso.refl (mk E X)) (by simp) (by simp)) (fun _ => rfl)
    fun _ => rfl

/-- The functor induced by a composite of conflation-exact functors is the composite of the
induced functors. -/
theorem map_comp {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
    [HasBinaryBiproducts K] {E'' : ExactStructure K} {G : D ⥤ K} [G.Additive]
    (hG : E'.IsConflationExact E'' G) : map (hF.comp hG) = map hF ⋙ map hG :=
  Functor.ext_of_iso (mkNatIso (fun X => Iso.refl (mk E'' (G.obj (F.obj X)))) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

/-- If `F ⋙ G = H`, then the functor induced by `H` is the composite of those induced by `F` and
`G`. This form of `map_comp` applies when `H` is not literally a composite. -/
theorem map_eq_map_comp_map {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
    [HasBinaryBiproducts K] {E'' : ExactStructure K} {G : D ⥤ K} [G.Additive] {H : C ⥤ K}
    [H.Additive] (h : F ⋙ G = H) (hG : E'.IsConflationExact E'' G)
    (hH : E.IsConflationExact E'' H) : map hH = map hF ⋙ map hG := by
  subst h
  exact map_comp hF hG

/-- A faithful conflation-exact functor induces a faithful functor on Q-constructions. -/
instance faithful_map [F.Faithful] : (map hF).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) f
    obtain ⟨N, q, hq, j, hj, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) g
    obtain ⟨e, h₁, h₂⟩ := homMk_eq_homMk_iff.1
      ((map_map_homMk hF p hp i hi).symm.trans (h.trans (map_map_homMk hF q hq j hj)))
    obtain ⟨u, hu, hui⟩ := hF.exists_map_eq_of_comp_map_eq hj h₂
    obtain ⟨v, -, hvj⟩ := hF.exists_map_eq_of_comp_map_eq (i := j) hi (e := e.inv) (by simp [← h₂])
    have := hi.mono
    have := hj.mono
    exact homMk_eq_homMk_iff.2 ⟨⟨u, v, (cancel_mono i).1 (by simp [hvj, hui]),
      (cancel_mono j).1 (by simp [hvj, hui])⟩, F.map_injective (by simp [hu, h₁]), hui⟩

/-- Let `F` be a fully faithful functor which preserves and reflects conflations, and whose
essential image is closed under admissible subobjects. Then every Q-morphism `F X ⟶ Y` to an object
`Y` of the essential image is represented by a span `F X ↞ F M ↣ Y` whose deflation is the image of
a deflation `M ↠ X`. -/
theorem exists_homMk_map_eq [F.Full] [F.Faithful] (hF' : E.ReflectsConflations E' F)
    (hsub : ∀ {S : ShortComplex D}, E'.Conflation S → F.essImage S.X₂ → F.essImage S.X₁)
    {X : C} {Y : D} (hY : F.essImage Y) (f : mk E' (F.obj X) ⟶ mk E' Y) :
    ∃ (M : C) (p : M ⟶ X) (hp : E.IsDeflation p) (i : F.obj M ⟶ Y) (hi : E'.IsInflation i),
      homMk (F.map p) (hF.map_isDeflation hp) i hi = f := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  obtain ⟨Z, q, w, hS⟩ := (ConflationClass.isInflation_iff E'.toConflationClass _).1 hi
  obtain ⟨M', ⟨e⟩⟩ := hsub hS hY
  have hp' : E'.IsDeflation (F.map (F.preimage (e.hom ≫ p))) := by
    rw [F.map_preimage]
    exact E'.isDeflation_comp _ _ (E'.isDeflation_of_isIso _) hp
  exact ⟨M', F.preimage (e.hom ≫ p),
    hF'.isDeflation_of_isDeflation_map hp' fun _ hS ↦ hsub hS (F.obj_mem_essImage _), e.hom ≫ i,
    E'.isInflation_comp _ _ (E'.isInflation_of_isIso _) hi, homMk_eq_homMk_iff.2 ⟨e, by simp, rfl⟩⟩

/-- A fully faithful exact functor between abelian categories whose essential image is closed under
subobjects induces a full functor on Q-constructions. -/
instance full_map_of_isClosedUnderSubobjects {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] {F : B ⥤ A} [F.Additive]
    (hF : (abelian B).IsConflationExact (abelian A) F)
    [F.Full] [F.Faithful] [F.essImage.IsClosedUnderSubobjects] : (map hF).Full where
  map_surjective {X Y} f := by
    obtain ⟨X, rfl⟩ := mk_surjective _ X
    obtain ⟨Y, rfl⟩ := mk_surjective _ Y
    -- By `map_obj_mk`, which is `rfl`, `f` is a Q-morphism from `F X` to `F Y`.
    obtain ⟨M, p, hp, i, hi, rfl⟩ := exists_homMk_map_eq (X := X) (Y := F.obj Y) hF
      (reflectsConflations_abelian_of_faithful F)
      (fun hS ↦ F.essImage.prop_X₁_of_shortExact ((abelian_conflation _).1 hS))
      (F.obj_mem_essImage Y) f
    have := (abelian_isInflation_iff i).1 hi
    have : Mono (F.preimage i) := F.mono_of_mono_map (by rwa [F.map_preimage])
    exact ⟨homMk p hp (F.preimage i) ((abelian_isInflation_iff _).2 this),
      (map_map_homMk hF p hp _ _).trans (homMk_eq_homMk_iff.2 ⟨Iso.refl _, by simp, by simp⟩)⟩

variable {G : C ⥤ D} [G.Additive] (hG : E.IsConflationExact E' G) (e : F ≅ G)

/-- A natural isomorphism `e : F ≅ G` of conflation-exact functors induces a natural isomorphism
of the induced functors on Q-constructions, whose component at `X` is the Q-isomorphism
`ofIso (e.app X)`. -/
noncomputable def mapNatIso : map hF ≅ map hG :=
  mkNatIso (fun X => ofIso (e.app X))
    -- Each square is first proved between the objects `mk E' (F.obj X)` and `mk E' (G.obj X)`,
    -- to which those of `map hF` and `map hG` reduce only by unfolding.
    (fun X Y i hi => by
      have h : ofInflation (F.map i) (hF.map_isInflation hi) ≫ (ofIso (e.app Y)).hom =
          (ofIso (e.app X)).hom ≫ ofInflation (G.map i) (hG.map_isInflation hi) := by
        simp only [ofIso_hom, Iso.app_hom, ← ofInflation_comp, NatTrans.naturality]
      rw [map_map_ofInflation, map_map_ofInflation]
      exact h)
    fun X Y p hp => by
      have h : ofDeflation (F.map p) (hF.map_isDeflation hp) ≫ (ofIso (e.app X)).hom =
          (ofIso (e.app Y)).hom ≫ ofDeflation (G.map p) (hG.map_isDeflation hp) := by
        simp only [← ofDeflation_inv, Iso.app_inv, ← ofDeflation_comp, NatTrans.naturality]
      rw [map_map_ofDeflation, map_map_ofDeflation]
      exact h

/-- The component of `mapNatIso hF hG e` at `mk E X` is the Q-morphism of the inflation
`e.hom.app X`. -/
@[simp]
theorem mapNatIso_hom_app_mk (X : C) :
    (mapNatIso hF hG e).hom.app (mk E X) =
      ofInflation (e.hom.app X) (E'.isInflation_of_isIso _) :=
  ofIso_hom _

/-- The inverse component of `mapNatIso hF hG e` at `mk E X` is the Q-morphism of the inflation
`e.inv.app X`. -/
@[simp]
theorem mapNatIso_inv_app_mk (X : C) :
    (mapNatIso hF hG e).inv.app (mk E X) =
      ofInflation (e.inv.app X) (E'.isInflation_of_isIso _) :=
  ofIso_inv _

end Map

end ExactStructure.QConstruction

end TauCeti
