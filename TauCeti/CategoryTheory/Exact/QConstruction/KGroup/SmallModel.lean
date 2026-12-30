/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Equivalence
public import TauCeti.CategoryTheory.Exact.SmallModel

/-!
# The K-groups of an essentially small exact category

Many exact categories, such as the finitely generated projective modules over a ring in `Type w`,
are essentially `w`-small without being small, and their Q-construction lives in too large a
universe. The K-groups `E.SmallKGroup n` of an essentially `w`-small exact category `E` are those of
its small exact model `TauCeti.SmallExactModel.ofEssentiallySmall E`, and lie in `Type w`.
Likewise `E.smallClassifyingSpaceQ` and `E.SmallKTheorySpace` are the classifying space `BQ` and the
K-theory space `Ω BQ` of the model.

These types are abbreviations, so the results on K-groups of small exact categories apply to them
directly: for example `TauCeti.ExactStructure.homotopyGroupKTheorySpaceMulEquiv` identifies the
homotopy groups of `E.SmallKTheorySpace` with the groups `E.SmallKGroup n`. The maps between them
are instances of the constructions for exact equivalences in
`TauCeti/CategoryTheory/Exact/QConstruction/KGroup/Equivalence.lean`:

* `SmallKGroup.map hF n` is the map of a conflation-exact functor `F`, between exact categories in
  arbitrary universes. It is functorial and invariant under isomorphisms of functors.
* `SmallKGroup.equivOfModel M n` identifies `E.SmallKGroup n` with the K-group of any other small
  exact model `M`. These identifications are natural and compatible with the comparisons of the
  models, so the K-groups do not depend on the model.
* `SmallKGroup.mapEquiv h n` is the isomorphism induced by an exact equivalence `h`.
* `SmallKGroup.exactK0MulEquiv E` identifies the Grothendieck group `ExactK0 E` with
  `E.SmallKGroup 0`, naturally in conflation-exact functors.

## Main definitions

* `TauCeti.ExactStructure.smallClassifyingSpaceQ`, `TauCeti.ExactStructure.SmallKTheorySpace`,
  `TauCeti.ExactStructure.SmallKGroup`: the classifying space `BQ(E)`, the K-theory space and the
  K-groups of an essentially small exact category.
* `TauCeti.ExactStructure.SmallKGroup.map`: the map of K-groups of a conflation-exact functor.
* `TauCeti.ExactStructure.SmallKGroup.equivOfModel`: independence of the model.
* `TauCeti.ExactStructure.SmallKGroup.mapEquiv`: the isomorphism of K-groups of an exact
  equivalence between essentially small exact categories in arbitrary universes.
* `TauCeti.ExactStructure.SmallKGroup.exactK0MulEquiv`: `K₀` is the Grothendieck group.

## Main results

* `TauCeti.ExactStructure.SmallKGroup.map_id`, `TauCeti.ExactStructure.SmallKGroup.map_comp`,
  `TauCeti.ExactStructure.SmallKGroup.map_eq_of_iso`: functoriality and invariance under
  isomorphism.
* `TauCeti.ExactStructure.SmallKGroup.equivOfModel_symm_trans_equivOfModel`,
  `TauCeti.ExactStructure.SmallKGroup.kGroupMap_equivOfModel`: the cocycle law and naturality of
  the identifications with the K-groups of small exact models.
* `TauCeti.ExactStructure.subsingleton_smallKGroup`: the K-groups of a zero exact category vanish.
* `TauCeti.ExactStructure.SmallKGroup.map_eq_one_of_isZero`: a functor whose values are zero objects
  induces the trivial maps.
* `TauCeti.ExactStructure.SmallKGroup.map_exactK0MulEquiv`: naturality in degree zero.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Definition 6.3.1 and the
  surrounding remark, p. IV.55.
-/

public section

open CategoryTheory Limits

universe w v v' v'' v₃ u u' u'' u₃

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

variable (E : ExactStructure C) [EssentiallySmall.{w} C] {E' : ExactStructure D}
  [EssentiallySmall.{w} D] {E'' : ExactStructure K} [EssentiallySmall.{w} K]

/-- **The classifying space `BQ(E)` of an essentially small exact category**: that of its small
exact model `TauCeti.SmallExactModel.ofEssentiallySmall E`. For any other small exact model `M`, it
is homotopy equivalent to `M.exactStructure.classifyingSpaceQ` by
`TauCeti.ExactEquiv.classifyingSpaceQCompare`. -/
noncomputable abbrev smallClassifyingSpaceQ : TopCat.{w} :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.classifyingSpaceQ

/-- **The K-theory space of an essentially small exact category**: the loop space of
`E.smallClassifyingSpaceQ` at the vertex of the zero object. -/
abbrev SmallKTheorySpace : Type w :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.KTheorySpace

/-- **The K-groups of an essentially small exact category** `E`: those of its small exact model
`TauCeti.SmallExactModel.ofEssentiallySmall E`. By `SmallKGroup.equivOfModel`, every small exact
model has the same K-groups. -/
abbrev SmallKGroup (n : ℕ) : Type w :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.KGroup n

/-- **The K-groups of a zero exact category vanish**, for an essentially small exact category. -/
theorem subsingleton_smallKGroup (h : ∀ X : C, IsZero X) (n : ℕ) :
    Subsingleton (E.SmallKGroup.{w} n) :=
  let M := SmallExactModel.ofEssentiallySmall.{w} E
  M.exactStructure.subsingleton_kGroup
    (fun Y ↦ .of_full_of_faithful_of_isZero M.exactEquiv.equiv.inverse Y (h _)) n

variable {E}

namespace SmallKGroup

/-! ### Conflation-exact functors -/

section Map

variable {F G : C ⥤ D} {H : D ⥤ K} [F.Additive] [G.Additive] [H.Additive]

/-- **The map of K-groups of a conflation-exact functor** between essentially small exact
categories. -/
noncomputable def map (hF : E.IsConflationExact E' F) (n : ℕ) :
    E.SmallKGroup n →* E'.SmallKGroup n :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupMap
    (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv hF n

/-- The map of K-groups of `F` is that of `F` transported to the small exact models. -/
theorem map_def (hF : E.IsConflationExact E' F) (n : ℕ) :
    map.{w} hF n = (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupMap
      (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv hF n :=
  (rfl)

variable (E) in
/-- The identity functor induces the identity of the K-groups. -/
@[simp]
theorem map_id (n : ℕ) :
    map.{w} (IsConflationExact.id (E := E)) n = MonoidHom.id (E.SmallKGroup n) := by
  rw [map_def, ExactEquiv.kGroupMap_id]

/-- **Functoriality.** A composite of conflation-exact functors induces the composite of the maps
of K-groups. -/
theorem map_comp (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) (n : ℕ) :
    map.{w} (hF.comp hH) n = (map hH n).comp (map hF n) := by
  simp only [map_def]
  exact ExactEquiv.kGroupMap_comp _ _ _ hF hH n

/-- **Isomorphic conflation-exact functors induce the same map of K-groups.** -/
theorem map_eq_of_iso (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G)
    (n : ℕ) : map.{w} hF n = map hG n := by
  simp only [map_def]
  exact ExactEquiv.kGroupMap_eq_of_iso _ _ hF hG α n

/-- Replacing the exact structures by equal ones does not change whether a functor induces
bijections of K-groups. An equality of exact structures cannot be rewritten in `map hF n`, because
the type of `hF` depends on them. -/
theorem map_bijective_congr {E₁ : ExactStructure C} {E₁' : ExactStructure D} (h : E = E₁)
    (h' : E' = E₁') (hF : E.IsConflationExact E' F) (hF₁ : E₁.IsConflationExact E₁' F) (n : ℕ) :
    Function.Bijective (map.{w} hF n) ↔ Function.Bijective (map.{w} hF₁ n) := by
  subst h h'
  rfl

/-- **A functor whose values are zero objects induces the trivial maps of K-groups.** -/
theorem map_eq_one_of_isZero (hF : E.IsConflationExact E' F) (h : ∀ X, IsZero (F.obj X)) (n : ℕ) :
    map.{w} hF n = 1 := by
  rw [map_def, ExactEquiv.kGroupMap_def]
  exact KGroup.map_eq_one_of_isZero _ (fun _ ↦
    (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv.equiv.functor.map_isZero (h _)) n

/-- **Commuting squares.** A square of conflation-exact functors that commutes up to a natural
isomorphism gives a commuting square of maps of K-groups. -/
theorem map_square {D' : Type u₃} [Category.{v₃} D'] [Preadditive D'] [HasZeroObject D']
    [HasBinaryBiproducts D'] [EssentiallySmall.{w} D'] {E₃ : ExactStructure D'} {F' : C ⥤ D'}
    {H' : D' ⥤ K} [F'.Additive] [H'.Additive] (hF : E.IsConflationExact E' F)
    (hH : E'.IsConflationExact E'' H) (hF' : E.IsConflationExact E₃ F')
    (hH' : E₃.IsConflationExact E'' H') (α : F ⋙ H ≅ F' ⋙ H') (n : ℕ) :
    (map.{w} hH n).comp (map hF n) = (map hH' n).comp (map hF' n) := by
  rw [← map_comp, ← map_comp, map_eq_of_iso (hF.comp hH) (hF'.comp hH') α]

/-- The map of K-groups of `F` sends the loop class of `X` to the loop class of `F X`. -/
@[simp]
theorem map_loopClass (hF : E.IsConflationExact E' F) (X : C) :
    map.{w} hF 0 ((SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.loopClass
        ((SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.equiv.functor.obj X)) =
      (SmallExactModel.ofEssentiallySmall.{w} E').exactStructure.loopClass
        ((SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv.equiv.functor.obj (F.obj X)) := by
  rw [map_def, ExactEquiv.kGroupMap_loopClass]

end Map

/-! ### Independence of the model -/

section Model

/-- **Independence of the model.** The K-groups of an essentially small exact category are those of
any small exact model `M`. -/
noncomputable def equivOfModel (M : SmallExactModel.{w} E) (n : ℕ) :
    E.SmallKGroup n ≃* M.exactStructure.KGroup n :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupCompare M.exactEquiv n

/-- The identification with the K-groups of `M` is the comparison of the two small exact models. -/
theorem equivOfModel_def (M : SmallExactModel.{w} E) (n : ℕ) :
    equivOfModel M n =
      (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupCompare M.exactEquiv n :=
  (rfl)

variable (E) in
/-- For the model that defines the K-groups, the identification is the identity. -/
@[simp]
theorem equivOfModel_ofEssentiallySmall (n : ℕ) :
    equivOfModel (SmallExactModel.ofEssentiallySmall.{w} E) n = MulEquiv.refl _ := by
  rw [equivOfModel_def, ExactEquiv.kGroupCompare_self]

/-- The identification with `K₀` of `M` sends the loop class of `X` to the loop class of the image
of `X` in `M`. -/
@[simp]
theorem equivOfModel_loopClass (M : SmallExactModel.{w} E) (X : C) :
    equivOfModel M 0 ((SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.loopClass
        ((SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.equiv.functor.obj X)) =
      M.exactStructure.loopClass (M.exactEquiv.equiv.functor.obj X) := by
  rw [equivOfModel_def, ExactEquiv.kGroupCompare_loopClass]

/-- **The cocycle law.** The identifications with the K-groups of two small exact models differ by
the comparison of the models. -/
@[simp]
theorem equivOfModel_symm_trans_equivOfModel (M M' : SmallExactModel.{w} E) (n : ℕ) :
    (equivOfModel M n).symm.trans (equivOfModel M' n) =
      M.exactEquiv.kGroupCompare M'.exactEquiv n := by
  rw [equivOfModel_def, equivOfModel_def, ExactEquiv.kGroupCompare_symm,
    ExactEquiv.kGroupCompare_trans]

/-- **Naturality in conflation-exact functors.** The identifications with the K-groups of small
exact models carry the map of K-groups of `F` to its transported map. -/
theorem kGroupMap_equivOfModel {F : C ⥤ D} [F.Additive] (M : SmallExactModel.{w} E)
    (M' : SmallExactModel.{w} E') (hF : E.IsConflationExact E' F) (n : ℕ) (x : E.SmallKGroup n) :
    M.exactEquiv.kGroupMap M'.exactEquiv hF n (equivOfModel M n x) =
      equivOfModel M' n (map hF n x) := by
  rw [equivOfModel_def, equivOfModel_def, map_def]
  exact ExactEquiv.kGroupMap_kGroupCompare _ _ _ _ hF n x

end Model

/-! ### Exact equivalences -/

section MapEquiv

/-- **Exact equivalences induce isomorphisms of K-groups**, for essentially small exact categories
in arbitrary universes. -/
noncomputable def mapEquiv (h : ExactEquiv E E') (n : ℕ) :
    E.SmallKGroup n ≃* E'.SmallKGroup n :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupMapEquiv
    (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv h n

/-- The isomorphism of K-groups of `h` is that of `h` transported to the small exact models. -/
theorem mapEquiv_def (h : ExactEquiv E E') (n : ℕ) :
    mapEquiv.{w} h n = (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupMapEquiv
      (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv h n :=
  (rfl)

/-- The isomorphism of K-groups of an exact equivalence is the map induced by its functor. -/
@[simp]
theorem mapEquiv_apply (h : ExactEquiv E E') (n : ℕ) (x : E.SmallKGroup n) :
    mapEquiv h n x = map h.isConflationExact n x := by
  rw [mapEquiv_def, map_def, ExactEquiv.kGroupMapEquiv_apply]

/-- The inverse of the isomorphism of K-groups of an exact equivalence is the isomorphism of its
inverse. -/
@[simp]
theorem mapEquiv_symm (h : ExactEquiv E E') (n : ℕ) :
    (mapEquiv h n).symm = mapEquiv.{w} h.symm n := by
  rw [mapEquiv_def, mapEquiv_def, ExactEquiv.kGroupMapEquiv_symm]

variable (E) in
/-- The identity exact equivalence induces the identity of the K-groups. -/
@[simp]
theorem mapEquiv_refl (n : ℕ) :
    mapEquiv.{w} (ExactEquiv.refl E) n = MulEquiv.refl (E.SmallKGroup n) := by
  rw [mapEquiv_def, ExactEquiv.kGroupMapEquiv_refl, ExactEquiv.kGroupCompare_self]

/-- A composite of exact equivalences induces the composite isomorphism of K-groups. -/
theorem mapEquiv_trans (h : ExactEquiv E E') (h' : ExactEquiv E' E'') (n : ℕ) :
    mapEquiv.{w} (h.trans h') n = (mapEquiv h n).trans (mapEquiv h' n) := by
  simp only [mapEquiv_def]
  exact ExactEquiv.kGroupMapEquiv_trans _ _ _ h h' n

end MapEquiv

/-! ### The Grothendieck group -/

section KZero

variable (E) in
/-- **`K₀` of an essentially small exact category is its Grothendieck group.** -/
noncomputable def exactK0MulEquiv : Multiplicative (ExactK0.{w} E) ≃* E.SmallKGroup 0 :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.exactK0MulEquivKGroup

variable (E) in
/-- The identification of `K₀` with the Grothendieck group is that of the small exact model. -/
theorem exactK0MulEquiv_def :
    exactK0MulEquiv.{w} E =
      (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.exactK0MulEquivKGroup :=
  (rfl)

/-- The class of `X` corresponds to the loop class of `X`. -/
@[simp]
theorem exactK0MulEquiv_ofAdd_of (X : C) :
    exactK0MulEquiv E (Multiplicative.ofAdd (ExactK0.of X : ExactK0.{w} E)) =
      (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.loopClass
        ((SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.equiv.functor.obj X) := by
  rw [exactK0MulEquiv_def, ExactEquiv.exactK0MulEquivKGroup_ofAdd_of]

/-- The loop class of `X` corresponds to the class of `X`. -/
@[simp]
theorem exactK0MulEquiv_symm_loopClass (X : C) :
    (exactK0MulEquiv E).symm
        ((SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.loopClass
          ((SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.equiv.functor.obj X)) =
      Multiplicative.ofAdd (ExactK0.of X : ExactK0.{w} E) := by
  rw [exactK0MulEquiv_def, ExactEquiv.exactK0MulEquivKGroup_symm_loopClass]

/-- **Naturality in degree zero.** The identifications of `K₀` with the Grothendieck groups carry
the map `[X] ↦ [F X]` to the map of K-groups of `F`. -/
@[simp]
theorem map_exactK0MulEquiv {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (x : ExactK0.{w} E) :
    map hF 0 (exactK0MulEquiv E (Multiplicative.ofAdd x)) =
      exactK0MulEquiv E' (Multiplicative.ofAdd (ExactK0.map.{w, w} F hF x)) := by
  rw [map_def, exactK0MulEquiv_def, exactK0MulEquiv_def,
    ExactEquiv.kGroupMap_exactK0MulEquivKGroup]

/-- The identification with the Grothendieck group is compatible with the change of model. -/
@[simp]
theorem equivOfModel_exactK0MulEquiv (M : SmallExactModel.{w} E)
    (x : Multiplicative (ExactK0.{w} E)) :
    equivOfModel M 0 (exactK0MulEquiv E x) = M.exactEquiv.exactK0MulEquivKGroup x := by
  rw [equivOfModel_def, exactK0MulEquiv_def, ExactEquiv.kGroupCompare_exactK0MulEquivKGroup]

end KZero

end SmallKGroup

end TauCeti.ExactStructure
