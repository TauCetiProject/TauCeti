/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.Equivalence
public import TauCeti.CategoryTheory.Exact.QConstruction.KZero

/-!
# K-groups and exact equivalences

An exact equivalence `h : E ≃ E'` between exact categories in the same universes induces
isomorphisms `K_n(E) ≃* K_n(E')` (`TauCeti.ExactEquiv.kGroupEquiv`).

The classifying space `BQ(E)` and the K-groups live in the universes of `E`, and maps of K-groups
are defined between exact categories in the same universes. To compute with an exact category `E` in
other universes, one replaces it by an exact category `E₁` along an exact equivalence `e : E ≃ E₁`.
This file shows that the result does not depend on the replacement. Let `e : E ≃ E₁` and
`f : E' ≃ E₁'` be exact equivalences, where `E₁` and `E₁'` are in the same universes, while `E` and
`E'` are in arbitrary ones.

* A conflation-exact functor `F` from `E` to `E'` induces a homomorphism
  `e.kGroupMap f hF n : K_n(E₁) →* K_n(E₁')`, that of the transported functor
  `e.equiv.inverse ⋙ F ⋙ f.equiv.functor`. It is functorial in `F` and depends only on the
  isomorphism class of `F`.
* Two replacements `e : E ≃ E₁` and `e' : E ≃ E₂` of the same exact category are compared by
  `e.kGroupCompare e' n : K_n(E₁) ≃* K_n(E₂)`. The comparisons satisfy the identity and cocycle laws
  and are natural in conflation-exact functors.
* An exact equivalence `h : E ≃ E'` induces an isomorphism
  `e.kGroupMapEquiv f h n : K_n(E₁) ≃* K_n(E₁')`; the comparison is the case where `h` is the
  identity.
* In degree zero, `e.exactK0MulEquivKGroup` identifies the Grothendieck group `ExactK0 E` with
  `K₀(E₁)`, naturally in conflation-exact functors and compatibly with the comparisons.

The same holds for the classifying spaces `BQ(E₁)`, up to homotopy: the comparison is the homotopy
equivalence `e.classifyingSpaceQCompare e'`.

## Main definitions

* `TauCeti.ExactEquiv.kGroupEquiv`: the isomorphism of K-groups of an exact equivalence.
* `TauCeti.ExactEquiv.kGroupMap`: the map of K-groups of a conflation-exact functor, transported
  along exact equivalences.
* `TauCeti.ExactEquiv.kGroupCompare` and `TauCeti.ExactEquiv.classifyingSpaceQCompare`: the
  comparison of two exact categories equivalent to the same one.
* `TauCeti.ExactEquiv.kGroupMapEquiv`: the isomorphism of K-groups of an exact equivalence,
  transported along exact equivalences.
* `TauCeti.ExactEquiv.exactK0MulEquivKGroup`: the comparison with the Grothendieck group.

## Main results

* `TauCeti.ExactEquiv.kGroupMap_id`, `TauCeti.ExactEquiv.kGroupMap_comp`,
  `TauCeti.ExactEquiv.kGroupMap_eq_of_iso`: functoriality and invariance under isomorphism.
* `TauCeti.ExactEquiv.kGroupMap_square`: squares of functors that commute up to isomorphism.
* `TauCeti.ExactEquiv.kGroupCompare_trans`: the cocycle law.
* `TauCeti.ExactEquiv.kGroupMap_kGroupCompare`: naturality of the comparison.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Definition 6.3.1 and the
  surrounding remark, p. IV.55.
-/

public section

open CategoryTheory Limits TauCeti.ExactStructure

universe w w' v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

namespace TauCeti.ExactEquiv

/-! ### Exact equivalences in the same universes -/

section KGroupEquiv

variable {C D K : Type u}
  [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [Category.{v} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
  {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}

/-- **Exact equivalences induce isomorphisms of K-groups.** The isomorphism is the map of K-groups
of the functor of `h`, and its inverse is that of the inverse functor. -/
noncomputable def kGroupEquiv (h : ExactEquiv E E') (n : ℕ) : E.KGroup n ≃* E'.KGroup n :=
  (KGroup.map h.isConflationExact n).toMulEquiv (KGroup.map h.inverse_isConflationExact n)
    (by rw [← KGroup.map_comp, KGroup.map_eq_of_iso _ IsConflationExact.id h.equiv.unitIso.symm,
      KGroup.map_id])
    (by rw [← KGroup.map_comp, KGroup.map_eq_of_iso _ IsConflationExact.id h.equiv.counitIso,
      KGroup.map_id])

/-- The isomorphism of K-groups of an exact equivalence is the map induced by its functor. -/
@[simp]
theorem kGroupEquiv_apply (h : ExactEquiv E E') (n : ℕ) (x : E.KGroup n) :
    h.kGroupEquiv n x = KGroup.map h.isConflationExact n x :=
  (rfl)

/-- The inverse of the isomorphism of K-groups of `h` is the isomorphism of the inverse of `h`. -/
@[simp]
theorem kGroupEquiv_symm (h : ExactEquiv E E') (n : ℕ) :
    (h.kGroupEquiv n).symm = h.symm.kGroupEquiv n :=
  -- Both sides are built from the same two maps: `MonoidHom.toMulEquiv` takes the inverse map as an
  -- argument, and the functor and the inverse of `h.symm` are by definition those of `h`, swapped.
  (rfl)

/-- The identity exact equivalence induces the identity of the K-groups. -/
@[simp]
theorem kGroupEquiv_refl (E : ExactStructure C) (n : ℕ) :
    (ExactEquiv.refl E).kGroupEquiv n = MulEquiv.refl _ :=
  MulEquiv.ext fun x ↦ by
    rw [kGroupEquiv_apply, KGroup.map_eq_of_iso _ IsConflationExact.id (eqToIso (by simp)),
      KGroup.map_id, MonoidHom.id_apply, MulEquiv.refl_apply]

/-- A composite of exact equivalences induces the composite isomorphism of K-groups. -/
theorem kGroupEquiv_trans (h : ExactEquiv E E') (h' : ExactEquiv E' E'') (n : ℕ) :
    (h.trans h').kGroupEquiv n = (h.kGroupEquiv n).trans (h'.kGroupEquiv n) :=
  MulEquiv.ext fun x ↦ by
    rw [kGroupEquiv_apply, KGroup.map_eq_of_iso _ (h.isConflationExact.comp h'.isConflationExact)
      (eqToIso (by simp)), KGroup.map_comp, MonoidHom.comp_apply, MulEquiv.trans_apply,
      kGroupEquiv_apply, kGroupEquiv_apply]

end KGroupEquiv

/-! ### Transport along exact equivalences -/

section Transport

variable {C : Type u₁} {D : Type u₂} {K : Type u₃} {C₁ C₂ C₃ D₁ D₂ K₁ : Type u}
  [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
  [Category.{v} C₁] [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
  [Category.{v} C₂] [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
  [Category.{v} C₃] [Preadditive C₃] [HasZeroObject C₃] [HasBinaryBiproducts C₃]
  [Category.{v} D₁] [Preadditive D₁] [HasZeroObject D₁] [HasBinaryBiproducts D₁]
  [Category.{v} D₂] [Preadditive D₂] [HasZeroObject D₂] [HasBinaryBiproducts D₂]
  [Category.{v} K₁] [Preadditive K₁] [HasZeroObject K₁] [HasBinaryBiproducts K₁]
  {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}
  {E₁ : ExactStructure C₁} {E₂ : ExactStructure C₂} {E₃ : ExactStructure C₃}
  {E₁' : ExactStructure D₁} {E₂' : ExactStructure D₂} {E₁'' : ExactStructure K₁}
  {F G : C ⥤ D} {H : D ⥤ K} [F.Additive] [G.Additive] [H.Additive]
  {D' : Type u₄} [Category.{v₄} D'] [Preadditive D'] [HasZeroObject D'] [HasBinaryBiproducts D']
  {E₃' : ExactStructure D'} {F' : C ⥤ D'} {H' : D' ⥤ K} [F'.Additive] [H'.Additive]

/-! #### Classifying spaces -/

/-- The map of classifying spaces of the identity functor transported along `e` is homotopic to the
identity. -/
theorem homotopic_classifyingSpaceMap_qMap_id (e : ExactEquiv E E₁) :
    (e.qMap e (IsConflationExact.id (E := E))).classifyingSpaceMap.hom.Homotopic
      (ContinuousMap.id E₁.classifyingSpaceQ) := by
  simpa using Functor.classifyingSpaceMap_homotopic_of_zigzag (.of_hom e.qMapIdIso.hom)

/-- Transported Q-functors of composable conflation-exact functors induce maps of classifying
spaces whose composite is homotopic to the map of the composite functor. -/
theorem homotopic_classifyingSpaceMap_qMap_comp (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) :
    ((f.qMap g hH).classifyingSpaceMap.hom.comp (e.qMap f hF).classifyingSpaceMap.hom).Homotopic
      (e.qMap g (hF.comp hH)).classifyingSpaceMap.hom := by
  simpa using Functor.classifyingSpaceMap_homotopic_of_zigzag
    (.of_hom (e.qMapCompIso f g hF hH).hom)

/-- Isomorphic conflation-exact functors have transported Q-functors with homotopic maps of
classifying spaces. -/
theorem homotopic_classifyingSpaceMap_qMap_of_iso (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G) :
    (e.qMap f hF).classifyingSpaceMap.hom.Homotopic (e.qMap f hG).classifyingSpaceMap.hom :=
  Functor.classifyingSpaceMap_homotopic_of_zigzag (.of_hom (e.qMapNatIso f hF hG α).hom)

/-- A square of conflation-exact functors that commutes up to a natural isomorphism `α` gives a
square of maps of classifying spaces that commutes up to homotopy. -/
theorem homotopic_classifyingSpaceMap_qMap_square (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (f' : ExactEquiv E₃' E₂') (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F)
    (hH : E'.IsConflationExact E'' H) (hF' : E.IsConflationExact E₃' F')
    (hH' : E₃'.IsConflationExact E'' H') (α : F ⋙ H ≅ F' ⋙ H') :
    ((f.qMap g hH).classifyingSpaceMap.hom.comp (e.qMap f hF).classifyingSpaceMap.hom).Homotopic
      ((f'.qMap g hH').classifyingSpaceMap.hom.comp
        (e.qMap f' hF').classifyingSpaceMap.hom) := by
  simpa using Functor.classifyingSpaceMap_homotopic_of_zigzag
    (.of_hom (e.qMapSquareIso f f' g hF hH hF' hH' α).hom)

/-- **Comparison of classifying spaces.** Two exact categories `E₁` and `E₂` equivalent to the same
exact category have homotopy equivalent classifying spaces `BQ(E₁)` and `BQ(E₂)`, through the
Q-equivalence of the exact equivalence `e.symm.trans e'`. -/
noncomputable def classifyingSpaceQCompare (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) :
    ContinuousMap.HomotopyEquiv E₁.classifyingSpaceQ E₂.classifyingSpaceQ :=
  (e.symm.trans e').qEquivalence.classifyingSpaceHomotopyEquiv

/-- The comparison of classifying spaces is the map of the transported identity functor. -/
@[simp]
theorem classifyingSpaceQCompare_toFun (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) :
    (e.classifyingSpaceQCompare e').toFun =
      (e.qMap e' (IsConflationExact.id (E := E))).classifyingSpaceMap.hom :=
  -- The functors `e.equiv.inverse ⋙ e'.equiv.functor` and
  -- `e.equiv.inverse ⋙ 𝟭 C ⋙ e'.equiv.functor` agree by definition (`Functor.id_comp`).
  ContinuousMap.ext fun x ↦ (e.symm.trans e').qEquivalence.classifyingSpaceHomotopyEquiv_apply x

/-- The homotopy inverse of the comparison of classifying spaces is the comparison in the other
direction. -/
@[simp]
theorem classifyingSpaceQCompare_symm (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) :
    (e.classifyingSpaceQCompare e').symm = e'.classifyingSpaceQCompare e :=
  -- Both sides consist of the classifying-space maps of the same two Q-functors: the functor and
  -- the inverse of `e'.symm.trans e` are by definition those of `e.symm.trans e'`, swapped.
  ContinuousMap.HomotopyEquiv.ext
    (ContinuousMap.ext fun x ↦
      ((e.symm.trans e').qEquivalence.classifyingSpaceHomotopyEquiv_symm_apply x).trans
        ((e'.symm.trans e).qEquivalence.classifyingSpaceHomotopyEquiv_apply x).symm)
    (ContinuousMap.ext fun x ↦
      ((e.symm.trans e').qEquivalence.classifyingSpaceHomotopyEquiv_apply x).trans
        ((e'.symm.trans e).qEquivalence.classifyingSpaceHomotopyEquiv_symm_apply x).symm)

/-- **The cocycle law for classifying spaces**, up to homotopy. -/
theorem homotopic_classifyingSpaceQCompare_comp (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂)
    (e'' : ExactEquiv E E₃) :
    ((e'.classifyingSpaceQCompare e'').toFun.comp (e.classifyingSpaceQCompare e').toFun).Homotopic
      (e.classifyingSpaceQCompare e'').toFun := by
  simpa only [classifyingSpaceQCompare_toFun] using
    homotopic_classifyingSpaceMap_qMap_comp e e' e'' IsConflationExact.id IsConflationExact.id

/-- **Naturality of the comparison of classifying spaces**, up to homotopy. -/
theorem homotopic_classifyingSpaceMap_qMap_comp_classifyingSpaceQCompare (e : ExactEquiv E E₁)
    (e' : ExactEquiv E E₂) (f : ExactEquiv E' E₁') (f' : ExactEquiv E' E₂')
    (hF : E.IsConflationExact E' F) :
    ((e'.qMap f' hF).classifyingSpaceMap.hom.comp (e.classifyingSpaceQCompare e').toFun).Homotopic
      ((f.classifyingSpaceQCompare f').toFun.comp (e.qMap f hF).classifyingSpaceMap.hom) := by
  simpa using Functor.classifyingSpaceMap_homotopic_of_zigzag
    (.of_hom (e.qCompareQMapIso e' f f' hF).hom)

/-! #### K-groups -/

/-- **The map of K-groups transported along exact equivalences.** For exact equivalences
`e : E ≃ E₁` and `f : E' ≃ E₁'` and a conflation-exact functor `F` from `E` to `E'`, the map
`K_n(E₁) →* K_n(E₁')` of the conflation-exact functor `e.equiv.inverse ⋙ F ⋙ f.equiv.functor`. -/
noncomputable def kGroupMap (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (n : ℕ) : E₁.KGroup n →* E₁'.KGroup n :=
  KGroup.map (e.isConflationExact_conj f hF) n

/-- The transported map is the map of K-groups of the transported functor. -/
theorem kGroupMap_def (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (n : ℕ) :
    e.kGroupMap f hF n = KGroup.map (e.isConflationExact_conj f hF) n :=
  (rfl)

/-- **The identity law.** The identity functor transported along an exact equivalence and itself
induces the identity of the K-groups. -/
@[simp]
theorem kGroupMap_id (e : ExactEquiv E E₁) (n : ℕ) :
    e.kGroupMap e (IsConflationExact.id (E := E)) n = MonoidHom.id (E₁.KGroup n) := by
  rw [kGroupMap_def, KGroup.map_eq_of_iso _ IsConflationExact.id
    (Functor.isoWhiskerLeft _ (Functor.leftUnitor _) ≪≫ e.equiv.counitIso), KGroup.map_id]

/-- **Functoriality.** The map of a composite of conflation-exact functors is the composite of
their maps, for every choice of the exact equivalence out of the middle exact category. -/
theorem kGroupMap_comp (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (g : ExactEquiv E'' E₁'')
    (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) (n : ℕ) :
    e.kGroupMap g (hF.comp hH) n = (f.kGroupMap g hH n).comp (e.kGroupMap f hF n) := by
  rw [kGroupMap_def, kGroupMap_def, kGroupMap_def, ← KGroup.map_comp]
  -- Insert the unit of `f` between `F` and `H`; the other isomorphisms only move brackets.
  exact KGroup.map_eq_of_iso _ _
    (Functor.isoWhiskerLeft _ (Functor.associator F H _ ≪≫
        Functor.isoWhiskerLeft F ((Functor.leftUnitor _).symm ≪≫
          Functor.isoWhiskerRight f.equiv.unitIso _ ≪≫ Functor.associator _ _ _) ≪≫
        (Functor.associator F _ _).symm) ≪≫
      (Functor.associator _ _ _).symm) n

/-- **Isomorphic conflation-exact functors induce the same transported map.** -/
theorem kGroupMap_eq_of_iso (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G) (n : ℕ) :
    e.kGroupMap f hF n = e.kGroupMap f hG n := by
  rw [kGroupMap_def, kGroupMap_def]
  exact KGroup.map_eq_of_iso _ _
    (Functor.isoWhiskerLeft e.equiv.inverse (Functor.isoWhiskerRight α f.equiv.functor)) n

/-- **Commuting squares.** A square of conflation-exact functors that commutes up to a natural
isomorphism gives a commuting square of transported maps of K-groups. -/
theorem kGroupMap_square (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (f' : ExactEquiv E₃' E₂')
    (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H)
    (hF' : E.IsConflationExact E₃' F') (hH' : E₃'.IsConflationExact E'' H')
    (α : F ⋙ H ≅ F' ⋙ H') (n : ℕ) :
    (f.kGroupMap g hH n).comp (e.kGroupMap f hF n) =
      (f'.kGroupMap g hH' n).comp (e.kGroupMap f' hF' n) := by
  rw [← kGroupMap_comp, ← kGroupMap_comp, kGroupMap_eq_of_iso e g _ (hF'.comp hH') α]

/-- Along identity exact equivalences, the transported map is the map of K-groups of `F`. -/
@[simp]
theorem kGroupMap_refl_refl {F : C₁ ⥤ D₁} [F.Additive] (hF : E₁.IsConflationExact E₁' F) (n : ℕ) :
    (ExactEquiv.refl E₁).kGroupMap (ExactEquiv.refl E₁') hF n = KGroup.map hF n := by
  rw [kGroupMap_def, KGroup.map_eq_of_iso _ hF
    (eqToIso (by simp [Functor.id_comp, Functor.comp_id]))]

/-- The transported map of `F` sends the loop class of the image of `X` to the loop class of the
image of `F X`. -/
@[simp]
theorem kGroupMap_loopClass (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (X : C) :
    e.kGroupMap f hF 0 (E₁.loopClass (e.equiv.functor.obj X)) =
      E₁'.loopClass (f.equiv.functor.obj (F.obj X)) := by
  rw [kGroupMap_def, KGroup.map_loopClass]
  exact E₁'.loopClass_congr (f.equiv.functor.mapIso (F.mapIso (e.equiv.unitIso.app X).symm))

/-- **Comparison of K-groups.** Two exact categories `E₁` and `E₂` equivalent to the same exact
category have isomorphic K-groups, through the exact equivalence `e.symm.trans e'`. -/
noncomputable def kGroupCompare (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) (n : ℕ) :
    E₁.KGroup n ≃* E₂.KGroup n :=
  (e.symm.trans e').kGroupEquiv n

/-- The comparison of K-groups is the transported map of the identity functor. -/
theorem kGroupCompare_apply (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) (n : ℕ)
    (x : E₁.KGroup n) :
    e.kGroupCompare e' n x = e.kGroupMap e' (IsConflationExact.id (E := E)) n x := by
  rw [kGroupCompare, kGroupEquiv_apply, kGroupMap_def, KGroup.map_eq_of_iso _
    (e.isConflationExact_conj e' IsConflationExact.id) (eqToIso (by simp [Functor.id_comp]))]

/-- The comparison sends the loop class of the image of `X` in `E₁` to the loop class of the image
of `X` in `E₂`. -/
@[simp]
theorem kGroupCompare_loopClass (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) (X : C) :
    e.kGroupCompare e' 0 (E₁.loopClass (e.equiv.functor.obj X)) =
      E₂.loopClass (e'.equiv.functor.obj X) := by
  rw [kGroupCompare_apply, kGroupMap_loopClass, Functor.id_obj]

/-- An exact category compared with itself through one exact equivalence. -/
@[simp]
theorem kGroupCompare_self (e : ExactEquiv E E₁) (n : ℕ) :
    e.kGroupCompare e n = MulEquiv.refl _ :=
  MulEquiv.ext fun x ↦ by simp [kGroupCompare_apply]

/-- **Naturality of the comparison.** The comparisons identify the maps of K-groups of a
conflation-exact functor transported along different exact equivalences. -/
theorem kGroupMap_kGroupCompare (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂)
    (f : ExactEquiv E' E₁') (f' : ExactEquiv E' E₂') (hF : E.IsConflationExact E' F) (n : ℕ)
    (x : E₁.KGroup n) :
    e'.kGroupMap f' hF n (e.kGroupCompare e' n x) =
      f.kGroupCompare f' n (e.kGroupMap f hF n x) := by
  rw [kGroupCompare_apply, kGroupCompare_apply]
  exact DFunLike.congr_fun (kGroupMap_square e e' f f' IsConflationExact.id hF hF
    IsConflationExact.id (Functor.leftUnitor F ≪≫ (Functor.rightUnitor F).symm) n) x

/-- **The cocycle law.** For three exact equivalences out of the same exact category, the
comparisons of the K-groups of their targets compose. -/
@[simp]
theorem kGroupCompare_trans (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) (e'' : ExactEquiv E E₃)
    (n : ℕ) :
    (e.kGroupCompare e' n).trans (e'.kGroupCompare e'' n) = e.kGroupCompare e'' n :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.trans_apply, kGroupCompare_apply e', kGroupMap_kGroupCompare e e' e e'',
      kGroupMap_id, MonoidHom.id_apply]

/-- The inverse of the comparison is the comparison in the other direction. -/
@[simp]
theorem kGroupCompare_symm (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) (n : ℕ) :
    (e.kGroupCompare e' n).symm = e'.kGroupCompare e n :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.symm_apply_eq, ← MulEquiv.trans_apply, kGroupCompare_trans, kGroupCompare_self,
      MulEquiv.refl_apply]

/-- Compared with `E₁` itself, the K-groups of an exact category equivalent to `E₁` are identified
by the isomorphism of the exact equivalence. -/
@[simp]
theorem kGroupCompare_refl_left (h : ExactEquiv E₁ E₂) (n : ℕ) :
    (ExactEquiv.refl E₁).kGroupCompare h n = h.kGroupEquiv n :=
  MulEquiv.ext fun x ↦ by
    rw [kGroupCompare, kGroupEquiv_apply, kGroupEquiv_apply,
      KGroup.map_eq_of_iso _ h.isConflationExact (eqToIso (by simp [Functor.id_comp]))]

/-- **The isomorphism of K-groups transported along exact equivalences.** For exact equivalences
`e : E ≃ E₁` and `f : E' ≃ E₁'`, an exact equivalence `h : E ≃ E'` induces an isomorphism
`K_n(E₁) ≃* K_n(E₁')`: the comparison of `E₁` and `E₁'` as replacements of `E`. -/
noncomputable def kGroupMapEquiv (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (h : ExactEquiv E E')
    (n : ℕ) : E₁.KGroup n ≃* E₁'.KGroup n :=
  e.kGroupCompare (h.trans f) n

/-- The transported isomorphism of an exact equivalence is the transported map of its functor. -/
@[simp]
theorem kGroupMapEquiv_apply (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (h : ExactEquiv E E')
    (n : ℕ) (x : E₁.KGroup n) :
    e.kGroupMapEquiv f h n x = e.kGroupMap f h.isConflationExact n x := by
  rw [kGroupMapEquiv, kGroupCompare, kGroupEquiv_apply, kGroupMap_def, KGroup.map_eq_of_iso _
    (e.isConflationExact_conj f h.isConflationExact) (eqToIso (by simp))]

/-- The transported isomorphism of the identity exact equivalence is the comparison. -/
@[simp]
theorem kGroupMapEquiv_refl (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂) (n : ℕ) :
    e.kGroupMapEquiv e' (ExactEquiv.refl E) n = e.kGroupCompare e' n :=
  MulEquiv.ext fun x ↦ by
    rw [kGroupMapEquiv_apply, kGroupCompare_apply,
      kGroupMap_eq_of_iso e e' _ IsConflationExact.id (eqToIso (by simp))]

/-- The transported isomorphism of a composite of exact equivalences is the composite of the
transported isomorphisms. -/
theorem kGroupMapEquiv_trans (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (g : ExactEquiv E'' E₁'')
    (h : ExactEquiv E E') (h' : ExactEquiv E' E'') (n : ℕ) :
    e.kGroupMapEquiv g (h.trans h') n =
      (e.kGroupMapEquiv f h n).trans (f.kGroupMapEquiv g h' n) :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.trans_apply, kGroupMapEquiv_apply, kGroupMapEquiv_apply, kGroupMapEquiv_apply,
      kGroupMap_eq_of_iso e g _ (h.isConflationExact.comp h'.isConflationExact)
        (eqToIso (by simp)), kGroupMap_comp e f g, MonoidHom.comp_apply]

/-- The inverse of the transported isomorphism of `h` is that of the inverse of `h`. -/
@[simp]
theorem kGroupMapEquiv_symm (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (h : ExactEquiv E E')
    (n : ℕ) : (e.kGroupMapEquiv f h n).symm = f.kGroupMapEquiv e h.symm n :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.symm_apply_eq, kGroupMapEquiv_apply, kGroupMapEquiv_apply,
      ← MonoidHom.comp_apply, ← kGroupMap_comp f e f, kGroupMap_eq_of_iso f f _
        IsConflationExact.id (eqToIso (by simp) ≪≫ h.equiv.counitIso), kGroupMap_id,
      MonoidHom.id_apply]

/-! #### The Grothendieck group -/

section KZero

variable [EssentiallySmall.{w} C]

/-- **`K₀` is the Grothendieck group, across universes.** For an exact equivalence `e : E ≃ E₁`,
the Grothendieck group of `E` is `K₀(E₁)`: the class of `X` corresponds to the loop class of the
image of `X` in `E₁`. -/
noncomputable def exactK0MulEquivKGroup (e : ExactEquiv E E₁) :
    Multiplicative (ExactK0.{w} E) ≃* E₁.KGroup 0 :=
  haveI : EssentiallySmall.{w} C₁ := (essentiallySmall_congr e.equiv).1 inferInstance
  (AddEquiv.toMultiplicative
    (ExactK0.mapEquiv.{w, w} e.equiv e.isConflationExact e.inverse_isConflationExact)).trans
      E₁.exactK0MulEquivKGroup

/-- The class of `X` corresponds to the loop class of the image of `X`. -/
@[simp]
theorem exactK0MulEquivKGroup_ofAdd_of (e : ExactEquiv E E₁) (X : C) :
    e.exactK0MulEquivKGroup (Multiplicative.ofAdd (ExactK0.of X : ExactK0.{w} E)) =
      E₁.loopClass (e.equiv.functor.obj X) := by
  simp [exactK0MulEquivKGroup]

/-- The loop class of the image of `X` corresponds to the class of `X`. -/
@[simp]
theorem exactK0MulEquivKGroup_symm_loopClass (e : ExactEquiv E E₁) (X : C) :
    e.exactK0MulEquivKGroup.symm (E₁.loopClass (e.equiv.functor.obj X)) =
      Multiplicative.ofAdd (ExactK0.of X : ExactK0.{w} E) := by
  rw [MulEquiv.symm_apply_eq, exactK0MulEquivKGroup_ofAdd_of]

/-- **Naturality in degree zero.** The identifications of `K₀` with the Grothendieck groups carry
the map `[X] ↦ [F X]` to the transported map of `F`. -/
theorem kGroupMap_exactK0MulEquivKGroup [EssentiallySmall.{w'} D] (e : ExactEquiv E E₁)
    (f : ExactEquiv E' E₁') (hF : E.IsConflationExact E' F) (x : ExactK0.{w} E) :
    e.kGroupMap f hF 0 (e.exactK0MulEquivKGroup (Multiplicative.ofAdd x)) =
      f.exactK0MulEquivKGroup (Multiplicative.ofAdd (ExactK0.map.{w, w'} F hF x)) := by
  suffices h : (e.kGroupMap f hF 0).comp e.exactK0MulEquivKGroup.toMonoidHom =
      f.exactK0MulEquivKGroup.toMonoidHom.comp
        (AddMonoidHom.toMultiplicative (ExactK0.map.{w, w'} F hF)) from
    DFunLike.congr_fun h (Multiplicative.ofAdd x)
  exact MonoidHom.toAdditiveRight.injective <| ExactK0.hom_ext fun X ↦ congrArg Additive.ofMul <| by
    simp

/-- The identifications with the Grothendieck group are compatible with the comparisons. -/
@[simp]
theorem kGroupCompare_exactK0MulEquivKGroup (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂)
    (x : Multiplicative (ExactK0.{w} E)) :
    e.kGroupCompare e' 0 (e.exactK0MulEquivKGroup x) = e'.exactK0MulEquivKGroup x := by
  have h := kGroupMap_exactK0MulEquivKGroup.{w, w} e e' (IsConflationExact.id (E := E)) x.toAdd
  rwa [ExactK0.map_id, AddMonoidHom.id_apply, ofAdd_toAdd, ← kGroupCompare_apply] at h

end KZero

end Transport

end TauCeti.ExactEquiv
