/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Augmenting the total complex of a bifunctor

An augmentation of a nonnegative chain complex in the first variable of a bifunctor induces
an augmentation of the total complex. It is a quasi-isomorphism if it is a quasi-isomorphism
after applying the bifunctor with each term of the second complex fixed. This is the row
comparison in Weibel's *An Introduction to Homological Algebra*, Theorem 2.7.2 and Lemma 2.7.3.

Similarly, if the bifunctor `T` is exact in the second variable at every term of the complex `P` in
the first variable, then it turns a quasi-isomorphism in the second variable into one of total
complexes (`HomologicalComplex.quasiIso_mapBifunctorMap_id_left`).
-/

public section

noncomputable section

open CategoryTheory Category Limits

namespace HomologicalComplex

section Preadditive

variable {A B D : Type*} [Category A] [HasZeroMorphisms A] [HasZeroObject A]
  [Category B] [HasZeroMorphisms B] [Category D] [Preadditive D] [HasFiniteCoproducts D]
  (T : A ⥤ B ⥤ D) [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
  {P : ChainComplex A ℕ} {X : A} (π : P ⟶ (ChainComplex.single₀ A).obj X)
  (Q : ChainComplex B ℕ)

omit [HasFiniteCoproducts D] in
private theorem mapBifunctor_augmentation_condition :
    (((T.mapBifunctorHomologicalComplex _ _).obj P).obj Q).d 1 0 ≫
      (NatTrans.mapHomologicalComplex (T.map (π.f 0)) _).app Q = 0 := by
  ext j : 1
  have hπ : P.d 1 0 ≫ π.f 0 = 0 := ((ChainComplex.toSingle₀Equiv P X) π).property
  simp only [comp_f, Functor.mapBifunctorHomologicalComplex_obj_obj_d_f,
    NatTrans.mapHomologicalComplex_app_f, zero_f, ← NatTrans.comp_app, ← T.map_comp,
    hπ, T.map_zero, NatTrans.app_zero]

/-- The chain map from the total complex of a bifunctor to the complex obtained by
augmenting its first argument in degree zero. -/
def mapBifunctorAugmentation :
    mapBifunctor P Q T (.down ℕ) ⟶ ((T.obj X).mapHomologicalComplex (.down ℕ)).obj Q :=
  HomologicalComplex₂.totalAugmentation _ _ (mapBifunctor_augmentation_condition T π Q)

/-- On the summand of bidegree `(0,q)`, the total augmentation is induced by the original
augmentation in degree zero. -/
@[reassoc (attr := simp)]
theorem ι_mapBifunctorAugmentation_f_zero (q : ℕ) :
    ιMapBifunctor P Q T (.down ℕ) 0 q q (zero_add q) ≫ (mapBifunctorAugmentation T π Q).f q =
      (T.map (π.f 0)).app (Q.X q) :=
  HomologicalComplex₂.ιTotal_totalAugmentation_f_zero _ _ _ q

/-- The total augmentation vanishes on summands with positive first degree. -/
@[reassoc (attr := simp)]
theorem ι_mapBifunctorAugmentation_f_succ (p q n : ℕ)
    (h : ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ) (p + 1, q) = n) :
    ιMapBifunctor P Q T (.down ℕ) (p + 1) q n h ≫ (mapBifunctorAugmentation T π Q).f n = 0 :=
  HomologicalComplex₂.ιTotal_totalAugmentation_f_succ _ _ _ p q n h

/-- The total augmentation is natural in maps of augmented complexes and maps of the
second complex. The compatibility of the augmented map is expressed in degree zero. -/
@[reassoc]
theorem mapBifunctorAugmentation_naturality {P' : ChainComplex A ℕ} {X' : A}
    {π' : P' ⟶ (ChainComplex.single₀ A).obj X'} {Q' : ChainComplex B ℕ}
    (f : P ⟶ P') (g : Q ⟶ Q') (a : X ⟶ X') (ha : f.f 0 ≫ π'.f 0 = π.f 0 ≫ a) :
    mapBifunctorMap f g T (.down ℕ) ≫ mapBifunctorAugmentation T π' Q' =
      mapBifunctorAugmentation T π Q ≫
        (NatTrans.mapHomologicalComplex (T.map a) _).app Q ≫
        ((T.obj X').mapHomologicalComplex _).map g := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro p q h
  rcases p with _ | p
  · obtain rfl : q = n := by simpa using h
    simp only [comp_f, ι_mapBifunctorMap_assoc, ι_mapBifunctorAugmentation_f_zero,
      ι_mapBifunctorAugmentation_f_zero_assoc,
      NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplex_map_f]
    rw [(T.map (π'.f 0)).naturality, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      ← T.map_comp, ← T.map_comp, ha]
    -- Taking degree zero of a single complex returns its defining object.
    rfl
  · simp

end Preadditive

section QuasiIso

variable {A B D : Type*} [Category A] [HasZeroMorphisms A] [HasZeroObject A]
  [Category B] [HasZeroMorphisms B] [Category D] [Abelian D]
  (T : A ⥤ B ⥤ D) [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
  {P : ChainComplex A ℕ} {X : A} (π : P ⟶ (ChainComplex.single₀ A).obj X)
  (Q : ChainComplex B ℕ)

/-- If the augmentation is a quasi-isomorphism on every row, its total augmentation is a
quasi-isomorphism. The row at `q` is obtained by applying `T.flip.obj (Q.X q)`. -/
theorem quasiIso_mapBifunctorAugmentation
    (hπ : ∀ q, QuasiIso (((T.flip.obj (Q.X q)).mapHomologicalComplex (.down ℕ)).map π)) :
    QuasiIso (mapBifunctorAugmentation T π Q) := by
  let K := ((T.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)).obj P).obj Q
  let E := ((T.obj X).mapHomologicalComplex (.down ℕ)).obj Q
  let ε : K.X 0 ⟶ E := (NatTrans.mapHomologicalComplex (T.map (π.f 0)) _).app Q
  let φ := (ChainComplex.toSingle₀Equiv K E).symm
    ⟨ε, mapBifunctor_augmentation_condition T π Q⟩
  have hφ (q : ℕ) : QuasiIso (((eval D (.down ℕ) q).mapHomologicalComplex (.down ℕ)).map φ) := by
    let S := T.flip.obj (Q.X q)
    let e := (singleMapHomologicalComplex S (.down ℕ) 0).app X
    let R := ((eval D (.down ℕ) q).mapHomologicalComplex (.down ℕ))
    -- The evaluation of the single column and the mapped single complex agree after
    -- transport along the canonical comparison for mapping a complex supported in degree zero.
    let e' := (singleMapHomologicalComplex (eval D (.down ℕ) q) (.down ℕ) 0).app E
    have hw : R.map φ ≫ e'.hom = (S.mapHomologicalComplex _).map π ≫ e.hom := by
      apply to_single_hom_ext
      simp [R, φ, ε, e, e', S]
    have := hπ q
    have : QuasiIso (R.map φ ≫ e'.hom) := by rw [hw]; infer_instance
    exact quasiIso_of_comp_right _ e'.hom
  have hε : φ.f 0 ≫ (singleObjXSelf (.down ℕ) 0 E).hom = ε := by simp [φ]
  exact HomologicalComplex₂.quasiIso_totalAugmentation_of_rows_of_quasiIso φ hφ
    (𝟙 _) (mapBifunctor_augmentation_condition T π Q) (by simpa using hε)

end QuasiIso

section QuasiIsoMap

variable {A B D : Type*} [Category A] [HasZeroMorphisms A] [Category B] [Preadditive B]
  [CategoryWithHomology B] [Category D] [Abelian D]
  (T : A ⥤ B ⥤ D) [T.PreservesZeroMorphisms] [∀ X, (T.obj X).Additive]
  {K L : ChainComplex B ℕ} (φ : K ⟶ L) [QuasiIso φ]

/-- If `T(X, -)` is exact for the terms `X = P.X p` of a complex `P`, it turns a quasi-isomorphism
in the second variable into one of total complexes. -/
theorem quasiIso_mapBifunctorMap_id_left (P : ChainComplex A ℕ)
    (hP : ∀ p, (T.obj (P.X p)).PreservesHomology) :
    QuasiIso (mapBifunctorMap (𝟙 P) φ T (.down ℕ)) := by
  rw [mapBifunctorMap, ← HomologicalComplex₂.quasiIso_total_map_flip_iff]
  refine HomologicalComplex₂.quasiIso_total_map_of_rows _ fun p ↦ ?_
  rw [← HomologicalComplex₂.quasiIso_flipFunctor_map_f_iff,
    HomologicalComplex₂.quasiIso_flipFunctor_map_flipFunctor_map_f_iff]
  have := hP p
  have h : QuasiIso (((T.obj (P.X p)).mapHomologicalComplex (.down ℕ)).map φ) :=
    quasiIso_map_of_preservesHomology φ _
  have hφ : (((T.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)).map (𝟙 P)).app K ≫
      ((T.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)).obj P).map φ).f p =
      ((T.obj (P.X p)).mapHomologicalComplex (.down ℕ)).map φ := by
    ext q
    simp
  rw [hφ]
  exact h

end QuasiIsoMap

end HomologicalComplex
