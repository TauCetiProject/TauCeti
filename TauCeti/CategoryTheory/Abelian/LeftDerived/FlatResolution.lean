/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Augmented
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
import TauCeti.Algebra.Homology.Bifunctor.Augmentation

/-!
# Left derived functors of a bifunctor from flat resolutions

Let `T : A ⥤ B ⥤ D` be a biadditive functor between abelian categories, such as a tensor product.
Call an object `Y` of `B` flat for `T` if `T(-, Y)` is exact. If `T(X, -)` is exact for every
projective object `X` of `A`, then `T(X, -)` preserves, for every `X`, quasi-isomorphisms between
chain complexes in nonnegative degrees whose terms are flat
(`CategoryTheory.Functor.quasiIso_mapHomologicalComplex_map_of_flat`). Indeed, for a projective
resolution `P` of `X`, both `T(X, K)` and `T(X, L)` receive quasi-isomorphisms from the total
complexes of `T(P, K)` and `T(P, L)`, and these are quasi-isomorphic because each `T(Pₚ, -)` is
exact.

If moreover the projective objects of `B` are flat, the left derived functors of `T(X, -)` are
therefore computed by any resolution `π : K ⟶ Y[0]` with flat terms:
`Lₙ T(X, -)(Y) ≅ Hₙ(T(X, K))` (`CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution`),
naturally in `X`, in `Y` and in the resolution. For the tensor product over a ring this is the
computation of `Tor` by flat resolutions.

## Main definitions

* `CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution`: the isomorphism
  `Lₙ T(X, -)(Y) ≅ Hₙ(T(X, K))`.

## Main results

* `CategoryTheory.Functor.quasiIso_mapHomologicalComplex_map_of_flat`: `T(X, -)` preserves
  quasi-isomorphisms between complexes of flat objects.
* `CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution_hom`: the isomorphism computed on any
  projective resolution of `Y` and any comparison map to `K`.
* `CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution_hom_naturality_left`,
  `CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution_hom_naturality_right`: naturality.
* `CategoryTheory.Functor.homologyπ_leftDerivedObjIsoOfFlatResolution_inv_fromLeftDerivedZero_app`:
  in degree zero, the isomorphism is compatible with `L₀ T(X, -)(Y) ⟶ T(X, Y)`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 2.7.2 for the total complex and §3.2
  for flat resolutions.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace CategoryTheory.Functor

variable {A B D : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* D] [Abelian D] (T : A ⥤ B ⥤ D) [T.Additive] [∀ X, (T.obj X).Additive]
  [∀ Y, (T.flip.obj Y).Additive]

section QuasiIso

variable {K L : ChainComplex B ℕ} (φ : K ⟶ L) [QuasiIso φ]

omit [∀ Y, (T.flip.obj Y).Additive] in
/-- If `T(X, -)` is exact for the terms `X = P.X p` of a complex `P`, it turns a quasi-isomorphism
in the second variable into one of total complexes. -/
private theorem quasiIso_mapBifunctorMap_id_left (P : ChainComplex A ℕ)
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

variable [HasProjectiveResolutions A]
  (hT : ∀ X : A, Projective X → (T.obj X).PreservesHomology)
  (hK : ∀ n, (T.flip.obj (K.X n)).PreservesHomology)
  (hL : ∀ n, (T.flip.obj (L.X n)).PreservesHomology)

include hT hK hL in
/-- **A biadditive functor preserves quasi-isomorphisms between complexes of flat objects.** Let
`T` be a biadditive functor such that `T(X, -)` is exact for `X` projective, and let `φ : K ⟶ L` be
a quasi-isomorphism of chain complexes in nonnegative degrees such that all `T(-, Kₙ)` and
`T(-, Lₙ)` are exact. Then `T(X, φ)` is a quasi-isomorphism for every `X`. -/
theorem quasiIso_mapHomologicalComplex_map_of_flat (X : A) :
    QuasiIso (((T.obj X).mapHomologicalComplex (.down ℕ)).map φ) := by
  let P := projectiveResolution X
  have haug (Q : ChainComplex B ℕ) (hQ : ∀ n, (T.flip.obj (Q.X n)).PreservesHomology) :
      QuasiIso (mapBifunctorAugmentation T P.π Q) :=
    quasiIso_mapBifunctorAugmentation T P.π Q fun q ↦
      have := hQ q
      quasiIso_map_of_preservesHomology P.π (T.flip.obj (Q.X q))
  have := haug K hK
  have := haug L hL
  have := quasiIso_mapBifunctorMap_id_left T φ P.complex fun p ↦ hT _ (P.projective p)
  have h := mapBifunctorAugmentation_naturality T P.π K (π' := P.π) (𝟙 P.complex) φ (𝟙 X) (by simp)
  have hid : (NatTrans.mapHomologicalComplex (T.map (𝟙 X)) (.down ℕ)).app K = 𝟙 _ := by
    rw [T.map_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  rw [hid, Category.id_comp] at h
  have : QuasiIso (mapBifunctorAugmentation T P.π K ≫
      ((T.obj X).mapHomologicalComplex (.down ℕ)).map φ) := by
    rw [← h]
    infer_instance
  exact quasiIso_of_comp_left (mapBifunctorAugmentation T P.π K) _

end QuasiIso

section LeftDerived

variable [HasProjectiveResolutions A] [HasProjectiveResolutions B]
  (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
  (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology)
  {Y Y' : B} {K K' : ChainComplex B ℕ} (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π]
  (hK : ∀ n, (T.flip.obj (K.X n)).PreservesHomology)

omit [HasProjectiveResolutions B] in
include h₁ h₂ hK in
/-- `T(X, -)` sends a comparison map from a projective resolution to a flat resolution to a
quasi-isomorphism. -/
theorem quasiIso_map_projectiveResolution_of_flat (Q : ProjectiveResolution Y)
    (φ : Q.complex ⟶ K) (hφ : φ ≫ π = Q.π) (X : A) :
    QuasiIso (((T.obj X).mapHomologicalComplex (.down ℕ)).map φ) :=
  have : QuasiIso (φ ≫ π) := by rw [hφ]; infer_instance
  have : QuasiIso φ := quasiIso_of_comp_right φ π
  T.quasiIso_mapHomologicalComplex_map_of_flat φ h₂ (fun n ↦ h₁ _ (Q.projective n)) hK X

/-- **Flat resolutions compute the left derived functors of a biadditive functor.** Let `T` be a
biadditive functor such that `T(X, -)` and `T(-, Y)` are exact for `X` and `Y` projective. If
`π : K ⟶ Y[0]` is a resolution of `Y` such that every `T(-, Kₙ)` is exact, then
`Lₙ T(X, -)(Y) ≅ Hₙ(T(X, K))`. The isomorphism is induced by any comparison map from a projective
resolution of `Y` to `K`: `CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution_hom`. -/
def leftDerivedObjIsoOfFlatResolution (X : A) (n : ℕ) :
    ((T.obj X).leftDerived n).obj Y ≅
      (((T.obj X).mapHomologicalComplex (.down ℕ)).obj K).homology n :=
  let Q := projectiveResolution Y
  have := T.quasiIso_map_projectiveResolution_of_flat h₁ h₂ π hK Q (Q.liftOfQuasiIso (𝟙 Y) π)
    (by simp) X
  Q.isoLeftDerivedObj (T.obj X) n ≪≫
    isoOfQuasiIsoAt (((T.obj X).mapHomologicalComplex _).map (Q.liftOfQuasiIso (𝟙 Y) π)) n

/-- The computation by a flat resolution is natural in a morphism of augmented resolutions. The map
on the resolutions need not be a quasi-isomorphism. -/
@[reassoc]
theorem leftDerivedObjIsoOfFlatResolution_hom_naturality_right
    (π' : K' ⟶ (ChainComplex.single₀ B).obj Y') [QuasiIso π']
    (hK' : ∀ n, (T.flip.obj (K'.X n)).PreservesHomology) (g : Y ⟶ Y') (φ : K ⟶ K')
    (hφ : φ ≫ π' = π ≫ (ChainComplex.single₀ B).map g) (X : A) (n : ℕ) :
    ((T.obj X).leftDerived n).map g ≫
        (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π' hK' X n).hom =
      (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π hK X n).hom ≫
        homologyMap (((T.obj X).mapHomologicalComplex _).map φ) n := by
  let Q := projectiveResolution Y
  let Q' := projectiveResolution Y'
  -- The two maps `Q ⟶ K'` lift `g`, so they are homotopic.
  have h : homologyMap (((T.obj X).mapHomologicalComplex (.down ℕ)).map
        (Q.lift g Q' ≫ Q'.liftOfQuasiIso (𝟙 Y') π')) n =
      homologyMap (((T.obj X).mapHomologicalComplex (.down ℕ)).map
        (Q.liftOfQuasiIso (𝟙 Y) π ≫ φ)) n :=
    ((T.obj X).mapHomotopy (ProjectiveResolution.homotopyOfQuasiIso π' _ _
      (by simp [hφ]))).homologyMap_eq n
  simp only [Functor.map_comp, homologyMap_comp] at h
  simp only [leftDerivedObjIsoOfFlatResolution, Iso.trans_hom, isoOfQuasiIsoAt_hom, Category.assoc]
  rw [ProjectiveResolution.isoLeftDerivedObj_hom_naturality_assoc g Q Q' (Q.lift g Q')
    (ProjectiveResolution.lift_commutes_zero g Q Q'), homologyFunctor_map, h]

/-- The isomorphism `leftDerivedObjIsoOfFlatResolution` computed on any projective resolution `Q`
of `Y`, through any comparison map `φ` from `Q` to the flat resolution. -/
theorem leftDerivedObjIsoOfFlatResolution_hom (Q : ProjectiveResolution Y) (φ : Q.complex ⟶ K)
    (hφ : φ ≫ π = Q.π) (X : A) (n : ℕ) :
    (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π hK X n).hom =
      (Q.isoLeftDerivedObj (T.obj X) n).hom ≫
        homologyMap (((T.obj X).mapHomologicalComplex _).map φ) n := by
  let Q' := projectiveResolution Y
  have h : homologyMap (((T.obj X).mapHomologicalComplex (.down ℕ)).map
        (Q'.lift (𝟙 Y) Q ≫ φ)) n =
      homologyMap (((T.obj X).mapHomologicalComplex (.down ℕ)).map (Q'.liftOfQuasiIso (𝟙 Y) π)) n :=
    ((T.obj X).mapHomotopy (ProjectiveResolution.homotopyOfQuasiIso π _ _
      (by simp [hφ]))).homologyMap_eq n
  have h' := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 Y) Q' Q (Q'.lift (𝟙 Y) Q)
    (ProjectiveResolution.lift_commutes_zero _ _ _) (T.obj X) n
  rw [Functor.map_id, Category.id_comp, Functor.comp_map, homologyFunctor_map] at h'
  rw [h', Category.assoc, ← homologyMap_comp, ← Functor.map_comp, h]
  simp only [leftDerivedObjIsoOfFlatResolution, Iso.trans_hom, isoOfQuasiIsoAt_hom, Q']

/-- The computation by a flat resolution is natural in the first variable. -/
@[reassoc]
theorem leftDerivedObjIsoOfFlatResolution_hom_naturality_left {X X' : A} (f : X ⟶ X') (n : ℕ) :
    (NatTrans.leftDerived (T.map f) n).app Y ≫
        (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π hK X' n).hom =
      (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π hK X n).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex (T.map f) (.down ℕ)).app K) n := by
  simp only [leftDerivedObjIsoOfFlatResolution, Iso.trans_hom, isoOfQuasiIsoAt_hom, Category.assoc]
  rw [ProjectiveResolution.leftDerived_app_comp_isoLeftDerivedObj_hom_assoc, ← homologyMap_comp,
    ← homologyMap_comp, NatTrans.naturality]

/-- **Degree-zero normalization of the computation by a flat resolution.** The class of a
degree-zero cycle of `T(X, K)` is sent by `L₀ T(X, -)(Y) ⟶ T(X, Y)` to its image under
`T(X, K₀ ⟶ Y)`. -/
@[reassoc]
theorem homologyπ_leftDerivedObjIsoOfFlatResolution_inv_fromLeftDerivedZero_app (X : A) :
    (((T.obj X).mapHomologicalComplex (.down ℕ)).obj K).homologyπ 0 ≫
        (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π hK X 0).inv ≫
          (T.obj X).fromLeftDerivedZero.app Y =
      (((T.obj X).mapHomologicalComplex (.down ℕ)).obj K).iCycles 0 ≫ (T.obj X).map (π.f 0) := by
  let F := (T.obj X).mapHomologicalComplex (.down ℕ)
  let Q := projectiveResolution Y
  let φ := Q.liftOfQuasiIso (𝟙 Y) π
  have hφ : φ ≫ π = Q.π := by simp [φ]
  have := T.quasiIso_map_projectiveResolution_of_flat h₁ h₂ π hK Q φ hφ X
  -- The map `H₀(T(X, K)) ⟶ T(X, Y)` induced by the augmentation.
  have hd : (F.obj K).d 1 0 ≫ (T.obj X).map (π.f 0) = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, ← π.comm, single_obj_d,
      Limits.comp_zero, Functor.map_zero]
  let δ : (F.obj K).homology 0 ⟶ (T.obj X).obj Y :=
    (F.obj K).homologyι 0 ≫ (F.obj K).descOpcycles ((T.obj X).map (π.f 0)) 1 (by simp) hd
  have hδ : (F.obj K).homologyπ 0 ≫ δ = (F.obj K).iCycles 0 ≫ (T.obj X).map (π.f 0) := by
    rw [homology_π_ι_assoc, p_descOpcycles]
  have hQ : homologyMap (F.map φ) 0 ≫ δ =
      (Q.isoLeftDerivedObj (T.obj X) 0).inv ≫ (T.obj X).fromLeftDerivedZero.app Y := by
    rw [← cancel_epi ((F.obj Q.complex).homologyπ 0), homologyπ_naturality_assoc, hδ,
      cyclesMap_i_assoc, Q.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app,
      Functor.mapHomologicalComplex_map_f, ← Functor.map_comp, ← comp_f, hφ]
  have h : (T.leftDerivedObjIsoOfFlatResolution h₁ h₂ π hK X 0).inv ≫
      (T.obj X).fromLeftDerivedZero.app Y = δ := by
    rw [Iso.inv_comp_eq, T.leftDerivedObjIsoOfFlatResolution_hom h₁ h₂ π hK Q φ hφ, Category.assoc,
      hQ, Iso.hom_inv_id_assoc]
  rw [h, hδ]

end LeftDerived

end CategoryTheory.Functor
