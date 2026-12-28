/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.BifunctorHomotopy
import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

/-!
# Bifunctor totalizations and mapping cones

Let `F` be a biadditive bifunctor, `P` a fixed cochain complex and `f : K ⟶ L` a map
of cochain complexes in the second variable, all indexed by the integers.
`CategoryTheory.Functor.mappingConeToMapBifunctor₂` identifies the cone of the totalized
map with the totalization of `P` and the cone of `f`, whenever both cones and the three
totalizations exist. With binary biproducts in the second source and the target, this
comparison is natural in `P` and in commutative squares. If all pairwise totalizations
also exist, `CategoryTheory.Functor.mapBifunctorTriangle₂Iso` identifies the
two cone triangles.

The construction and degreewise inverse follow `HomologicalComplex₂.totalMappingConeIso`.
Here the cone lies in the second variable, so moving the shift past a summand of
first degree `p` contributes the Koszul sign `(-1)^p` in both directions.
The homotopy on the left summand uses Mathlib's
`HomologicalComplex.mapBifunctorMapHomotopy₂`. Its sign agrees with the shift comparison
of `CochainComplex.mapBifunctorShift₂Iso`, as required for exactness after localization.
-/

public section

noncomputable section

open HomologicalComplex hiding HasMapBifunctor mapBifunctor ιMapBifunctor
open CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

section

variable [Limits.HasZeroMorphisms C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  (P : CochainComplex C₁ ℤ) {K L : CochainComplex C₂ ℤ} (f : K ⟶ L)
  [HasHomotopyCofiber f] [HasMapBifunctor P K F] [HasMapBifunctor P (mappingCone f) F]
  [HasMapBifunctor P L F] [HasHomotopyCofiber (mapBifunctorMap (𝟙 P) f F (.up ℤ))]

-- The two cone projections recover the summands in each bidegree.
-- The shifted summand acquires the same sign as in the forward map.
private def fromMapBifunctorX (n : ℤ) :
    (mapBifunctor P (mappingCone f) F).X n ⟶
      (mappingCone (mapBifunctorMap (𝟙 P) f F (.up ℤ))).X n :=
  mapBifunctorDesc fun p q h ↦
    p.negOnePow • (F.obj (P.X p)).map ((fst f).val.v q (q + 1) rfl) ≫
      ιMapBifunctor P K F p (q + 1) (n + 1) (by dsimp at h ⊢; omega) ≫
      (inl (mapBifunctorMap (𝟙 P) f F (.up ℤ))).v (n + 1) n (by omega) +
    (F.obj (P.X p)).map ((snd f).v q q (add_zero q)) ≫
      ιMapBifunctor P L F p q n h ≫
      (inr (mapBifunctorMap (𝟙 P) f F (.up ℤ))).f n

end

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  (P : CochainComplex C₁ ℤ) {K L : CochainComplex C₂ ℤ} (f : K ⟶ L)

section

variable [HasHomotopyCofiber f] [HasMapBifunctor P K F] [HasMapBifunctor P (mappingCone f) F]
  [HasMapBifunctor P L F] [HasHomotopyCofiber (mapBifunctorMap (𝟙 P) f F (.up ℤ))]

/-- The map from the cone of the totalized morphism to the totalization of the cone. -/
def mappingConeToMapBifunctor₂ :
    mappingCone (mapBifunctorMap (𝟙 P) f F (.up ℤ)) ⟶ mapBifunctor P (mappingCone f) F :=
  desc _ (Cochain.ofHomotopy (mapBifunctorMapHomotopy₂ (𝟙 P) (inrCompHomotopy f) F (.up ℤ)))
    (mapBifunctorMap (𝟙 P) (inr f) F (.up ℤ)) (by
      rw [δ_ofHomotopy]
      simp [← mapBifunctorMap_comp])

@[reassoc (attr := simp)]
lemma inr_mappingConeToMapBifunctor₂ :
    inr (mapBifunctorMap (𝟙 P) f F (.up ℤ)) ≫ mappingConeToMapBifunctor₂ F P f =
      mapBifunctorMap (𝟙 P) (inr f) F (.up ℤ) :=
  inr_desc ..

/-- On the unshifted summand the comparison is induced by the right inclusion. -/
@[reassoc (attr := simp)]
lemma inr_f_mappingConeToMapBifunctor₂_f (n : ℤ) :
    (inr (mapBifunctorMap (𝟙 P) f F (.up ℤ))).f n ≫ (mappingConeToMapBifunctor₂ F P f).f n =
      (mapBifunctorMap (𝟙 P) (inr f) F (.up ℤ)).f n := by
  rw [← comp_f, inr_mappingConeToMapBifunctor₂]

open HomologicalComplex.mapBifunctorMapHomotopy in
/-- On the shifted summand the comparison contributes the Koszul sign of degree `p`. The left-hand
side does not determine `q'`, so this is not a simp lemma:
`ι_succ_inl_v_mappingConeToMapBifunctor₂_f` is the form at successive indices that is. -/
@[reassoc]
lemma ι_inl_v_mappingConeToMapBifunctor₂_f (p q q' n n' : ℤ) (hq : q' + 1 = q)
    (hn : n' + 1 = n) (h : p + q = n) :
    ιMapBifunctor P K F p q n h ≫
      (inl (mapBifunctorMap (𝟙 P) f F (.up ℤ))).v n n' (by omega) ≫
      (mappingConeToMapBifunctor₂ F P f).f n' =
    p.negOnePow • (F.obj (P.X p)).map
      ((inl f).v q q' (by omega)) ≫ ιMapBifunctor P _ F p q' n' (by omega) := by
  subst hq hn
  rw [mappingConeToMapBifunctor₂, inl_v_desc_f]
  -- The homotopy stores hom₂ as its component, so expose it for ιMapBifunctor_hom₂.
  dsimp only [Cochain.ofHomotopy, Cochain.mk_v, mapBifunctorMapHomotopy₂]
  rw [ιMapBifunctor_hom₂ _ _ _ _ p q' _ _ _ _ (by simp),
    ιMapBifunctorOrZero_eq _ _ _ _ p q' n' (by dsimp; omega)]
  simp [inrCompHomotopy_hom f _ _ rfl]

/-- On the shifted summand at successive indices, the form reached from `mappingCone.ext_from`
and `mapBifunctor_succ_hom_ext`. -/
@[reassoc (attr := simp)]
lemma ι_succ_inl_v_mappingConeToMapBifunctor₂_f (p q n : ℤ) (h : p + (q + 1) = n + 1) :
    ιMapBifunctor P K F p (q + 1) (n + 1) h ≫
      (inl (mapBifunctorMap (𝟙 P) f F (.up ℤ))).v (n + 1) n (by omega) ≫
      (mappingConeToMapBifunctor₂ F P f).f n =
    p.negOnePow • (F.obj (P.X p)).map ((inl f).v (q + 1) q (by omega)) ≫
      ιMapBifunctor P _ F p q n (by omega) :=
  ι_inl_v_mappingConeToMapBifunctor₂_f F P f p (q + 1) q (n + 1) n rfl rfl h

private lemma fromMapBifunctorX_comp (n : ℤ) :
    fromMapBifunctorX F P f n ≫ (mappingConeToMapBifunctor₂ F P f).f n = 𝟙 _ := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  dsimp at hpq
  simp only [fromMapBifunctorX, ι_mapBifunctorDesc_assoc, Preadditive.add_comp, Category.assoc,
    ι_succ_inl_v_mappingConeToMapBifunctor₂_f, inr_f_mappingConeToMapBifunctor₂_f,
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
  simpa using congrArg (fun g ↦ (F.obj (P.X p)).map g ≫
    ιMapBifunctor P (mappingCone f) F p q n hpq) (id_X f q (q + 1) rfl)

private lemma isIso_mappingConeToMapBifunctor₂_f (n : ℤ) :
    IsIso ((mappingConeToMapBifunctor₂ F P f).f n) := by
  refine ⟨fromMapBifunctorX F P f n, ?_, fromMapBifunctorX_comp F P f n⟩
  apply ext_from _ (n + 1) n rfl
  · refine F.mapBifunctor_succ_hom_ext P K n fun p q hpq ↦ ?_
    simp only [ι_succ_inl_v_mappingConeToMapBifunctor₂_f_assoc, fromMapBifunctorX,
      ι_mapBifunctorDesc, Category.assoc, Linear.units_smul_comp, Preadditive.comp_add,
      Linear.comp_units_smul, ← Functor.map_comp_assoc]
    simp [smul_smul]
  · rw [inr_f_mappingConeToMapBifunctor₂_f_assoc]
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
    simp [fromMapBifunctorX, ← Functor.map_comp_assoc, Linear.comp_units_smul]

/-- The cone comparison is an isomorphism even when the fixed complex is unbounded. -/
instance isIso_mappingConeToMapBifunctor₂ : IsIso (mappingConeToMapBifunctor₂ F P f) :=
  have := isIso_mappingConeToMapBifunctor₂_f F P f
  HomologicalComplex.Hom.isIso_of_components _

/-- On each summand the inverse is the sum of the two cone projections followed by
the corresponding inclusions, with the Koszul sign on the shifted summand. -/
@[reassoc (attr := simp)]
lemma ι_inv_mappingConeToMapBifunctor₂_f (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor P (mappingCone f) F p q n h ≫
      CategoryTheory.inv ((mappingConeToMapBifunctor₂ F P f).f n) =
    p.negOnePow • (F.obj (P.X p)).map ((fst f).val.v q (q + 1) rfl) ≫
      ιMapBifunctor P K F p (q + 1) (n + 1) (by omega) ≫
      (inl (mapBifunctorMap (𝟙 P) f F (.up ℤ))).v (n + 1) n (by omega) +
    (F.obj (P.X p)).map ((snd f).v q q (add_zero q)) ≫
      ιMapBifunctor P L F p q n h ≫
      (inr (mapBifunctorMap (𝟙 P) f F (.up ℤ))).f n := by
  rw [IsIso.inv_eq_of_inv_hom_id (fromMapBifunctorX_comp F P f n),
    fromMapBifunctorX, ι_mapBifunctorDesc]

end

variable [Limits.HasBinaryBiproducts C₂] [Limits.HasBinaryBiproducts D]

section

variable [HasMapBifunctor P K F] [HasMapBifunctor P L F] [HasMapBifunctor P (mappingCone f) F]

/-- The comparison intertwines the connecting maps via the signed shift isomorphism. -/
@[reassoc]
lemma mappingConeToMapBifunctor₂_triangle_mor₃ :
    mappingConeToMapBifunctor₂ F P f ≫
      mapBifunctorMap (K₂ := mappingCone f) (L₂ := K⟦(1 : ℤ)⟧)
        (𝟙 P) (mappingCone.triangle f).mor₃ F (.up ℤ) ≫
      (mapBifunctorShift₂Iso P K F 1).hom =
    (mappingCone.triangle (mapBifunctorMap (𝟙 P) f F (.up ℤ))).mor₃ := by
  ext n
  apply ext_from _ (n + 1) n rfl
  · refine F.mapBifunctor_succ_hom_ext P K n fun p q hpq ↦ ?_
    simp only [HomologicalComplex.comp_f,
      ι_succ_inl_v_mappingConeToMapBifunctor₂_f_assoc,
      inl_v_triangle_mor₃_f, Linear.units_smul_comp, Category.assoc]
    rw [ι_mapBifunctorMap_assoc]
    rw [ι_mapBifunctorShift₂Iso_hom_f P K F 1 p q n hpq
      (q + 1) (n + 1) rfl rfl]
    simp only [HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp,
      ← Functor.map_comp_assoc, inl_v_triangle_mor₃_f, Functor.map_neg]
    simp [shiftFunctorObjXIso, Linear.comp_units_smul, smul_smul, ιMapBifunctor]
  · simp only [← comp_f, inr_mappingConeToMapBifunctor₂_assoc, inr_triangleδ]
    rw [← Category.assoc]
    simp [← mapBifunctorMap_comp]

/-- Naturality in the fixed complex and the square defining the cone map. -/
@[reassoc]
lemma mappingConeToMapBifunctor₂_naturality {P' : CochainComplex C₁ ℤ}
    {K' L' : CochainComplex C₂ ℤ} (u : P ⟶ P') (g : K' ⟶ L')
    [HasMapBifunctor P' K' F] [HasMapBifunctor P' L' F] [HasMapBifunctor P' (mappingCone g) F]
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) :
    mappingConeToMapBifunctor₂ F P f ≫ mapBifunctorMap u (mappingCone.map f g a b h) F (.up ℤ) =
      mappingCone.map (mapBifunctorMap (𝟙 P) f F (.up ℤ)) (mapBifunctorMap (𝟙 P') g F (.up ℤ))
        (mapBifunctorMap u a F (.up ℤ)) (mapBifunctorMap u b F (.up ℤ))
        (by simp [← mapBifunctorMap_comp, h]) ≫ mappingConeToMapBifunctor₂ F P' g := by
  ext n
  apply ext_from _ (n + 1) n rfl
  · refine F.mapBifunctor_succ_hom_ext P K n fun p q hpq ↦ ?_
    simp only [comp_f, inl_v_map_f_assoc,
      ι_succ_inl_v_mappingConeToMapBifunctor₂_f_assoc,
      Linear.units_smul_comp, Category.assoc, ι_mapBifunctorMap, ι_mapBifunctorMap_assoc,
      ι_succ_inl_v_mappingConeToMapBifunctor₂_f,
      NatTrans.naturality_assoc, Linear.comp_units_smul]
    rw [← Functor.map_comp_assoc, inl_v_map_f, Functor.map_comp_assoc]
  · simp only [← comp_f, inr_mappingConeToMapBifunctor₂_assoc, map_eq_mapOfHomotopy,
      triangleMapOfHomotopy_comm₂_assoc]
    simp [← mapBifunctorMap_comp, triangleMapOfHomotopy_comm₂]

end

variable [∀ (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ), HasMapBifunctor K L F]

/-- The signed shift identifies the totalized cone triangle with the cone triangle
of the totalized morphism. -/
def mapBifunctorTriangle₂Iso :
    mappingCone.triangle (mapBifunctorMap (𝟙 P) f F (.up ℤ)) ≅
      (F.map₂CochainComplex.obj P).mapTriangle.obj (mappingCone.triangle f) :=
  Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso (mappingConeToMapBifunctor₂ F P f))
    (by simp) (by simp)
    (by simpa [Functor.commShiftIso_map₂CochainComplex_hom_app] using
      (mappingConeToMapBifunctor₂_triangle_mor₃ F P f).symm)

@[simp]
lemma mapBifunctorTriangle₂Iso_hom_hom₃ :
    (mapBifunctorTriangle₂Iso F P f).hom.hom₃ = mappingConeToMapBifunctor₂ F P f := (rfl)

@[simp]
lemma mapBifunctorTriangle₂Iso_inv_hom₃ :
    (mapBifunctorTriangle₂Iso F P f).inv.hom₃ =
      CategoryTheory.inv (mappingConeToMapBifunctor₂ F P f) := (rfl)

@[simp]
lemma mapBifunctorTriangle₂Iso_hom_hom₁ :
    (mapBifunctorTriangle₂Iso F P f).hom.hom₁ = 𝟙 _ := (rfl)

@[simp]
lemma mapBifunctorTriangle₂Iso_hom_hom₂ :
    (mapBifunctorTriangle₂Iso F P f).hom.hom₂ = 𝟙 _ := (rfl)

@[simp]
lemma mapBifunctorTriangle₂Iso_inv_hom₁ :
    (mapBifunctorTriangle₂Iso F P f).inv.hom₁ = 𝟙 _ := (rfl)

@[simp]
lemma mapBifunctorTriangle₂Iso_inv_hom₂ :
    (mapBifunctorTriangle₂Iso F P f).inv.hom₂ = 𝟙 _ := (rfl)

end CategoryTheory.Functor
