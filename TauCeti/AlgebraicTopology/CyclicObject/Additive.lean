/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# Cyclic mixed complexes and additive functors

An additive functor commutes with the alternating face differential and with the signed norm
and extra degeneracy defining Connes' operator. The comparison also commutes with extension
by zero to negative cyclic degrees.
-/

public section

open AlgebraicTopology CategoryTheory Limits ComplexShape HomologicalComplex

namespace TauCeti.CyclicObject

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (X : CyclicObject C) (F : C ⥤ D) [F.Additive]

local notation "e" => embeddingDownNatDownInt

/-- An additive functor preserves the signed rotation. -/
@[simp]
lemma map_cyclicOperator (n : ℕ) :
    (X.map F).toPrecyclic.cyclicOperator n =
      F.mapEnd _ (X.toPrecyclic.cyclicOperator n) := by
  ext
  simp [PrecyclicObject.cyclicOperator_asHom, CyclicObject.toPrecyclic]

/-- An additive functor preserves the cyclic norm. -/
@[simp]
lemma map_cyclicNorm (n : ℕ) :
    (X.map F).toPrecyclic.cyclicNorm n = F.mapEnd _ (X.toPrecyclic.cyclicNorm n) := by
  ext
  simp only [PrecyclicObject.cyclicNorm_def, End.sum_asHom, Functor.mapEnd_apply_asHom,
    Functor.map_sum, map_cyclicOperator]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg End.asHom (((F.mapEnd _).map_pow (X.toPrecyclic.cyclicOperator n) i).symm)

/-- The Hochschild complex of a cyclic object commutes with applying an additive functor. -/
noncomputable def mapHochschildComplexIso :
    (F.mapHomologicalComplex _).obj X.toPrecyclic.hochschildComplex ≅
      (X.map F).toPrecyclic.hochschildComplex :=
  (F.mapHomologicalComplex _).mapIso X.hochschildComplexIso ≪≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.toSimplicial ≪≫
    (X.map F).hochschildComplexIso.symm

/-- At each cyclic degree the Hochschild comparison is the identity. -/
@[simp]
lemma mapHochschildComplexIso_hom_f (n : ℕ) :
    (X.mapHochschildComplexIso F).hom.f n = 𝟙 (F.obj (X.toPrecyclic.obj n)) := by
  have h : (X.mapHochschildComplexIso F).hom.f n =
      𝟙 (F.obj (X.toPrecyclic.obj n)) ≫ (X.map F).hochschildComplexIso.symm.hom.f n := by
    simp [mapHochschildComplexIso]
  exact h.trans ((Category.id_comp _).trans ((X.map F).hochschildComplexIso_inv_f n))

variable [HasZeroObject C] [HasZeroObject D]

/-- The underlying comparison extends the Hochschild comparison by zero. -/
private noncomputable def mapExtendedHochschildIso :
    (F.mapHomologicalComplex _).obj X.mixedComplex.complex ≅ (X.map F).mixedComplex.complex :=
  mapExtendIso F X.toPrecyclic.hochschildComplex e ≪≫
    (embeddingDownNatDownInt.extendFunctor D).mapIso (X.mapHochschildComplexIso F)

private lemma mapExtendedHochschildIso_comm_B (i j : ℤ) :
    (mapExtendedHochschildIso X F).hom.f i ≫ (X.map F).mixedComplex.B i j =
      F.map (X.mixedComplex.B i j) ≫ (mapExtendedHochschildIso X F).hom.f j := by
  by_cases hij : i + 1 = j
  · obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
    · obtain rfl : j = (n + 1 : ℕ) := hij.symm
      have hn := embeddingDownNatDownInt_f n
      have hn' := embeddingDownNatDownInt_f (n + 1)
      have hT : (1 - (X.map F).toPrecyclic.cyclicOperator (n + 1)).asHom =
          F.map (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom := by
        simp only [End.sub_asHom, End.one_asHom, F.map_sub, F.map_id]
        exact congrArg (𝟙 _ - ·) (congrArg End.asHom (X.map_cyclicOperator F (n + 1)))
      simp only [mapExtendedHochschildIso, Iso.trans_hom, Functor.mapIso_hom, comp_f,
        mapExtendIso_hom_f F _ e hn, mapExtendIso_hom_f F _ e hn',
        ComplexShape.Embedding.extendFunctor_map, extendMap_f _ e hn, extendMap_f _ e hn',
        mapHochschildComplexIso_hom_f, mixedComplex_B, hT, map_cyclicNorm, map_extraDegeneracy,
        Functor.mapEnd_apply_asHom, F.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc,
        Iso.inv_hom_id_assoc]
      let a : _ ⟶ F.obj (X.toPrecyclic.obj n) :=
        F.map (X.toPrecyclic.hochschildComplex.extendXIso e hn).hom
      let E : _ ≅ F.obj (X.toPrecyclic.obj n) :=
        (X.map F).toPrecyclic.hochschildComplex.extendXIso e hn
      let b := F.map (X.toPrecyclic.cyclicNorm n).asHom
      let s := F.map (X.extraDegeneracy n)
      let t := F.map (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom
      let k : F.obj (X.toPrecyclic.obj (n + 1)) ⟶ _ :=
        ((X.map F).toPrecyclic.hochschildComplex.extendXIso e hn').inv
      -- Use the common degree objects for the two composites to cancel the extension isomorphism.
      change a ≫ (𝟙 _ ≫ E.inv) ≫ E.hom ≫ (b ≫ s ≫ t) ≫ k =
        a ≫ b ≫ s ≫ t ≫ 𝟙 _ ≫ k
      simp
    · exact (F.map_isZero (X.isZero_mixedComplex_X_of_neg hi)).eq_of_src _ _
  · rw [(X.map F).mixedComplex.shape_B i j hij, X.mixedComplex.shape_B i j hij, F.map_zero,
      comp_zero, zero_comp]

/-- Forming the mixed complex of a cyclic object commutes with applying an additive functor. -/
noncomputable def mapMixedComplexIso :
    F.mapMixedComplex.obj X.mixedComplex ≅ (X.map F).mixedComplex :=
  MixedComplex.isoMk (mapExtendedHochschildIso X F) (mapExtendedHochschildIso_comm_B X F)

end TauCeti.CyclicObject
