/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback

/-!
# Abelian varieties in a tower of fields

In a tower `K → L → M`, extending scalars twice gives the same abelian variety up to a
canonical isomorphism. This lets us compare geometric properties after choosing different
algebraic closures. The comparison transports `AbelianScheme.baseChangeCompIsoOfEq`
through the equivalence between abelian schemes over fields and abelian varieties. It is a morphism
over `A`, and it carries the projection of the iterated base change to `A_L` to the projection
`A_M ⟶ A_L` attached to `L → M`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)
variable (L : Type u) [Field L] [Algebra K L]
variable (M : Type u) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- The canonical comparison from iterated to direct extension of scalars. -/
noncomputable def baseChangeTowerIso : (A.baseChange L).baseChange M ≅ A.baseChange M := by
  refine eqToIso ?_ ≪≫ AbelianScheme.toAbelianVarietyFunctor.mapIso
    ((AbelianScheme.ofAbelianVariety A).baseChangeCompIsoOfEq _
      (Spec.algebraMap_comp_algebraMap K L M)) ≪≫ eqToIso ?_
  all_goals
    simp only [AbelianScheme.toAbelianVarietyFunctor_obj, Spec.algebraMap,
      AbelianScheme.toAbelianVariety_baseChange, AbelianScheme.toAbelianVariety_ofAbelianVariety]

/-- On underlying schemes over `M`, the tower isomorphism is the pullback comparison. -/
@[simp]
theorem toOverHom_baseChangeTowerIso_hom :
    Hom.toOverHom (A.baseChangeTowerIso L M).hom =
      eqToHom (baseChange_toOver (A.baseChange L) M) ≫
      (Over.pullback (Spec.algebraMap L M)).map (eqToHom (baseChange_toOver A L)) ≫
      (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_algebraMap K L M)).hom.app A.toOver ≫
      eqToHom (baseChange_toOver A M).symm := by
  -- `toAbelianVarietyFunctor_map` would change the objects in the composite, so the underlying
  -- morphism is computed before the functor is unfolded.
  have hmap {X Y : AbelianScheme (Spec (.of M))} (f : X ⟶ Y) :
      Hom.toOverHom (AbelianScheme.toAbelianVarietyFunctor.map f) = AbelianScheme.toOverHom f :=
    (congrArg Hom.toOverHom (AbelianScheme.toAbelianVarietyFunctor_map f)).trans
      (AbelianScheme.toOverHom_toAbelianVarietyHom f)
  simp only [baseChangeTowerIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Hom.toOverHom_comp, hmap, AbelianScheme.toOverHom_baseChangeCompIsoOfEq_hom]
  simp only [Hom.toOverHom, eqToHom_map, eqToHom_trans_assoc]
  -- The field adapters preserve the underlying schemes and the transports agree by
  -- proof irrelevance.
  rfl

/-- The inverse comparison on underlying schemes over `M`. -/
@[simp]
theorem toOverHom_baseChangeTowerIso_inv :
    Hom.toOverHom (A.baseChangeTowerIso L M).inv =
      eqToHom (baseChange_toOver A M) ≫
      (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_algebraMap K L M)).inv.app A.toOver ≫
      (Over.pullback (Spec.algebraMap L M)).map (eqToHom (baseChange_toOver A L).symm) ≫
      eqToHom (baseChange_toOver (A.baseChange L) M).symm := by
  have : IsIso (Hom.toOverHom (A.baseChangeTowerIso L M).hom) :=
    Hom.toOverFunctor.map_isIso _
  apply (cancel_epi (Hom.toOverHom (A.baseChangeTowerIso L M).hom)).mp
  rw [← Hom.toOverHom_comp, Iso.hom_inv_id, Hom.toOverHom_id, toOverHom_baseChangeTowerIso_hom]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Iso.hom_inv_id_app_assoc]

/-- The identification of `(A_L)_M` with `A_M` is a morphism over `A`. -/
@[reassoc (attr := simp)]
theorem baseChangeTowerIso_hom_baseChangeπ :
    Hom.toSchemeHom (A.baseChangeTowerIso L M).hom ≫ A.baseChangeπ M =
      (A.baseChange L).baseChangeπ M ≫ A.baseChangeπ L := by
  have h := Over.mapGrpPullbackCompOfEq_hom_app_left_fst (Spec.algebraMap_comp_algebraMap K L M)
    (Grp.mk A.toOver) (eqToHom (baseChange_toOver A L))
    (eqToHom (baseChange_toOver (A.baseChange L) M))
  rw [Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app] at h
  rw [Hom.toSchemeHom, toOverHom_baseChangeTowerIso_hom]
  -- The transports along `baseChange_toOver A M` cancel.
  simp only [Over.comp_left, baseChangeπ_def, Over.eqToHom_left, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h ⊢
  -- In `h` the target of the last comparison is written as a pullback of group objects, so the
  -- composite is not split by `Over.comp_left`; by definition the two sides agree.
  exact h

/-- Under the identification of `(A_L)_M` with `A_M`, the projection to `A_L` is the one attached to
the structure map `L → M`. -/
@[reassoc (attr := simp)]
theorem baseChangeTowerIso_inv_baseChangeπ :
    Hom.toSchemeHom (A.baseChangeTowerIso L M).inv ≫ (A.baseChange L).baseChangeπ M =
      A.baseChangeMap (IsScalarTower.toAlgHom K L M) := by
  have h : Hom.toSchemeHom (A.baseChangeTowerIso L M).inv ≫
      Hom.toSchemeHom (A.baseChangeTowerIso L M).hom = 𝟙 _ := by
    rw [← Hom.toSchemeHom_comp, Iso.inv_hom_id, Hom.toSchemeHom_id]
  apply (A.isPullback_baseChangeπ L).hom_ext
  · rw [Category.assoc, ← baseChangeTowerIso_hom_baseChangeπ, reassoc_of% h,
      baseChangeMap_baseChangeπ]
  · simp only [Category.assoc, ((A.baseChange L).isPullback_baseChangeπ M).w, baseChangeMap_hom,
      reassoc_of% Hom.toSchemeHom_comp_hom (A.baseChangeTowerIso L M).inv,
      AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom]

/-- The comparison commutes with every homomorphism defined over the ground field. -/
@[reassoc (attr := simp)]
theorem baseChangeTowerIso_hom_naturality {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.baseChange (Hom.baseChange f L) M ≫ (B.baseChangeTowerIso L M).hom =
      (A.baseChangeTowerIso L M).hom ≫ Hom.baseChange f M := by
  apply Hom.toOverHom_injective
  rw [Hom.toOverHom_comp, Hom.toOverHom_comp]
  simp only [Hom.toOverHom_baseChange, toOverHom_baseChangeTowerIso_hom,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
  have h := (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_algebraMap K L M)).hom.naturality
    (Hom.toOverHom f)
  rw [Functor.comp_map] at h
  simp only [Spec.algebraMap] at h ⊢
  simp only [eqToHom_refl, Category.id_comp, reassoc_of% h]

end TauCeti.AlgebraicGeometry.AbelianVariety
