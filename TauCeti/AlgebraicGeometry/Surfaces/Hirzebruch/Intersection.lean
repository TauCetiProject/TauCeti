/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.Surfaces.Hirzebruch.Basic

import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# Fibres and restriction degrees on Hirzebruch surfaces

Let `F_n = ℙ(𝒪 ⊕ 𝒪(n))` over a field `k`, with projection `π : F_n ⟶ ℙ¹_k`. Write
`f = π^* [𝒪_{ℙ¹}(1)]` and `s = [𝒪(1)] - n f` in the Picard group. We choose a parametrization
of each rational fibre by `ℙ¹_k` and prove that its map to the surface is a closed immersion.

For each class `a s + b f`, the degree of the pullback is `b - n a` along the zero section,
`b` along the infinity section and `a` along each rational fibre. These computations give
a retraction of `hirzebruchPicardIncl : ℤ × ℤ →+ Additive (LineBundleClass F_n)`.

Here `LineBundleClass.intersectionNumber` measures degree along a morphism from a curve.
Identifying `s` and `f` with the Cartier divisors of the section and fibre, and computing
the surface pairing on Picard classes, remain separate steps.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 2.
* C. Liedtke, *Algebraic surfaces in positive characteristic*, §4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry

section Fibres

variable (k : Type u) [Field k] (n : ℕ)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "ℒ" => fun m : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 m) inferInstance :
    InvertibleSheaf (projectiveLine k))

private abbrev hirzebruchQC : QuasicoherentSheaf (projectiveLine k) :=
  ⟨(hirzebruchBundle k n).obj.obj, inferInstance⟩

private abbrev hirzebruchSpecRingEquiv : Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

private def hirzebruchPullbackSummandIso (p : Spec (.of k) ⟶ projectiveLine k) (m : ℤ) :
    (Scheme.Modules.pullback p).obj (ℒ m).obj ≅
      (InvertibleSheaf.trivial (Spec (.of k))).obj :=
  let L : InvertibleSheaf (Spec (.of k)) := (InvertibleSheaf.pullback p).obj (ℒ m)
  eqToIso (InvertibleSheaf.pullback_obj_obj p (ℒ m)).symm ≪≫
    ((SheafOfModules.isInvertible (Spec (.of k))).ι.mapIso
      ((InvertibleSheaf.nonempty_iso_trivial_iff_free L).2 inferInstance).some)

private def hirzebruchPullbackTrivIso (p : Spec (.of k) ⟶ projectiveLine k) :
    ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)).obj ≅
      SheafOfModules.unit (Spec (.of k)).ringCatSheaf ⊞
        SheafOfModules.unit (Spec (.of k)).ringCatSheaf := by
  let F := Scheme.Modules.pullback p
  let A : (projectiveLine k).Modules := Proj.twistingSheaf 𝒜 0
  let B : (projectiveLine k).Modules := Proj.twistingSheaf 𝒜 (n : ℤ)
  let e : ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)).obj ≅ F.obj (A ⊞ B) :=
    eqToIso (QuasicoherentSheaf.pullback_obj_obj p (hirzebruchQC k n)) ≪≫
      F.mapIso (hirzebruchBundleObjIso k n)
  let U : (Spec (.of k)).Modules := SheafOfModules.unit (Spec (.of k)).ringCatSheaf
  let t0 : F.obj A ≅ U :=
    hirzebruchPullbackSummandIso k p 0 ≪≫ InvertibleSheaf.trivialObjIsoUnit (Spec (.of k))
  let tn : F.obj B ≅ U :=
    hirzebruchPullbackSummandIso k p (n : ℤ) ≪≫ InvertibleSheaf.trivialObjIsoUnit (Spec (.of k))
  let f : F.obj (A ⊞ B) ⟶ U ⊞ U :=
    biprod.lift (F.map (biprod.fst : A ⊞ B ⟶ A) ≫ t0.hom)
      (F.map (biprod.snd : A ⊞ B ⟶ B) ≫ tn.hom)
  let g : U ⊞ U ⟶ F.obj (A ⊞ B) :=
    biprod.desc (t0.inv ≫ F.map (biprod.inl : A ⟶ A ⊞ B))
      (tn.inv ≫ F.map (biprod.inr : B ⟶ A ⊞ B))
  have hfg : f ≫ g = 𝟙 (F.obj (A ⊞ B)) := by
    calc f ≫ g
        = (F.map (biprod.fst : A ⊞ B ⟶ A) ≫ t0.hom) ≫ (t0.inv ≫ F.map (biprod.inl : A ⟶ A ⊞ B)) +
          (F.map (biprod.snd : A ⊞ B ⟶ B) ≫ tn.hom) ≫ (tn.inv ≫ F.map (biprod.inr : B ⟶ A ⊞ B)) :=
          biprod.lift_desc
      _ = F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          simp only [Category.assoc, t0.hom_inv_id_assoc, tn.hom_inv_id_assoc, ← F.map_comp,
            F.map_add]
      _ = 𝟙 _ := by rw [biprod.total, F.map_id]
  have hgf : g ≫ f = 𝟙 (U ⊞ U) := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [f, g, ← F.map_comp_assoc]
      · simp [f, g, ← F.map_comp_assoc]
    · apply biprod.hom_ext
      · simp [f, g, ← F.map_comp_assoc]
      · simp [f, g, ← F.map_comp_assoc]
  exact e ≪≫ { hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }

private lemma hirzebruchPullbackSectionsEquiv_pair (p : Spec (.of k) ⟶ projectiveLine k) :
    Nonempty (((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)).obj) ≃ₗ[Γ(Spec (.of k), ⊤)]
      (Fin 2 → Γ(Spec (.of k), ⊤))) := by
  let S := Spec (.of k)
  let T : S.Opens := ⊤
  let U : S.Modules := SheafOfModules.unit S.ringCatSheaf
  let e := hirzebruchPullbackTrivIso k n p
  let F := Scheme.Modules.sectionsFunctor T
  let fst := (F.map (biprod.fst : U ⊞ U ⟶ U)).hom
  let snd := (F.map (biprod.snd : U ⊞ U ⟶ U)).hom
  let inl := (F.map (biprod.inl : U ⟶ U ⊞ U)).hom
  let inr := (F.map (biprod.inr : U ⟶ U ⊞ U)).hom
  have htot : ∀ s, inl (fst s) + inr (snd s) = s := fun s ↦ by
    have h := congrArg (fun φ ↦ (F.map φ).hom s) (biprod.total (X := U) (Y := U))
    rw [F.map_add, F.map_comp, F.map_comp, F.map_id, ModuleCat.hom_add, ModuleCat.hom_comp,
      ModuleCat.hom_comp, ModuleCat.hom_id] at h
    exact h
  have hif : ∀ x, fst (inl x) = x := fun x ↦ by
    have h := congrArg (fun (φ : U ⟶ U) ↦ (F.map φ).hom x) (biprod.inl_fst (X := U) (Y := U))
    rw [F.map_comp, F.map_id, ModuleCat.hom_comp, ModuleCat.hom_id] at h
    exact h
  have hrf : ∀ x, fst (inr x) = 0 := fun x ↦ by
    have h := congrArg (fun (φ : U ⟶ U) ↦ (F.map φ).hom x) (biprod.inr_fst (X := U) (Y := U))
    rw [F.map_comp, F.map_zero, ModuleCat.hom_comp, ModuleCat.hom_zero] at h
    exact h
  have his : ∀ x, snd (inl x) = 0 := fun x ↦ by
    have h := congrArg (fun (φ : U ⟶ U) ↦ (F.map φ).hom x) (biprod.inl_snd (X := U) (Y := U))
    rw [F.map_comp, F.map_zero, ModuleCat.hom_comp, ModuleCat.hom_zero] at h
    exact h
  have hrs : ∀ x, snd (inr x) = x := fun x ↦ by
    have h := congrArg (fun (φ : U ⟶ U) ↦ (F.map φ).hom x) (biprod.inr_snd (X := U) (Y := U))
    rw [F.map_comp, F.map_id, ModuleCat.hom_comp, ModuleCat.hom_id] at h
    exact h
  let pairEquiv : F.obj (U ⊞ U) ≃ₗ[Γ(S, T)] (Fin 2 → F.obj U) :=
    { toFun := fun s ↦ ![fst s, snd s]
      invFun := fun v ↦ inl (v 0) + inr (v 1)
      map_add' := fun s₁ s₂ ↦ funext fun i ↦ by fin_cases i <;> exact map_add _ _ _
      map_smul' := fun r s ↦ funext fun i ↦ by fin_cases i <;> exact map_smul _ _ _
      left_inv := htot
      right_inv := fun v ↦ funext fun i ↦ by
        fin_cases i
        · change fst (inl (v 0) + inr (v 1)) = v 0; rw [map_add, hif, hrf, add_zero]
        · change snd (inl (v 0) + inr (v 1)) = v 1; rw [map_add, his, hrs, zero_add] }
  exact ⟨(F.mapIso e).toLinearEquiv.trans pairEquiv⟩

private def hirzebruchPullbackSectionsMap (p : Spec (.of k) ⟶ projectiveLine k) :
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)).obj) →ₛₗ[
        (hirzebruchSpecRingEquiv k).toRingHom] (Fin 2 → k) :=
  { toFun := fun s i ↦
      hirzebruchSpecRingEquiv k ((hirzebruchPullbackSectionsEquiv_pair k n p).some s i)
    map_add' := fun s₁ s₂ ↦ funext fun i ↦ by simp [map_add]
    map_smul' := fun r s ↦ funext fun i ↦ by simp [map_smul, map_mul] }

private def hirzebruchPullbackSectionsMapInv (p : Spec (.of k) ⟶ projectiveLine k) :
    (Fin 2 → k) →ₛₗ[(hirzebruchSpecRingEquiv k).symm.toRingHom]
      ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)).obj) :=
  { toFun := fun w ↦ (hirzebruchPullbackSectionsEquiv_pair k n p).some.symm
      (fun i ↦ (hirzebruchSpecRingEquiv k).symm (w i))
    map_add' := fun w₁ w₂ ↦ by
      rw [← map_add]
      congr 1; funext i; exact map_add _ _ _
    map_smul' := fun r w ↦ by
      rw [← map_smul]
      congr 1; funext i; exact map_mul _ _ _ }

private lemma hirzebruchPullbackSectionsMap_inv (p : Spec (.of k) ⟶ projectiveLine k) (w) :
    hirzebruchPullbackSectionsMap k n p (hirzebruchPullbackSectionsMapInv k n p w) = w :=
  funext fun i ↦ by
    dsimp only [hirzebruchPullbackSectionsMap, hirzebruchPullbackSectionsMapInv,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp

private lemma hirzebruchPullbackSectionsMapInv_map (p : Spec (.of k) ⟶ projectiveLine k) (s) :
    hirzebruchPullbackSectionsMapInv k n p (hirzebruchPullbackSectionsMap k n p s) = s := by
  dsimp only [hirzebruchPullbackSectionsMap, hirzebruchPullbackSectionsMapInv,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp

private abbrev hirzebruchFibreAlg (p : Spec (.of k) ⟶ projectiveLine k) :=
  ((gradedSymmetricAlgebra (Spec (.of k))).obj
    ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))).obj

private def hirzebruchFibreGradedHom (p : Spec (.of k) ⟶ projectiveLine k) :
    (hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤ →+*ᵍ 𝒜 where
  toRingHom := (SymmetricAlgebra.mapₛₗ (hirzebruchPullbackSectionsMap k n p)).comp
    (gradedSymmetricAlgebraSectionsGradedHomInv
      ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
      (isAffineOpen_top (Spec (.of k)))).toRingHom
  map_mem hx :=
    SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _
      ((gradedSymmetricAlgebraSectionsGradedHomInv _ (isAffineOpen_top _)).map_mem hx)

private def hirzebruchFibreGradedHomInv (p : Spec (.of k) ⟶ projectiveLine k) :
    𝒜 →+*ᵍ (hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤ where
  toRingHom := (gradedSymmetricAlgebraSectionsGradedHom
      ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
      (isAffineOpen_top (Spec (.of k)))).toRingHom.comp
    (SymmetricAlgebra.mapₛₗ (hirzebruchPullbackSectionsMapInv k n p))
  map_mem hx :=
    (gradedSymmetricAlgebraSectionsGradedHom _ (isAffineOpen_top _)).map_mem
      (SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hx)

private lemma hirzebruchFibreGradedHom_comp_inv (p : Spec (.of k) ⟶ projectiveLine k) (x) :
    hirzebruchFibreGradedHom k n p (hirzebruchFibreGradedHomInv k n p x) = x := by
  let f := hirzebruchPullbackSectionsMap k n p
  let f' := hirzebruchPullbackSectionsMapInv k n p
  let g := gradedSymmetricAlgebraSectionsEquiv
    ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)) (isAffineOpen_top (Spec (.of k)))
  have hcomp : (SymmetricAlgebra.mapₛₗ f).comp (SymmetricAlgebra.mapₛₗ f') = RingHom.id _ :=
    (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ f' f LinearMap.id
      (fun r ↦ (hirzebruchSpecRingEquiv k).apply_symm_apply r)
      (hirzebruchPullbackSectionsMap_inv k n p)).trans <|
      SymmetricAlgebra.ringHom_ext (RingHom.ext fun r ↦ by simp [SymmetricAlgebra.mapₛₗ_algebraMap])
        (fun m ↦ by simp [SymmetricAlgebra.mapₛₗ_ι])
  dsimp only [hirzebruchFibreGradedHom, hirzebruchFibreGradedHomInv, GradedRingHom.coe_mk,
    RingHom.comp_apply]
  rw [show (gradedSymmetricAlgebraSectionsGradedHom
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
        (isAffineOpen_top (Spec (.of k)))).toRingHom (SymmetricAlgebra.mapₛₗ f' x) =
      g (SymmetricAlgebra.mapₛₗ f' x) from
        gradedSymmetricAlgebraSectionsGradedHom_apply _ _ _,
    show (gradedSymmetricAlgebraSectionsGradedHomInv
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
        (isAffineOpen_top (Spec (.of k)))).toRingHom (g (SymmetricAlgebra.mapₛₗ f' x)) =
      g.symm (g (SymmetricAlgebra.mapₛₗ f' x)) from
        gradedSymmetricAlgebraSectionsGradedHomInv_apply _ _ _,
    AlgEquiv.symm_apply_apply]
  exact RingHom.congr_fun hcomp x

private lemma hirzebruchFibreGradedHomInv_comp (p : Spec (.of k) ⟶ projectiveLine k) (x) :
    hirzebruchFibreGradedHomInv k n p (hirzebruchFibreGradedHom k n p x) = x := by
  let f := hirzebruchPullbackSectionsMap k n p
  let f' := hirzebruchPullbackSectionsMapInv k n p
  let g := gradedSymmetricAlgebraSectionsEquiv
    ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)) (isAffineOpen_top (Spec (.of k)))
  have hcomp : (SymmetricAlgebra.mapₛₗ f').comp (SymmetricAlgebra.mapₛₗ f) = RingHom.id _ :=
    (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ f f' LinearMap.id
      (fun r ↦ (hirzebruchSpecRingEquiv k).symm_apply_apply r)
      (hirzebruchPullbackSectionsMapInv_map k n p)).trans <|
      SymmetricAlgebra.ringHom_ext (RingHom.ext fun r ↦ by simp [SymmetricAlgebra.mapₛₗ_algebraMap])
        (fun m ↦ by simp [SymmetricAlgebra.mapₛₗ_ι])
  dsimp only [hirzebruchFibreGradedHom, hirzebruchFibreGradedHomInv, GradedRingHom.coe_mk,
    RingHom.comp_apply]
  rw [show (gradedSymmetricAlgebraSectionsGradedHomInv
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
        (isAffineOpen_top (Spec (.of k)))).toRingHom x = g.symm x from
        gradedSymmetricAlgebraSectionsGradedHomInv_apply _ _ _,
    show (gradedSymmetricAlgebraSectionsGradedHom
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
        (isAffineOpen_top (Spec (.of k)))).toRingHom
        (SymmetricAlgebra.mapₛₗ f' (SymmetricAlgebra.mapₛₗ f (g.symm x))) =
      g (SymmetricAlgebra.mapₛₗ f' (SymmetricAlgebra.mapₛₗ f (g.symm x))) from
        gradedSymmetricAlgebraSectionsGradedHom_apply _ _ _,
    show SymmetricAlgebra.mapₛₗ f' (SymmetricAlgebra.mapₛₗ f (g.symm x)) =
      g.symm x from RingHom.congr_fun hcomp (g.symm x), AlgEquiv.apply_symm_apply]

private def hirzebruchFibreChartIso (p : Spec (.of k) ⟶ projectiveLine k) :
    projectiveLine k ≅ Proj ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤) :=
  Proj.mapIso (hirzebruchFibreGradedHom k n p) (hirzebruchFibreGradedHomInv k n p)
    (hirzebruchFibreGradedHom_comp_inv k n p) (hirzebruchFibreGradedHomInv_comp k n p)

private lemma isIso_hirzebruchFibreCover (p : Spec (.of k) ⟶ projectiveLine k) :
    IsIso ((hirzebruchFibreAlg k n p).relativeProjCover.f
      ⟨⊤, isAffineOpen_top (Spec (.of k))⟩) := by
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  refine (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨(hirzebruchFibreAlg k n p).isOpenImmersion_relativeProjCover_f U, ⟨fun x ↦ ?_⟩⟩
  have hx : x ∈ ((hirzebruchFibreAlg k n p).relativeProjCover.f U).opensRange := by
    rw [← (hirzebruchFibreAlg k n p).relativeProjToBase_preimage U]
    trivial
  exact hx

/-- A chosen, noncanonical isomorphism identifying the fibre over the rational point
`p : Spec k ⟶ ℙ¹_k` (presented as the projective bundle of `p^*(𝒪 ⊕ 𝒪(n))` over `Spec k`) with
the projective line `ℙ¹_k`. -/
def hirzebruchFibreIso (p : Spec (.of k) ⟶ projectiveLine k) :
    projectiveLine k ≅
      projectiveBundle (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj
          ⟨(hirzebruchBundle k n).obj.obj, inferInstance⟩).obj :=
  hirzebruchFibreChartIso k n p ≪≫
    @asIso _ _ _ _ ((hirzebruchFibreAlg k n p).relativeProjCover.f
      ⟨⊤, isAffineOpen_top (Spec (.of k))⟩) (isIso_hirzebruchFibreCover k n p)

private lemma hirzebruchFibreIso_hom (p : Spec (.of k) ⟶ projectiveLine k) :
    (hirzebruchFibreIso k n p).hom =
      (hirzebruchFibreChartIso k n p).hom ≫
        (hirzebruchFibreAlg k n p).relativeProjCover.f ⟨⊤, isAffineOpen_top (Spec (.of k))⟩ :=
  rfl

/-- The fibre inclusion over `p`, parametrized by the choice of `hirzebruchFibreIso`. -/
def hirzebruchFibreInclusion (p : Spec (.of k) ⟶ projectiveLine k) :
    projectiveLine k ⟶ hirzebruchSurface k n :=
  (hirzebruchFibreIso k n p).hom ≫
    projectiveBundle.pullbackHom p ⟨(hirzebruchBundle k n).obj.obj, inferInstance⟩

private lemma hirzebruchFibreGradedHom_comp_algebraMap (p : Spec (.of k) ⟶ projectiveLine k)
    (r : Γ(Spec (.of k), ⊤)) :
    (hirzebruchFibreGradedHom k n p).gradedZeroRingHom
        (algebraMap Γ(Spec (.of k), ⊤) ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤ 0) r) =
      algebraMap k (𝒜 0) (hirzebruchSpecRingEquiv k r) := by
  apply Subtype.ext
  rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
    SetLike.GradeZero.coe_algebraMap]
  dsimp only [hirzebruchFibreGradedHom, GradedRingHom.coe_mk, RingHom.comp_apply]
  rw [show ((gradedSymmetricAlgebraSectionsGradedHomInv
      ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
      (isAffineOpen_top (Spec (.of k)))).toRingHom (algebraMap _ _ r)) =
      (gradedSymmetricAlgebraSectionsEquiv
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
        (isAffineOpen_top (Spec (.of k)))).symm (algebraMap _ _ r) from
    gradedSymmetricAlgebraSectionsGradedHomInv_apply _ _ _]
  have h1 : (gradedSymmetricAlgebraSectionsEquiv
      ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n))
      (isAffineOpen_top (Spec (.of k)))).symm (algebraMap _ _ r) = algebraMap _ _ r := by
    rw [AlgEquiv.symm_apply_eq]
    exact ((gradedSymmetricAlgebraSectionsEquiv _ _).commutes r).symm
  exact (congrArg (SymmetricAlgebra.mapₛₗ _) h1).trans (SymmetricAlgebra.mapₛₗ_algebraMap _ r)

/-- The fibre inclusion over `p` composes with the ruling projection to the constant map at `p`. -/
@[reassoc (attr := simp)]
theorem hirzebruchFibreInclusion_projection (p : Spec (.of k) ⟶ projectiveLine k) :
    hirzebruchFibreInclusion k n p ≫ hirzebruchProjection k n =
      (projectiveLine k ↘ Spec (.of k)) ≫ p := by
  rw [hirzebruchFibreInclusion, Category.assoc, hirzebruchProjection_def,
    projectiveBundle.pullbackHom_projection, ← Category.assoc]
  congr 1
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  have hhom := hirzebruchFibreIso_hom k n p
  calc (hirzebruchFibreIso k n p).hom ≫ projectiveBundle.projection (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)).obj
      = ((hirzebruchFibreChartIso k n p).hom ≫
          (hirzebruchFibreAlg k n p).relativeProjCover.f U) ≫
            (hirzebruchFibreAlg k n p).relativeProjToBase := by
        rw [hhom]; rfl
    _ = (hirzebruchFibreChartIso k n p).hom ≫
          ((hirzebruchFibreAlg k n p).relativeProjCover.f U ≫
            (hirzebruchFibreAlg k n p).relativeProjToBase) := Category.assoc _ _ _
    _ = (hirzebruchFibreChartIso k n p).hom ≫
          Proj.toSpecCoeff ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤) ≫
            U.property.fromSpec :=
        congrArg ((hirzebruchFibreChartIso k n p).hom ≫ ·)
          (CommMon.relativeProjCover_f_relativeProjToBase (hirzebruchFibreAlg k n p) U)
    _ = projectiveLine k ↘ Spec (.of k) := ?_
  rw [← Category.assoc, hirzebruchFibreChartIso, Proj.mapIso_hom,
    Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, SymmetricAlgebra.over_eq_projToSpec,
    ← Proj.toSpecCoeff_homogeneousSubmodule, Proj.toSpecCoeff_def, Category.assoc,
    Category.assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have hcomp : (hirzebruchFibreGradedHom k n p).gradedZeroRingHom.comp
      (algebraMap Γ(Spec (.of k), ⊤) ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤ 0)) =
      (algebraMap k (𝒜 0)).comp (hirzebruchSpecRingEquiv k).toRingHom :=
    RingHom.ext (hirzebruchFibreGradedHom_comp_algebraMap k n p)
  rw [hcomp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hfrom : Spec.map (CommRingCat.ofHom (hirzebruchSpecRingEquiv k).toRingHom) ≫
      U.property.fromSpec = 𝟙 (Spec (.of k)) := by
    have hspec : U.property.fromSpec =
        Spec.map (CommRingCat.ofHom (hirzebruchSpecRingEquiv k).symm.toRingHom) := by
      simp [U, IsAffineOpen.fromSpec_top, hirzebruchSpecRingEquiv]
      rfl
    rw [hspec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (hirzebruchSpecRingEquiv k).toRingHom.comp
        (hirzebruchSpecRingEquiv k).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun r ↦ (hirzebruchSpecRingEquiv k).apply_symm_apply r
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  rw [hfrom, Category.comp_id]

/-- For a `k`-rational point `p`, the fibre inclusion `ℙ¹_k ⟶ F_n` is a morphism over `Spec k`. -/
@[reassoc]
theorem hirzebruchFibreInclusion_over {p : Spec (.of k) ⟶ projectiveLine k}
    (hp : p ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    hirzebruchFibreInclusion k n p ≫ (hirzebruchSurface k n ↘ Spec (.of k)) =
      projectiveLine k ↘ Spec (.of k) := by
  rw [hirzebruchSurface_over, hirzebruchFibreInclusion_projection_assoc, hp, Category.comp_id]

/-- For a `k`-rational point `p`, the fibre inclusion `ℙ¹_k ⟶ F_n` is a closed immersion. -/
theorem isClosedImmersion_hirzebruchFibreInclusion {p : Spec (.of k) ⟶ projectiveLine k}
    (hp : p ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsClosedImmersion (hirzebruchFibreInclusion k n p) := by
  have : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  have : IsClosedImmersion (projectiveBundle.pullbackHom p (hirzebruchQC k n)) :=
    MorphismProperty.of_isPullback (projectiveBundle.isPullback p (hirzebruchQC k n)) ‹_›
  rw [hirzebruchFibreInclusion]
  infer_instance

private lemma hirzebruchFibreChartCover (p : Spec (.of k) ⟶ projectiveLine k) :
    ⨆ i : ULift.{u} (Fin 2), Proj.basicOpen
      ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤)
      (hirzebruchFibreGradedHomInv k n p (projectiveLine.coord k i.down)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hpx : (hirzebruchFibreChartIso k n p).inv x ∈
      ⨆ i : Fin 2, Proj.basicOpen 𝒜 (projectiveLine.coord k i) := by
    rw [projectiveLine.iSup_basicOpen_coord_eq_top]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hpx
  have hi' : x ∈ (hirzebruchFibreChartIso k n p).inv ⁻¹ᵁ
      Proj.basicOpen 𝒜 (projectiveLine.coord k i) := hi
  rw [hirzebruchFibreChartIso, Proj.mapIso_inv, Proj.map_preimage_basicOpen] at hi'
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i⟩, hi'⟩

/-- Pulling back `𝒪(1)` along any `k`-rational fibre inclusion gives `𝒪_{ℙ¹}(1)`. -/
theorem pullback_hirzebruchFibreInclusion_twistingSheaf_one
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (hirzebruchFibreInclusion k n p)
        (LineBundleClass.mk (hirzebruchTwistingSheaf k n 1)) =
      projectiveLine.twistingSheafClass k 1 := by
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  let Fp := (QuasicoherentSheaf.pullback p).obj (hirzebruchQC k n)
  rw [hirzebruchFibreInclusion, hirzebruchTwistingSheaf_def, ← LineBundleClass.pullback_comp]
  have h1 : LineBundleClass.pullback (projectiveBundle.pullbackHom p (hirzebruchQC k n))
      (LineBundleClass.mk (projectiveBundle.twistingSheaf (projectiveLine k)
        (hirzebruchBundle k n).obj.obj 1)) =
      LineBundleClass.mk (projectiveBundle.twistingSheaf (Spec (.of k)) Fp.obj 1) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      projectiveBundle.pullbackHomTwistingSheafIso p (hirzebruchQC k n) 1⟩
  let s : ULift.{u} (Fin 2) → _ := fun i ↦
    hirzebruchFibreGradedHomInv k n p (projectiveLine.coord k i.down)
  have hcov := hirzebruchFibreChartCover k n p
  have hinv_top : SheafOfModules.isInvertible
      (Proj ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤))
      (Proj.twistingSheaf ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤) 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top s
      (fun i ↦ (hirzebruchFibreGradedHomInv k n p).map_mem (projectiveLine.coord_mem k i.down))
      hcov 1
  have h2 := CommMon.pullback_relativeProjCover_f_mk_relativeProjTwistingSheaf
    (hirzebruchFibreAlg k n p) U 1
    (projectiveBundle.twistingSheaf (Spec (.of k)) Fp.obj 1).property hinv_top
  have h12 : LineBundleClass.pullback (hirzebruchFibreIso k n p).hom
      (LineBundleClass.mk (projectiveBundle.twistingSheaf (Spec (.of k)) Fp.obj 1)) =
      LineBundleClass.pullback (hirzebruchFibreChartIso k n p).hom
        (LineBundleClass.mk ⟨Proj.twistingSheaf
          ((hirzebruchFibreAlg k n p).gradedSectionsGrading ⊤) 1, hinv_top⟩) :=
    (congrArg (fun φ ↦ LineBundleClass.pullback φ _) (hirzebruchFibreIso_hom k n p)).trans <|
      (LineBundleClass.pullback_comp _ _ _).symm.trans <|
        congrArg (LineBundleClass.pullback (hirzebruchFibreChartIso k n p).hom) h2
  rw [h1, h12, hirzebruchFibreChartIso, Proj.mapIso_hom, LineBundleClass.pullback_mk,
    projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    Proj.pullbackTwistingSheafIso (hirzebruchFibreGradedHom k n p) _ s
      (fun i ↦ (hirzebruchFibreGradedHomInv k n p).map_mem (projectiveLine.coord_mem k i.down))
      hcov 1⟩

/-- Pulling back the fibre class `f` along any `k`-rational fibre inclusion gives the trivial
class. -/
@[simp]
theorem pullback_hirzebruchFibreInclusion_fibreClass (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (hirzebruchFibreInclusion k n p) (hirzebruchFibreClass k n) = 1 := by
  rw [hirzebruchFibreClass_def, LineBundleClass.pullback_comp,
    hirzebruchFibreInclusion_projection, ← LineBundleClass.pullback_comp,
    Subsingleton.elim (LineBundleClass.pullback p (projectiveLine.twistingSheafClass k 1)) 1,
    LineBundleClass.pullback_one]

/-- Pulling back `s = [𝒪(1)] - n f` along any `k`-rational fibre inclusion gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_hirzebruchFibreInclusion_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (hirzebruchFibreInclusion k n p)
        (hirzebruchNegativeSectionClass k n) =
      projectiveLine.twistingSheafClass k 1 := by
  rw [hirzebruchNegativeSectionClass_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_inv,
    pullback_hirzebruchFibreInclusion_twistingSheaf_one,
    pullback_hirzebruchFibreInclusion_fibreClass, inv_one, one_pow, mul_one]

end Fibres

/-! ### Degrees of restrictions to the sections and fibres of `F_n` -/

section IntersectionNumbers

variable (k : Type u) [Field k] (n : ℕ)

/-- The restriction of `𝒪(1)` to the zero section has degree `0`. -/
@[simp]
theorem intersectionNumber_hirzebruchSectionZero_twistingSheaf_one :
    LineBundleClass.intersectionNumber k (hirzebruchSectionZero k n)
        (LineBundleClass.mk (hirzebruchTwistingSheaf k n 1)) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchSectionZero_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the zero section has degree `1`. -/
@[simp]
theorem intersectionNumber_hirzebruchSectionZero_fibreClass :
    LineBundleClass.intersectionNumber k (hirzebruchSectionZero k n)
        (hirzebruchFibreClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchSectionZero_fibreClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `s` to the zero section has degree `-n`. -/
@[simp]
theorem intersectionNumber_hirzebruchSectionZero_negativeSectionClass :
    LineBundleClass.intersectionNumber k (hirzebruchSectionZero k n)
        (hirzebruchNegativeSectionClass k n) = -(n : ℤ) := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchSectionZero_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `𝒪(1)` to the infinity section has degree `n`. -/
@[simp]
theorem intersectionNumber_hirzebruchSectionInf_twistingSheaf_one :
    LineBundleClass.intersectionNumber k (hirzebruchSectionInf k n)
        (LineBundleClass.mk (hirzebruchTwistingSheaf k n 1)) = (n : ℤ) := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchSectionInf_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the infinity section has degree `1`. -/
@[simp]
theorem intersectionNumber_hirzebruchSectionInf_fibreClass :
    LineBundleClass.intersectionNumber k (hirzebruchSectionInf k n)
        (hirzebruchFibreClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchSectionInf_fibreClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `s` to the infinity section has degree `0`. -/
@[simp]
theorem intersectionNumber_hirzebruchSectionInf_negativeSectionClass :
    LineBundleClass.intersectionNumber k (hirzebruchSectionInf k n)
        (hirzebruchNegativeSectionClass k n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchSectionInf_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `𝒪(1)` to each rational fibre has degree `1`. -/
@[simp]
theorem intersectionNumber_hirzebruchFibreInclusion_twistingSheaf_one
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (hirzebruchFibreInclusion k n p)
        (LineBundleClass.mk (hirzebruchTwistingSheaf k n 1)) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchFibreInclusion_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to each rational fibre has degree `0`. -/
@[simp]
theorem intersectionNumber_hirzebruchFibreInclusion_fibreClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (hirzebruchFibreInclusion k n p)
        (hirzebruchFibreClass k n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_hirzebruchFibreInclusion_fibreClass,
    LineBundleClass.eulerDegree_one]

/-- The restriction of `s` to each rational fibre has degree `1`. -/
@[simp]
theorem intersectionNumber_hirzebruchFibreInclusion_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (hirzebruchFibreInclusion k n p)
        (hirzebruchNegativeSectionClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def,
    pullback_hirzebruchFibreInclusion_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `a s + b f` to the zero section has degree `b - n a`. -/
theorem intersectionNumber_hirzebruchSectionZero_zpow_mul (a b : ℤ) :
    LineBundleClass.intersectionNumber k (hirzebruchSectionZero k n)
        (hirzebruchNegativeSectionClass k n ^ a * hirzebruchFibreClass k n ^ b) =
      b - (n : ℤ) * a := by
  rw [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_hirzebruchSectionZero_negativeSectionClass,
    intersectionNumber_hirzebruchSectionZero_fibreClass]
  ring

/-- The restriction of `a s + b f` to the infinity section has degree `b`. -/
theorem intersectionNumber_hirzebruchSectionInf_zpow_mul (a b : ℤ) :
    LineBundleClass.intersectionNumber k (hirzebruchSectionInf k n)
        (hirzebruchNegativeSectionClass k n ^ a * hirzebruchFibreClass k n ^ b) = b := by
  rw [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_hirzebruchSectionInf_negativeSectionClass,
    intersectionNumber_hirzebruchSectionInf_fibreClass]
  ring

/-- The restriction of `a s + b f` to each rational fibre has degree `a`. -/
theorem intersectionNumber_hirzebruchFibreInclusion_zpow_mul
    (p : Spec (.of k) ⟶ projectiveLine k) (a b : ℤ) :
    LineBundleClass.intersectionNumber k (hirzebruchFibreInclusion k n p)
        (hirzebruchNegativeSectionClass k n ^ a * hirzebruchFibreClass k n ^ b) = a := by
  rw [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_hirzebruchFibreInclusion_negativeSectionClass,
    intersectionNumber_hirzebruchFibreInclusion_fibreClass]
  ring

end IntersectionNumbers

/-! ### Split injection `ℤ × ℤ ↪ Pic(F_n)` -/

section PicardSplitInjection

/-- The homomorphism `ℤ × ℤ →+ Additive (Pic(F_n))` sending `(a, b)` to `a s + b f`. -/
def hirzebruchPicardIncl (R : Type u) [CommRing R] (n : ℕ) :
    ℤ × ℤ →+ Additive (LineBundleClass (hirzebruchSurface R n)) where
  toFun p := Additive.ofMul
    (hirzebruchNegativeSectionClass R n ^ p.1 * hirzebruchFibreClass R n ^ p.2)
  map_zero' := by simp
  map_add' p q := by
    change Additive.ofMul
      (hirzebruchNegativeSectionClass R n ^ (p.1 + q.1) *
        hirzebruchFibreClass R n ^ (p.2 + q.2)) =
      Additive.ofMul
        ((hirzebruchNegativeSectionClass R n ^ p.1 * hirzebruchFibreClass R n ^ p.2) *
          (hirzebruchNegativeSectionClass R n ^ q.1 * hirzebruchFibreClass R n ^ q.2))
    congr 1
    simp only [zpow_add]
    exact mul_mul_mul_comm _ _ _ _

/-- Recover coordinates as `(a, d + n a)`, where `a` and `d` are the degrees of the restrictions
to the fibre over infinity and to the zero section, respectively. -/
def hirzebruchPicardRetract (k : Type u) [Field k] (n : ℕ) :
    Additive (LineBundleClass (hirzebruchSurface k n)) →+ ℤ × ℤ where
  toFun L :=
    let a := LineBundleClass.intersectionNumberHom k
      (hirzebruchFibreInclusion k n (projectiveLine.infinitySection k)) L
    let b := LineBundleClass.intersectionNumberHom k (hirzebruchSectionZero k n) L
    (a, b + (n : ℤ) * a)
  map_zero' := by simp
  map_add' L₁ L₂ := by
    ext
    · simp [map_add]
    · simp [map_add]; ring

/-- The retraction `hirzebruchPicardRetract` is a left inverse to `hirzebruchPicardIncl`. -/
@[simp]
theorem hirzebruchPicardRetract_comp_incl (k : Type u) [Field k] (n : ℕ) :
    (hirzebruchPicardRetract k n).comp (hirzebruchPicardIncl k n) = AddMonoidHom.id (ℤ × ℤ) := by
  ext ⟨a, b⟩
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hirzebruchPicardRetract,
      hirzebruchPicardIncl, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LineBundleClass.intersectionNumberHom_apply, toMul_ofMul,
      intersectionNumber_hirzebruchFibreInclusion_zpow_mul]
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hirzebruchPicardRetract,
      hirzebruchPicardIncl, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LineBundleClass.intersectionNumberHom_apply, toMul_ofMul,
      intersectionNumber_hirzebruchFibreInclusion_zpow_mul,
      intersectionNumber_hirzebruchSectionZero_zpow_mul]
    ring

/-- Evaluating the retraction on `a s + b f` recovers `(a, b)`. -/
@[simp]
theorem hirzebruchPicardRetract_apply_incl (k : Type u) [Field k] (n : ℕ) (a b : ℤ) :
    hirzebruchPicardRetract k n (hirzebruchPicardIncl k n (a, b)) = (a, b) :=
  DFunLike.congr_fun (hirzebruchPicardRetract_comp_incl k n) (a, b)

/-- Over any field `k`, the classes `s` and `f` generate a free abelian subgroup of rank two in
`Pic(F_n)`. -/
theorem injective_hirzebruchPicardIncl (k : Type u) [Field k] (n : ℕ) :
    Function.Injective (hirzebruchPicardIncl k n) :=
  Function.LeftInverse.injective (g := hirzebruchPicardRetract k n)
    (fun p ↦ DFunLike.congr_fun (hirzebruchPicardRetract_comp_incl k n) p)

end PicardSplitInjection

end TauCeti.AlgebraicGeometry
