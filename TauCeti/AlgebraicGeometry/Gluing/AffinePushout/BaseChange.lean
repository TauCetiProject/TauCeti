/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.UniversalProperty
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AffineContraction
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.TensorProduct.Maps

import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.RingTheory.Pullback

/-!
# Base change of an affine pinching algebra

For two augmented algebras `A` and `B` over `R`, their affine pinching algebra is the pullback of
`A → R ← B`. After any coefficient extension `R → S`, this pullback is canonically the pullback of
the two scalar-extended augmentations `S ⊗[R] A → S ← S ⊗[R] B`. The comparison uses the two
branch sections, so no flatness assumption on `S` is needed. The induced ring pushout and affine
scheme pullback record the compatibility needed for affine clutching under base change.

Adapted from the GromovWitten contributors' [affine clutching base-change
module](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/BaseChange.lean), this supplies the affine algebra step toward [StableReduction/README.md §3.7, Self-clutching and the clutching obligations](https://github.com/TauCetiProject/TauCetiRoadmap/blob/612ea58978823e97f7221dc7a156310ff62c42da/TauCetiRoadmap/StableReduction/README.md#37-self-clutching-and-the-clutching-obligations).
-/

public section

open _root_.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry.AffinePushout

universe u

noncomputable section

section BaseChangedFiberProduct

variable {R S A B : Type u} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Algebra R S] [Algebra R A] [Algebra R B]

/-- The scalar-extended fibre product of two augmented algebras. -/
abbrev baseChangedFiberProduct (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    Subalgebra S ((S ⊗[R] A) × (S ⊗[R] B)) :=
  AlgHom.pullback (εA.sectionBaseChange S) (εB.sectionBaseChange S)

end BaseChangedFiberProduct

section Comparison

variable {R S A B : Type u}
variable [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
variable [Algebra R S] [Algebra R A] [Algebra R B]

variable (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

local notation "P" => AlgHom.pullback εA εB
local notation "AS" => S ⊗[R] A
local notation "BS" => S ⊗[R] B
local notation "PS" => S ⊗[R] P

private def branchSectionB : B →ₐ[R] P :=
  εA.pullbackLift εB ((Algebra.ofId R A).comp εB) (AlgHom.id R B) (by ext; simp)

private theorem branchSectionB_val (b : B) :
    (branchSectionB εA εB b).val = (algebraMap R A (εB b), b) := by
  simp only [branchSectionB, AlgHom.coe_pullbackLift_apply, AlgHom.id_apply,
    AlgHom.comp_apply, Algebra.ofId_apply]

private def branchSectionA_s : AS →ₐ[S] PS :=
  Algebra.TensorProduct.lTensor (S := S) S (AlgHom.branchContractionAlgHom εA εB)

private def branchSectionB_s : BS →ₐ[S] PS :=
  Algebra.TensorProduct.lTensor (S := S) S (branchSectionB εA εB)

private theorem branchSectionA_s_fst :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB)).comp (branchSectionA_s εA εB) =
      AlgHom.id S AS := by
  change
    (Algebra.TensorProduct.map (AlgHom.id S S) (εA.pullbackFst εB)).comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AlgHom.branchContractionAlgHom εA εB)) =
      AlgHom.id S AS
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [AlgHom.pullbackFst_comp_branchContractionAlgHom]
  simp

private theorem branchSectionA_s_snd :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB)).comp (branchSectionA_s εA εB) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := B)).comp
        (εA.sectionBaseChange S) := by
  change
    (Algebra.TensorProduct.map (AlgHom.id S S) (εA.pullbackSnd εB)).comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AlgHom.branchContractionAlgHom εA εB)) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := B)).comp
        (εA.sectionBaseChange S)
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [AlgHom.pullbackSnd_comp_branchContractionAlgHom]
  apply Algebra.TensorProduct.ext'
  intro s a
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    AlgHom.sectionBaseChange_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.ofId_apply]
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  simp [Algebra.smul_def, mul_comm]

private theorem branchSectionB_s_fst :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB)).comp (branchSectionB_s εA εB) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := A)).comp
        (εB.sectionBaseChange S) := by
  change
    (Algebra.TensorProduct.map (AlgHom.id S S) (εA.pullbackFst εB)).comp
        (Algebra.TensorProduct.map (AlgHom.id S S) (branchSectionB εA εB)) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := A)).comp
        (εB.sectionBaseChange S)
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [branchSectionB, AlgHom.pullbackFst_comp_pullbackLift]
  apply Algebra.TensorProduct.ext'
  intro s b
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    AlgHom.sectionBaseChange_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.ofId_apply]
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  simp [Algebra.smul_def, mul_comm]

private theorem branchSectionB_s_snd :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB)).comp (branchSectionB_s εA εB) =
      AlgHom.id S BS := by
  change
    (Algebra.TensorProduct.map (AlgHom.id S S) (εA.pullbackSnd εB)).comp
        (Algebra.TensorProduct.map (AlgHom.id S S) (branchSectionB εA εB)) =
      AlgHom.id S BS
  rw [← Algebra.TensorProduct.map_id_comp]
  simp [branchSectionB]

private theorem baseChange_condition :
    (εA.sectionBaseChange S).comp
        (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB)) =
      (εB.sectionBaseChange S).comp
        (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB)) := by
  calc
    _ = (εA.comp (εA.pullbackFst εB)).sectionBaseChange S :=
      AlgHom.sectionBaseChange_comp_lTensor εA (εA.pullbackFst εB) S
    _ = (εB.comp (εA.pullbackSnd εB)).sectionBaseChange S :=
      congrArg (fun f => f.sectionBaseChange S) (AlgHom.pullback_comm_sq εA εB)
    _ = _ := (AlgHom.sectionBaseChange_comp_lTensor εB (εA.pullbackSnd εB) S).symm

local notation "P'" => baseChangedFiberProduct (S := S) εA εB

/-- The canonical comparison map from the scalar extension of the pinching algebra. -/
def comparison : PS →ₐ[S] P' :=
  (εA.sectionBaseChange S).pullbackLift
    (εB.sectionBaseChange S)
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB))
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB))
    (baseChange_condition (S := S) εA εB)

@[simp]
theorem comparison_fst :
    ((εA.sectionBaseChange S).pullbackFst
      (εB.sectionBaseChange S)).comp (comparison (S := S) εA εB) =
      Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB) := by
  simp only [comparison, AlgHom.pullbackFst_comp_pullbackLift]

@[simp]
theorem comparison_snd :
    ((εA.sectionBaseChange S).pullbackSnd
      (εB.sectionBaseChange S)).comp (comparison (S := S) εA εB) =
      Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB) := by
  simp only [comparison, AlgHom.pullbackSnd_comp_pullbackLift]

@[simp]
theorem comparison_tmul (s : S) (p : P) :
    comparison (S := S) εA εB (s ⊗ₜ[R] p) =
      ⟨(s ⊗ₜ[R] p.val.1, s ⊗ₜ[R] p.val.2), by
        change εA.sectionBaseChange S (s ⊗ₜ[R] εA.pullbackFst εB p) =
          εB.sectionBaseChange S (s ⊗ₜ[R] εA.pullbackSnd εB p)
        have h := AlgHom.congr_fun (baseChange_condition (S := S) εA εB) (s ⊗ₜ[R] p)
        simpa only [AlgHom.comp_apply, Algebra.TensorProduct.lTensor,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using h⟩ := by
  apply Subtype.ext
  simp only [comparison, AlgHom.coe_pullbackLift_apply, Algebra.TensorProduct.lTensor,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.pullbackFst_apply,
    AlgHom.pullbackSnd_apply]

end Comparison

section Equivalence

variable {R S A B : Type u}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [Algebra R A] [Algebra R B]

variable (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

local notation "P" => AlgHom.pullback εA εB
local notation "AS" => S ⊗[R] A
local notation "BS" => S ⊗[R] B
local notation "PS" => S ⊗[R] P
local notation "P'" => baseChangedFiberProduct (S := S) εA εB

private def comparisonInvFun : P' → PS := fun x =>
  branchSectionA_s εA εB x.val.1 + branchSectionB_s εA εB x.val.2 -
    algebraMap S PS (εA.sectionBaseChange S x.val.1)

private theorem branch_decomposition (p : P) :
    AlgHom.branchContractionAlgHom εA εB p.val.1 + branchSectionB εA εB p.val.2 -
        algebraMap R P (εA p.val.1) = p := by
  have hp : εA p.val.1 = εB p.val.2 := by
    simpa only [AlgHom.pullbackFst_apply, AlgHom.pullbackSnd_apply] using
      (AlgHom.pullback_comm_sq_apply εA εB p)
  have hA : (AlgHom.branchContractionAlgHom εA εB p.val.1).val =
      (p.val.1, algebraMap R B (εA p.val.1)) := by
    apply Prod.ext
    · simpa only [AlgHom.pullbackFst_apply] using
        AlgHom.pullbackFst_branchContractionAlgHom_apply εA εB p.val.1
    · simpa only [AlgHom.pullbackSnd_apply] using
        AlgHom.pullbackSnd_branchContractionAlgHom_apply εA εB p.val.1
  apply Subtype.ext
  apply Prod.ext
  · simp only [hA, branchSectionB_val, AddSubgroupClass.coe_sub,
      AddMemClass.coe_add, SubalgebraClass.coe_algebraMap, Prod.algebraMap_apply,
      Prod.fst_sub, Prod.fst_add]
    rw [← hp]
    abel
  · simp only [hA, branchSectionB_val, AddSubgroupClass.coe_sub,
      AddMemClass.coe_add, SubalgebraClass.coe_algebraMap, Prod.algebraMap_apply,
      Prod.snd_sub, Prod.snd_add]
    abel

private theorem comparisonInvFun_add (x y : P') :
    comparisonInvFun (S := S) εA εB (x + y) =
      comparisonInvFun (S := S) εA εB x + comparisonInvFun (S := S) εA εB y := by
  simp only [comparisonInvFun, map_add, Subalgebra.coe_add, Prod.fst_add, Prod.snd_add]
  abel

private theorem comparisonInvFun_tmul (s : S) (p : P) :
    comparisonInvFun (S := S) εA εB
        (comparison (S := S) εA εB (s ⊗ₜ[R] p)) = s ⊗ₜ[R] p := by
  rw [comparison_tmul]
  change
    branchSectionA_s εA εB (s ⊗ₜ[R] p.val.1) +
        branchSectionB_s εA εB (s ⊗ₜ[R] p.val.2) -
      algebraMap S PS (εA.sectionBaseChange S (s ⊗ₜ[R] p.val.1)) = s ⊗ₜ[R] p
  simp only [branchSectionA_s, branchSectionB_s, Algebra.TensorProduct.lTensor,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.sectionBaseChange_tmul]
  rw [Algebra.TensorProduct.algebraMap_apply]
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  rw [mul_comm s, ← Algebra.smul_def, TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one]
  rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_sub]
  exact congrArg (fun q : P => s ⊗ₜ[R] q) (branch_decomposition εA εB p)

private theorem comparisonInvFun_comparison (z : PS) :
    comparisonInvFun (S := S) εA εB (comparison (S := S) εA εB z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul s p => exact comparisonInvFun_tmul (S := S) εA εB s p
  | add x y hx hy =>
      rw [map_add, comparisonInvFun_add, hx, hy]

private theorem comparison_comp_branchSectionA_s :
    (comparison (S := S) εA εB).comp (branchSectionA_s εA εB) =
      AlgHom.branchContractionAlgHom (εA.sectionBaseChange S) (εB.sectionBaseChange S) := by
  apply AlgHom.pullback_hom_ext
  · rw [← AlgHom.comp_assoc, comparison_fst, branchSectionA_s_fst,
      AlgHom.pullbackFst_comp_branchContractionAlgHom]
  · rw [← AlgHom.comp_assoc, comparison_snd, branchSectionA_s_snd,
      AlgHom.pullbackSnd_comp_branchContractionAlgHom]
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]

private theorem comparison_comp_branchSectionB_s :
    (comparison (S := S) εA εB).comp (branchSectionB_s εA εB) =
      branchSectionB (εA.sectionBaseChange S) (εB.sectionBaseChange S) := by
  apply AlgHom.pullback_hom_ext
  · rw [← AlgHom.comp_assoc, comparison_fst, branchSectionB_s_fst,
      branchSectionB, AlgHom.pullbackFst_comp_pullbackLift]
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]
  · rw [← AlgHom.comp_assoc, comparison_snd, branchSectionB_s_snd,
      branchSectionB, AlgHom.pullbackSnd_comp_pullbackLift]

private theorem comparison_comparisonInvFun (x : P') :
    comparison (S := S) εA εB (comparisonInvFun (S := S) εA εB x) = x := by
  calc
    comparison (S := S) εA εB (comparisonInvFun (S := S) εA εB x) =
        comparison (S := S) εA εB (branchSectionA_s εA εB x.val.1) +
          comparison (S := S) εA εB (branchSectionB_s εA εB x.val.2) -
            algebraMap S P' (εA.sectionBaseChange S x.val.1) := by
      simp only [comparisonInvFun, map_add, map_sub]
      rw [(comparison (S := S) εA εB).commutes]
    _ = AlgHom.branchContractionAlgHom (εA.sectionBaseChange S) (εB.sectionBaseChange S)
          x.val.1 + branchSectionB (εA.sectionBaseChange S) (εB.sectionBaseChange S)
            x.val.2 - algebraMap S P' (εA.sectionBaseChange S x.val.1) := by
      have hA := congrArg (fun f : AS →ₐ[S] P' => f x.val.1)
        (comparison_comp_branchSectionA_s (S := S) εA εB)
      have hB := congrArg (fun f : BS →ₐ[S] P' => f x.val.2)
        (comparison_comp_branchSectionB_s (S := S) εA εB)
      have hA' : comparison (S := S) εA εB (branchSectionA_s εA εB x.val.1) =
          AlgHom.branchContractionAlgHom (εA.sectionBaseChange S) (εB.sectionBaseChange S)
            x.val.1 := by
        simpa only [AlgHom.comp_apply] using hA
      have hB' : comparison (S := S) εA εB (branchSectionB_s εA εB x.val.2) =
          branchSectionB (εA.sectionBaseChange S) (εB.sectionBaseChange S) x.val.2 := by
        simpa only [AlgHom.comp_apply] using hB
      rw [hA', hB']
    _ = x := branch_decomposition (R := S) (A := AS) (B := BS)
      (εA.sectionBaseChange S) (εB.sectionBaseChange S) x

/-- Arbitrary coefficient base change preserves the affine pinching algebra. -/
def baseChangeEquiv : PS ≃ₐ[S] P' :=
  AlgEquiv.ofBijective (comparison (S := S) εA εB)
    (Function.bijective_iff_has_inverse.mpr
      ⟨comparisonInvFun (S := S) εA εB,
        comparisonInvFun_comparison (S := S) εA εB,
        comparison_comparisonInvFun (S := S) εA εB⟩)

@[simp]
theorem baseChangeEquiv_apply (z : PS) :
    baseChangeEquiv (S := S) εA εB z = comparison (S := S) εA εB z := by
  unfold baseChangeEquiv
  exact AlgEquiv.ofBijective_apply _ _ _

end Equivalence

section RingPushout

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B]
  (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

local notation "Q" => AlgHom.pullback εA εB
local notation "Q'" => baseChangedFiberProduct (S := S) εA εB

/-- The affine base-change square is a genuine pushout square of commutative rings. -/
theorem baseChange_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap R Q))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom
        (comparison (S := S) εA εB).baseChangeRingHom)
      (CommRingCat.ofHom (algebraMap S Q')) := by
  refine (CommRingCat.isPushout_tensorProduct R S Q).flip.of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (baseChangeEquiv (S := S) εA εB).toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    simp [AlgHom.baseChangeRingHom_apply, baseChangeEquiv_apply]
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change baseChangeEquiv (S := S) εA εB (s ⊗ₜ[R] (1 : Q)) =
      algebraMap S Q' s
    have hs := (baseChangeEquiv (S := S) εA εB).commutes s
    rw [Algebra.TensorProduct.algebraMap_apply] at hs
    exact hs

/-- The corresponding affine schemes form a cartesian square. -/
theorem baseChange_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (comparison (S := S) εA εB).baseChangeRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S Q')))
      (Spec.map (CommRingCat.ofHom (algebraMap R Q)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (baseChange_isPushout (S := S) εA εB)

end RingPushout
end
end AffinePushout
end AlgebraicGeometry
