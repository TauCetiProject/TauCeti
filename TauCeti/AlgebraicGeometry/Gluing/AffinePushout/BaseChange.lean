/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.UniversalProperty
public import Mathlib.RingTheory.TensorProduct.Basic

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
module](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/BaseChange.lean), this supplies the affine algebra step toward [StableReduction/README.md §3.7, Self-clutching and the clutching obligations](https://github.com/TauCetiProject/TauCetiRoadmap/blob/2995feba00c09d826ee1d3cd59b567181a981214/TauCetiRoadmap/StableReduction/README.md#37-self-clutching-and-the-clutching-obligations).
-/

public section

open _root_.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry.AffinePushout

universe u

noncomputable section

section BaseChangeMap

variable {R S C D : Type u} [CommSemiring R] [CommSemiring S] [Semiring C] [Semiring D]
  [Algebra R S] [Algebra R C] [Algebra R D]

/-- Extension of scalars of an algebra map, with the coefficient ring in the left tensor factor. -/
def baseChangeMap (f : C →ₐ[R] D) :
    S ⊗[R] C →ₐ[S] S ⊗[R] D :=
  Algebra.TensorProduct.map (R := R) (S := S) (AlgHom.id S S) f

@[simp]
theorem baseChangeMap_tmul (f : C →ₐ[R] D) (s : S) (c : C) :
    baseChangeMap (S := S) f (s ⊗ₜ[R] c) = s ⊗ₜ[R] f c := by
  simp [baseChangeMap]

end BaseChangeMap

section BaseChangeAugmentation

variable {R S A : Type u} [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra R A] (εA : A →ₐ[R] R)

local notation "AS" => S ⊗[R] A

/-- The augmentation after extension of scalars. -/
def baseChangeAugmentation : AS →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) ((Algebra.ofId R S).comp εA)
    (fun _ _ => Commute.all _ _)

@[simp]
theorem baseChangeAugmentation_tmul (s : S) (a : A) :
    baseChangeAugmentation (εA := εA) (s ⊗ₜ[R] a) = s * algebraMap R S (εA a) := by
  simp [baseChangeAugmentation]

end BaseChangeAugmentation

section BaseChangedFiberProduct

variable {R S A B : Type u} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Algebra R S] [Algebra R A] [Algebra R B]

/-- The scalar-extended fibre product of two augmented algebras. -/
abbrev baseChangedFiberProduct (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    Subalgebra S ((S ⊗[R] A) × (S ⊗[R] B)) :=
  AlgHom.pullback (baseChangeAugmentation (εA := εA))
    (baseChangeAugmentation (εA := εB))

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

private def branchSectionA : A →ₐ[R] P where
  toFun a := ⟨(a, algebraMap R B (εA a)), by simp⟩
  map_one' := by apply Subtype.ext; ext <;> simp
  map_mul' a b := by apply Subtype.ext; ext <;> simp
  map_zero' := by apply Subtype.ext; ext <;> simp
  map_add' a b := by apply Subtype.ext; ext <;> simp
  commutes' r := by apply Subtype.ext; ext <;> simp

private def branchSectionB : B →ₐ[R] P where
  toFun b := ⟨(algebraMap R A (εB b), b), by simp⟩
  map_one' := by apply Subtype.ext; ext <;> simp
  map_mul' a b := by apply Subtype.ext; ext <;> simp
  map_zero' := by apply Subtype.ext; ext <;> simp
  map_add' a b := by apply Subtype.ext; ext <;> simp
  commutes' r := by apply Subtype.ext; ext <;> simp

private theorem branchSectionA_fst :
    (εA.pullbackFst εB).comp (branchSectionA εA εB) = AlgHom.id R A := by
  ext a
  rfl

private theorem branchSectionA_snd : (εA.pullbackSnd εB).comp (branchSectionA εA εB) =
    (Algebra.ofId R B).comp εA := by
  ext a
  rfl

private theorem branchSectionB_fst : (εA.pullbackFst εB).comp (branchSectionB εA εB) =
    (Algebra.ofId R A).comp εB := by
  ext b
  rfl

private theorem branchSectionB_snd :
    (εA.pullbackSnd εB).comp (branchSectionB εA εB) = AlgHom.id R B := by
  ext b
  rfl

private def branchSectionA_s : AS →ₐ[S] PS :=
  baseChangeMap (S := S) (branchSectionA εA εB)

private def branchSectionB_s : BS →ₐ[S] PS :=
  baseChangeMap (S := S) (branchSectionB εA εB)

private theorem branchSectionA_s_fst :
    (baseChangeMap (S := S) (εA.pullbackFst εB)).comp (branchSectionA_s εA εB) =
      AlgHom.id S AS := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
      change s ⊗ₜ[R] a = s ⊗ₜ[R] a
      rfl
  | add x y hx hy =>
      rw [map_add, hx, hy]
      simp

private theorem branchSectionA_s_snd :
    (baseChangeMap (S := S) (εA.pullbackSnd εB)).comp (branchSectionA_s εA εB) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := B)).comp
        (baseChangeAugmentation (εA := εA)) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
      change s ⊗ₜ[R] algebraMap R B (εA a) =
        (s * algebraMap R S (εA a)) ⊗ₜ[R] 1
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      simp [Algebra.smul_def, mul_comm]
  | add x y hx hy =>
      rw [map_add, hx, hy, map_add]

private theorem branchSectionB_s_fst :
    (baseChangeMap (S := S) (εA.pullbackFst εB)).comp (branchSectionB_s εA εB) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := A)).comp
        (baseChangeAugmentation (εA := εB)) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
      change s ⊗ₜ[R] algebraMap R A (εB b) =
        (s * algebraMap R S (εB b)) ⊗ₜ[R] 1
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      simp [Algebra.smul_def, mul_comm]
  | add x y hx hy =>
      rw [map_add, hx, hy, map_add]

private theorem branchSectionB_s_snd :
    (baseChangeMap (S := S) (εA.pullbackSnd εB)).comp (branchSectionB_s εA εB) =
      AlgHom.id S BS := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
      change s ⊗ₜ[R] b = s ⊗ₜ[R] b
      rfl
  | add x y hx hy =>
      rw [map_add, hx, hy]
      simp

private theorem baseChange_condition :
    (baseChangeAugmentation (εA := εA)).comp
        (baseChangeMap (S := S) (εA.pullbackFst εB)) =
      (baseChangeAugmentation (εA := εB)).comp
        (baseChangeMap (S := S) (εA.pullbackSnd εB)) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s p =>
      change s * algebraMap R S (εA p.val.1) = s * algebraMap R S (εB p.val.2)
      have hp : εA p.val.1 = εB p.val.2 := by
        simpa only [AlgHom.pullbackFst_apply, AlgHom.pullbackSnd_apply] using
          (AlgHom.pullback_comm_sq_apply εA εB p)
      rw [hp]
  | add x y hx hy =>
      rw [map_add, hx, hy]
      simp

local notation "P'" => baseChangedFiberProduct (S := S) εA εB

/-- The canonical comparison map from the scalar extension of the pinching algebra. -/
def comparison : PS →ₐ[S] P' :=
  (baseChangeAugmentation (εA := εA)).pullbackLift
    (baseChangeAugmentation (εA := εB))
    (baseChangeMap (S := S) (εA.pullbackFst εB))
    (baseChangeMap (S := S) (εA.pullbackSnd εB))
    (baseChange_condition (S := S) εA εB)

@[simp]
theorem comparison_fst :
    ((baseChangeAugmentation (εA := εA)).pullbackFst
      (baseChangeAugmentation (εA := εB))).comp (comparison (S := S) εA εB) =
      baseChangeMap (S := S) (εA.pullbackFst εB) := by
  simp only [comparison, AlgHom.pullbackFst_comp_pullbackLift]

@[simp]
theorem comparison_snd :
    ((baseChangeAugmentation (εA := εA)).pullbackSnd
      (baseChangeAugmentation (εA := εB))).comp (comparison (S := S) εA εB) =
      baseChangeMap (S := S) (εA.pullbackSnd εB) := by
  simp only [comparison, AlgHom.pullbackSnd_comp_pullbackLift]

@[simp]
theorem comparison_tmul (s : S) (p : P) :
    comparison (S := S) εA εB (s ⊗ₜ[R] p) =
      ⟨(s ⊗ₜ[R] εA.pullbackFst εB p, s ⊗ₜ[R] εA.pullbackSnd εB p), by
        change s * algebraMap R S (εA p.val.1) = s * algebraMap R S (εB p.val.2)
        have hp : εA p.val.1 = εB p.val.2 := by
          simpa only [AlgHom.pullbackFst_apply, AlgHom.pullbackSnd_apply] using
            (AlgHom.pullback_comm_sq_apply εA εB p)
        rw [hp]⟩ := by
  apply Subtype.ext
  simp only [comparison, AlgHom.coe_pullbackLift_apply, baseChangeMap_tmul]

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
    algebraMap S PS (baseChangeAugmentation (εA := εA) x.val.1)

private theorem branch_decomposition (p : P) :
    branchSectionA εA εB p.val.1 + branchSectionB εA εB p.val.2 -
        algebraMap R P (εA p.val.1) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change p.val.1 + algebraMap R A (εB p.val.2) -
      algebraMap R A (εA p.val.1) = p.val.1
    have hp : εA p.val.1 = εB p.val.2 := by
      simpa only [AlgHom.pullbackFst_apply, AlgHom.pullbackSnd_apply] using
        (AlgHom.pullback_comm_sq_apply εA εB p)
    rw [← hp]
    abel
  · change algebraMap R B (εA p.val.1) + p.val.2 -
      algebraMap R B (εA p.val.1) = p.val.2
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
    (s ⊗ₜ[R] branchSectionA εA εB p.val.1) +
        (s ⊗ₜ[R] branchSectionB εA εB p.val.2) -
      algebraMap S PS (s * algebraMap R S (εA p.val.1)) = s ⊗ₜ[R] p
  rw [Algebra.TensorProduct.algebraMap_apply]
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  have hmul :
      (s * algebraMap R S (εA p.val.1)) ⊗ₜ[R] (1 : P) =
        (s ⊗ₜ[R] (1 : P)) *
          (algebraMap R S (εA p.val.1) ⊗ₜ[R] (1 : P)) := by
    symm
    convert Algebra.TensorProduct.tmul_mul_tmul (R := R) s
      (algebraMap R S (εA p.val.1)) (1 : P) (1 : P) using 1
    simp
  rw [hmul]
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul]
  rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_sub]
  exact congrArg (fun q : P => s ⊗ₜ[R] q) (branch_decomposition εA εB p)

private theorem comparisonInvFun_comparison (z : PS) :
    comparisonInvFun (S := S) εA εB (comparison (S := S) εA εB z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul s p => exact comparisonInvFun_tmul (S := S) εA εB s p
  | add x y hx hy =>
      rw [map_add, comparisonInvFun_add, hx, hy]

private theorem comparison_comparisonInvFun_fst (x : P') :
    (comparison (S := S) εA εB (comparisonInvFun (S := S) εA εB x)).val.1 = x.val.1 := by
  unfold comparison
  rw [AlgHom.coe_pullbackLift_apply]
  change
    (baseChangeMap (S := S) (εA.pullbackFst εB))
        (branchSectionA_s εA εB x.val.1 + branchSectionB_s εA εB x.val.2 -
          algebraMap S PS (baseChangeAugmentation (εA := εA) x.val.1)) = x.val.1
  simp only [map_add, map_sub]
  have hA :
      (baseChangeMap (S := S) (εA.pullbackFst εB))
          (branchSectionA_s εA εB x.val.1) = x.val.1 := by
    exact DFunLike.congr_fun (branchSectionA_s_fst (S := S) εA εB) x.val.1
  have hB :
      (baseChangeMap (S := S) (εA.pullbackFst εB))
          (branchSectionB_s εA εB x.val.2) =
        (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := A))
          (baseChangeAugmentation (εA := εB) x.val.2) := by
    exact DFunLike.congr_fun (branchSectionB_s_fst (S := S) εA εB) x.val.2
  have hc := (baseChangeMap (S := S) (εA.pullbackFst εB)).commutes
    (baseChangeAugmentation (εA := εA) x.val.1)
  rw [hA, hB, hc]
  simp only [Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.algebraMap_apply]
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  have hx := x.property
  change baseChangeAugmentation (εA := εA) x.val.1 =
    baseChangeAugmentation (εA := εB) x.val.2 at hx
  have hx' := congrArg (fun t : S => t ⊗ₜ[R] (1 : A)) hx
  change x.val.1 +
    (baseChangeAugmentation (εA := εB) x.val.2 ⊗ₜ[R] (1 : A)) -
      (baseChangeAugmentation (εA := εA) x.val.1 ⊗ₜ[R] (1 : A)) = x.val.1
  rw [hx']
  abel

private theorem comparison_comparisonInvFun_snd (x : P') :
    (comparison (S := S) εA εB (comparisonInvFun (S := S) εA εB x)).val.2 = x.val.2 := by
  unfold comparison
  rw [AlgHom.coe_pullbackLift_apply]
  change
    (baseChangeMap (S := S) (εA.pullbackSnd εB))
        (branchSectionA_s εA εB x.val.1 + branchSectionB_s εA εB x.val.2 -
          algebraMap S PS (baseChangeAugmentation (εA := εA) x.val.1)) = x.val.2
  simp only [map_add, map_sub]
  have hA :
      (baseChangeMap (S := S) (εA.pullbackSnd εB))
          (branchSectionA_s εA εB x.val.1) =
        (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := B))
          (baseChangeAugmentation (εA := εA) x.val.1) := by
    exact DFunLike.congr_fun (branchSectionA_s_snd (S := S) εA εB) x.val.1
  have hB :
      (baseChangeMap (S := S) (εA.pullbackSnd εB))
          (branchSectionB_s εA εB x.val.2) = x.val.2 := by
    exact DFunLike.congr_fun (branchSectionB_s_snd (S := S) εA εB) x.val.2
  have hc := (baseChangeMap (S := S) (εA.pullbackSnd εB)).commutes
    (baseChangeAugmentation (εA := εA) x.val.1)
  rw [hA, hB, hc]
  simp only [Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.algebraMap_apply]
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  have hx := x.property
  change baseChangeAugmentation (εA := εA) x.val.1 =
    baseChangeAugmentation (εA := εB) x.val.2 at hx
  have hx' := congrArg (fun t : S => t ⊗ₜ[R] (1 : B)) hx
  change
    (baseChangeAugmentation (εA := εA) x.val.1 ⊗ₜ[R] (1 : B)) + x.val.2 -
      (baseChangeAugmentation (εA := εA) x.val.1 ⊗ₜ[R] (1 : B)) = x.val.2
  rw [hx']
  abel

private theorem comparison_comparisonInvFun (x : P') :
    comparison (S := S) εA εB (comparisonInvFun (S := S) εA εB x) = x := by
  apply Subtype.ext
  exact Prod.ext (comparison_comparisonInvFun_fst (S := S) εA εB x)
    (comparison_comparisonInvFun_snd (S := S) εA εB x)

/-- Arbitrary coefficient base change preserves the affine pinching algebra. -/
def baseChangeEquiv : PS ≃ₐ[S] P' :=
  AlgEquiv.ofBijective (comparison (S := S) εA εB) (by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg (comparisonInvFun (S := S) εA εB) hxy
      simpa only [comparisonInvFun_comparison] using this
    · intro y
      exact ⟨comparisonInvFun (S := S) εA εB y,
        comparison_comparisonInvFun (S := S) εA εB y⟩)

/-- The ring map induced by the canonical comparison after including the original pinching ring. -/
def baseChangeRingHom : P →+* P' :=
  (baseChangeEquiv (S := S) εA εB).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight : P →ₐ[R] PS).toRingHom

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
      (CommRingCat.ofHom (baseChangeRingHom (S := S) εA εB))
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
    rfl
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
      (Spec.map (CommRingCat.ofHom (baseChangeRingHom (S := S) εA εB)))
      (Spec.map (CommRingCat.ofHom (algebraMap S Q')))
      (Spec.map (CommRingCat.ofHom (algebraMap R Q)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (baseChange_isPushout (S := S) εA εB)

end RingPushout
end
end AffinePushout
end AlgebraicGeometry
