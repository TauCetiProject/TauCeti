/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.FiltrationDetection
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Abel

/-!
# The compact-block action on detection tensors

The compact block acts on the cyclic span and on each dual matrix factor. Contraction of
a leading dual factor converts its Lie action to the negative action on the argument.
-/

public section

namespace TauCeti

open Finset Matrix Submodule
open scoped TensorProduct InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

/-- The complex Lie algebra of matrices supported on the equal-sign blocks. -/
def glCompactBlock (ε : n → Bool) : LieSubalgebra ℂ (Matrix n n ℂ) where
  carrier := {A | ∀ i j, ε i ≠ ε j → A i j = 0}
  add_mem' hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' := by simp
  smul_mem' c _ hA i j hij := by simp [hA i j hij]
  lie_mem' {A B} hA hB := by
    intro i j hij
    change (A * B - B * A) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hzero (U V : Matrix n n ℂ)
        (hU : ∀ a b, ε a ≠ ε b → U a b = 0)
        (hV : ∀ a b, ε a ≠ ε b → V a b = 0) :
        (∑ k, U i k * V k j) = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hik : ε i = ε k
      · have hkj : ε k ≠ ε j := fun h ↦ hij (hik.trans h)
        rw [hV k j hkj, mul_zero]
      · rw [hU i k hik, zero_mul]
    rw [hzero A B hA hB, hzero B A hB hA, sub_self]

/-- A compact-block matrix vanishes on every opposite-sign pair. -/
theorem glCompactBlock_apply_eq_zero (A : glCompactBlock ε) {a b : n} (hab : ε a ≠ ε b) :
    (A : Matrix n n ℂ) a b = 0 :=
  A.property a b hab

/-- A compact matrix unit, considered as an element of the compact-block Lie algebra. -/
def glCompactBlockSingle (ε : n → Bool) (a b : n) (hab : ε a = ε b) :
    glCompactBlock ε :=
  ⟨single a b 1, by
    intro i j hij
    by_cases hi : i = a
    · subst i
      by_cases hj : j = b
      · subst j
        exact (hij hab).elim
      · simp [Ne.symm hj]
    · simp [Ne.symm hi]⟩

/-- A compact matrix unit has the ordinary matrix unit as its underlying matrix. -/
@[simp]
theorem coe_glCompactBlockSingle (a b : n) (hab : ε a = ε b) :
    (glCompactBlockSingle ε a b hab : Matrix n n ℂ) = single a b 1 := by
  unfold glCompactBlockSingle
  rfl

private theorem compactBlock_mapsTo {S : Submodule ℂ H}
    (hS : ∀ a b, ε a = ε b → ∀ y ∈ S, ρ (single a b 1) y ∈ S)
    (A : glCompactBlock ε) (y : H) (hy : y ∈ S) : ρ (A : Matrix n n ℂ) y ∈ S := by
  have hA : ∀ i j, ε i ≠ ε j → (A : Matrix n n ℂ) i j = 0 := A.property
  rw [matrix_eq_sum_single (A : Matrix n n ℂ)]
  simp only [map_sum, LinearMap.sum_apply]
  refine S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ ?_
  by_cases hij : ε i = ε j
  · rw [← mul_one ((A : Matrix n n ℂ) i j), ← smul_eq_mul, ← Matrix.smul_single,
      map_smul, LinearMap.smul_apply]
    exact S.smul_mem _ (hS i j hij y hy)
  · rw [hA i j hij, Matrix.single_zero, map_zero, LinearMap.zero_apply]
    exact S.zero_mem

/-- The compact action on the cyclic span, obtained by restricting the given representation. -/
def glCompactBlockSpanAction (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) : glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (glBlockSpan ρ ε x) where
  toFun A := (ρ (A : Matrix n n ℂ)).restrict (fun y hy ↦
    compactBlock_mapsTo (fun _ _ hab _ hv ↦ map_single_mem_glBlockSpan ρ hab hv) A y hy)
  map_add' A B := LinearMap.ext fun y ↦ Subtype.ext (by
    change ρ ((A : Matrix n n ℂ) + (B : Matrix n n ℂ)) y = _
    rw [map_add, LinearMap.add_apply]
    rfl)
  map_smul' c A := LinearMap.ext fun y ↦ Subtype.ext (by
    change ρ (c • (A : Matrix n n ℂ)) y = _
    rw [map_smul, LinearMap.smul_apply]
    rfl)
  map_lie' {A B} := LinearMap.ext fun y ↦ Subtype.ext (by
    change ρ ⁅(A : Matrix n n ℂ), (B : Matrix n n ℂ)⁆ y = _
    rw [LieHom.map_lie]
    rfl)

/-- The restricted compact action agrees with the ambient action on the cyclic span. -/
@[simp]
theorem coe_glCompactBlockSpanAction_apply
    (A : glCompactBlock ε) (y : glBlockSpan ρ ε x) :
    (glCompactBlockSpanAction ρ ε x A y : H) = ρ (A : Matrix n n ℂ) y := by
  unfold glCompactBlockSpanAction
  rfl

/-- Projection to the cyclic span intertwines the compact action. -/
theorem glBlockSpan_projection_map_compact
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (A : glCompactBlock ε) (y : H) :
    (glBlockSpan ρ ε x).orthogonalProjectionOnto (ρ (A : Matrix n n ℂ) y) =
      glCompactBlockSpanAction ρ ε x A ((glBlockSpan ρ ε x).orthogonalProjectionOnto y) := by
  let S := glBlockSpan ρ ε x
  let P := S.orthogonalProjectionOnto
  apply Subtype.ext
  change S.starProjection (ρ (A : Matrix n n ℂ) y) = ρ (A : Matrix n n ℂ) (S.starProjection y)
  apply S.eq_starProjection_of_mem_orthogonal
  · exact (glCompactBlockSpanAction ρ ε x A (P y)).property
  · rw [← map_sub]
    refine compactBlock_mapsTo (fun a b hab v hv ↦ ?_) A _
      (S.sub_starProjection_mem_orthogonal y)
    intro u hu
    have he := hρ.inner_eq hab.symm u v
    rw [ite_eq_left hab.symm, one_mul] at he
    rw [← he]
    exact hv _ (map_single_mem_glBlockSpan ρ hab.symm hu)

section Tensor

variable {L V M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]

/-- Contraction of an actual dual tensor factor obeys the contragredient action formula. -/
theorem dualTensorHom_lie_apply (a : L) (u : Module.Dual ℂ V ⊗[ℂ] M) (X : V) :
    dualTensorHom ℂ V M ⁅a, u⁆ X =
      ⁅a, dualTensorHom ℂ V M u X⁆ - dualTensorHom ℂ V M u ⁅a, X⁆ := by
  induction u using TensorProduct.inductionOn with
  | tmul f m =>
    rw [TensorProduct.LieModule.lie_tmul_right]
    simp only [map_add, LinearMap.add_apply, dualTensorHom_apply, Module.Dual.lie_apply,
      neg_smul, lie_smul, sub_eq_add_neg, add_comm]
  | add u v hu hv =>
    simp only [lie_add, map_add, LinearMap.add_apply, hu, hv]
    abel

end Tensor

section Tower

universe u

/-- The scalar module of degree `t` is a tower of `t` actual leading dual tensor factors,
with `M` at the right end. -/
noncomputable abbrev detectionTensorSpace (V M : ModuleCat.{u} ℂ) :
    ℕ → ModuleCat.{u} ℂ
  | 0 => M
  | t + 1 => ModuleCat.of ℂ (Module.Dual ℂ V ⊗[ℂ] detectionTensorSpace V M t)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V M : ModuleCat.{u} ℂ}
  [LieRingModule L V] [LieModule ℂ L V] [LieRingModule L M] [LieModule ℂ L M]

/-- A Lie ring action and its compatibility with complex scalar multiplication. -/
structure TensorLieAction (L : Type*) [LieRing L] [LieAlgebra ℂ L] (M : ModuleCat ℂ) where
  /-- The bracket action on the underlying additive group. -/
  [ringModule : LieRingModule L M]
  /-- Scalar compatibility for the bracket action. -/
  linearAction : LieModule ℂ L M

/-- The recursive diagonal Lie module structure of the detection tensor tower. -/
@[expose]
noncomputable def detectionTensorLieAction :
    (t : ℕ) → TensorLieAction L (detectionTensorSpace V M t)
  | 0 => { ringModule := ‹LieRingModule L M›, linearAction := ‹LieModule ℂ L M› }
  | t + 1 =>
    let prev := detectionTensorLieAction t
    let _ := prev.ringModule
    let _ := prev.linearAction
    { ringModule := TensorProduct.LieModule.lieRingModule
      linearAction := TensorProduct.LieModule.lieModule }

/-- Each higher degree uses the ordinary diagonal action on a binary tensor product. -/
noncomputable instance detectionTensorLieRingModule (t : ℕ) :
    LieRingModule L (detectionTensorSpace V M t) :=
  (detectionTensorLieAction t (L := L) (V := V) (M := M)).ringModule

/-- The diagonal action on the detection tensor tower is complex linear. -/
noncomputable instance detectionTensorLieModule (t : ℕ) :
    LieModule ℂ L (detectionTensorSpace V M t) :=
  (detectionTensorLieAction t (L := L) (V := V) (M := M)).linearAction

section Map

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ V]

/-- Lift a projection through `t` slots. Contraction against a leading argument `X`
applies the corresponding matrix action before applying the map of degree `t - 1`. -/
noncomputable def detectionTensorMap (act : V →ₗ[ℂ] Module.End ℂ U) (P : U →ₗ[ℂ] M) :
    (t : ℕ) → U →ₗ[ℂ] detectionTensorSpace V M t
  | 0 => P
  | t + 1 =>
    ((dualTensorHomEquiv ℂ V (detectionTensorSpace V M t)).symm.toLinearMap).comp
      ((LinearMap.llcomp ℂ V U (detectionTensorSpace V M t) (detectionTensorMap act P t)).comp
        act.flip)

/-- Contraction removes the leading dual factor of the detection tensor. -/
theorem dualTensorHom_detectionTensorMap_succ (act : V →ₗ[ℂ] Module.End ℂ U)
    (P : U →ₗ[ℂ] M) (t : ℕ) (y : U) (X : V) :
    dualTensorHom ℂ V (detectionTensorSpace V M t) (detectionTensorMap act P (t + 1) y) X =
      detectionTensorMap act P t (act X y) := by
  rw [detectionTensorMap]
  simp

variable [LieRingModule L U]

/-- A bilinear action satisfying the commutator rule lifts an equivariant projection to an
equivariant map into every degree of the actual dual tensor tower. -/
theorem detectionTensorMap_map_lie (act : V →ₗ[ℂ] Module.End ℂ U)
    (P : U →ₗ[ℂ] M) (hP : ∀ (a : L) y, P ⁅a, y⁆ = ⁅a, P y⁆)
    (hact : ∀ (a : L) X y, act ⁅a, X⁆ y = ⁅a, act X y⁆ - act X ⁅a, y⁆)
    (t : ℕ) (a : L) (y : U) :
    detectionTensorMap act P t ⁅a, y⁆ = ⁅a, detectionTensorMap act P t y⁆ := by
  induction t generalizing y with
  | zero => exact hP a y
  | succ t ih =>
    apply (dualTensorHomEquiv ℂ V (detectionTensorSpace V M t)).injective
    rw [← LinearEquiv.coe_coe, toLinearMap_dualTensorHomEquiv]
    apply LinearMap.ext
    intro X
    calc
      _ = detectionTensorMap act P t (act X ⁅a, y⁆) :=
        dualTensorHom_detectionTensorMap_succ act P t _ X
      _ = ⁅a, detectionTensorMap act P t (act X y)⁆ -
          detectionTensorMap act P t (act ⁅a, X⁆ y) := by
        rw [← ih, ← map_sub, hact, sub_sub_cancel]
      _ = ⁅a, dualTensorHom ℂ V (detectionTensorSpace V M t)
          (detectionTensorMap act P (t + 1) y) X⁆ -
          dualTensorHom ℂ V (detectionTensorSpace V M t)
            (detectionTensorMap act P (t + 1) y) ⁅a, X⁆ := by
        rw [dualTensorHom_detectionTensorMap_succ, dualTensorHom_detectionTensorMap_succ]
      _ = _ := (dualTensorHom_lie_apply (V := V) (M := detectionTensorSpace V M t)
        a (detectionTensorMap act P (t + 1) y) X).symm

end Map

end Tower

section Compact

universe un uh

variable {n : Type un} {H : Type uh} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

private abbrev matrixFactor (n : Type un) : ModuleCat.{max un uh} ℂ :=
  ModuleCat.of ℂ (ULift.{uh} (Matrix n n ℂ))

private abbrev spanFactor (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    ModuleCat.{max un uh} ℂ :=
  ModuleCat.of ℂ (ULift.{un} (glBlockSpan ρ ε x))

/-- Actual tensor space of the compact-block detector. The universe lifts align the
two independent universes of indices and vectors. -/
noncomputable abbrev glBlockDetectionSpace (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) : ModuleCat.{max un uh} ℂ :=
  detectionTensorSpace (ModuleCat.of ℂ (ULift.{uh} (Matrix n n ℂ)))
    (ModuleCat.of ℂ (ULift.{un} (glBlockSpan ρ ε x))) t

private def matrixFactorAction (ε : n → Bool) :
    glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (matrixFactor.{un, uh} n) :=
  (ULift.moduleEquiv (R := ℂ) (M := Matrix n n ℂ)).symm.lieConj.toLieHom.comp
    ((LieModule.toEnd ℂ (Matrix n n ℂ) (Matrix n n ℂ)).comp (glCompactBlock ε).incl)

private def spanFactorAction (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (spanFactor ρ ε x) :=
  (ULift.moduleEquiv (R := ℂ) (M := glBlockSpan ρ ε x)).symm.lieConj.toLieHom.comp
    (glCompactBlockSpanAction ρ ε x)

/-- The actual diagonal action on the degree-`t` detection tensor. -/
noncomputable def glBlockDetectionAction (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (glBlockDetectionSpace ρ ε x t) := by
  let _ := LieRingModule.compLieHom (matrixFactor.{un, uh} n) (matrixFactorAction ε)
  let _ := LieModule.compLieHom (matrixFactor.{un, uh} n) (matrixFactorAction ε)
  let _ := LieRingModule.compLieHom (spanFactor ρ ε x) (spanFactorAction ρ ε x)
  let _ := LieModule.compLieHom (spanFactor ρ ε x) (spanFactorAction ρ ε x)
  exact LieModule.toEnd ℂ (glCompactBlock ε) (glBlockDetectionSpace ρ ε x t)

/-- Contracting the leading slot of the actual diagonal action gives the action on the
remaining tensor and the negative adjoint action on the contracted argument. -/
theorem glBlockDetectionAction_contract (t : ℕ) (A : glCompactBlock ε)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (X : ULift.{uh} (Matrix n n ℂ)) :
    dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t)
        (glBlockDetectionAction ρ ε x (t + 1) A z) X =
      glBlockDetectionAction ρ ε x t A
        (dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z X) -
      dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z
        ⟨⁅(A : Matrix n n ℂ), X.down⁆⟩ := by
  let _ := LieRingModule.compLieHom (matrixFactor.{un, uh} n) (matrixFactorAction ε)
  let _ := LieModule.compLieHom (matrixFactor.{un, uh} n) (matrixFactorAction ε)
  let _ := LieRingModule.compLieHom (spanFactor ρ ε x) (spanFactorAction ρ ε x)
  let _ := LieModule.compLieHom (spanFactor ρ ε x) (spanFactorAction ρ ε x)
  unfold glBlockDetectionAction
  exact dualTensorHom_lie_apply (V := matrixFactor.{un, uh} n)
    (M := glBlockDetectionSpace ρ ε x t) A z X

private def liftedMatrixRep (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) :
    matrixFactor.{un, uh} n →ₗ[ℂ] Module.End ℂ H :=
  ρ.toLinearMap.comp ULift.moduleEquiv.toLinearMap

private noncomputable def liftedSpanProjection
    (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H)
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] : H →ₗ[ℂ] spanFactor ρ ε x :=
  ULift.moduleEquiv.symm.toLinearMap.comp (glBlockSpan ρ ε x).orthogonalProjectionOnto.toLinearMap

/-- The map from the ambient representation to its degree-`t` compact detection tensor. -/
noncomputable def glBlockDetection (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) [(glBlockSpan ρ ε x).HasOrthogonalProjection] :
    H →ₗ[ℂ] glBlockDetectionSpace ρ ε x t :=
  detectionTensorMap (liftedMatrixRep ρ) (liftedSpanProjection ρ ε x) t

/-- In degree zero the diagonal action is the restricted action on the cyclic span. -/
theorem glBlockDetectionAction_zero_apply (A : glCompactBlock ε)
    (z : glBlockDetectionSpace ρ ε x 0) :
    (glBlockDetectionAction ρ ε x 0 A z).down = glCompactBlockSpanAction ρ ε x A z.down := by
  unfold glBlockDetectionAction
  rfl

/-- In degree zero the detection map is orthogonal projection onto the cyclic span. -/
theorem glBlockDetection_zero_apply [(glBlockSpan ρ ε x).HasOrthogonalProjection] (y : H) :
    (glBlockDetection ρ ε x 0 y).down = (glBlockSpan ρ ε x).orthogonalProjectionOnto y := by
  unfold glBlockDetection
  rw [detectionTensorMap]
  rfl

/-- Contracting a leading matrix slot in the detector applies that matrix to the
ambient argument. -/
theorem glBlockDetection_contract [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (t : ℕ) (y : H) (X : Matrix n n ℂ) :
    dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t)
      (glBlockDetection ρ ε x (t + 1) y) ⟨X⟩ = glBlockDetection ρ ε x t (ρ X y) :=
  dualTensorHom_detectionTensorMap_succ (liftedMatrixRep ρ) (liftedSpanProjection ρ ε x)
    t y ⟨X⟩

/-- Detection in the actual tensor representation intertwines the compact-block Lie action. -/
theorem glBlockDetection_map_compact
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (t : ℕ) (A : glCompactBlock ε) (y : H) :
    glBlockDetection ρ ε x t (ρ (A : Matrix n n ℂ) y) =
      glBlockDetectionAction ρ ε x t A (glBlockDetection ρ ε x t y) := by
  let _ := LieRingModule.compLieHom (matrixFactor.{un, uh} n) (matrixFactorAction ε)
  let _ := LieModule.compLieHom (matrixFactor.{un, uh} n) (matrixFactorAction ε)
  let _ := LieRingModule.compLieHom (spanFactor ρ ε x) (spanFactorAction ρ ε x)
  let _ := LieModule.compLieHom (spanFactor ρ ε x) (spanFactorAction ρ ε x)
  let ambient := ρ.comp (glCompactBlock ε).incl
  let _ := LieRingModule.compLieHom H ambient
  have hP (B : glCompactBlock ε) (v : H) :
      liftedSpanProjection ρ ε x ⁅B, v⁆ = ⁅B, liftedSpanProjection ρ ε x v⁆ := by
    apply ULift.ext
    change (glBlockSpan ρ ε x).orthogonalProjectionOnto (ρ (B : Matrix n n ℂ) v) =
      glCompactBlockSpanAction ρ ε x B ((glBlockSpan ρ ε x).orthogonalProjectionOnto v)
    exact glBlockSpan_projection_map_compact hρ B v
  have hact (B : glCompactBlock ε) (X : matrixFactor n) (v : H) :
      liftedMatrixRep ρ ⁅B, X⁆ v = ⁅B, liftedMatrixRep ρ X v⁆ - liftedMatrixRep ρ X ⁅B, v⁆ := by
    change ρ ⁅(B : Matrix n n ℂ), X.down⁆ v =
      ρ (B : Matrix n n ℂ) (ρ X.down v) - ρ X.down (ρ (B : Matrix n n ℂ) v)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]
  unfold glBlockDetectionAction glBlockDetection
  exact detectionTensorMap_map_lie _ _ hP hact t A y

/-- Repeatedly contract an actual detection tensor against the listed matrix units.
The contractions follow the order in which those matrices act on the vector. -/
noncomputable def glBlockDetectionWordEval
    (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    (w : List (n × n)) → glBlockDetectionSpace ρ ε x w.length →ₗ[ℂ] glBlockSpan ρ ε x
  | [] => ULift.moduleEquiv.toLinearMap
  | p :: w => (glBlockDetectionWordEval ρ ε x w).comp
      ((dualTensorHom ℂ (matrixFactor.{un, uh} n) (glBlockDetectionSpace ρ ε x w.length)).flip
        ⟨single p.1 p.2 1⟩)

/-- Coordinates of the actual tensor are the old word projections. Word reversal changes
from action order to the product order used by the matrix-unit word API. -/
theorem glBlockDetectionWordEval_projection
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] (w : List (n × n)) (y : H) :
    glBlockDetectionWordEval ρ ε x w (glBlockDetection ρ ε x w.length y) =
      glBlockWordProjectionList ρ ε x w.reverse y := by
  induction w generalizing y with
  | nil =>
    rw [glBlockDetectionWordEval]
    simp only [List.reverse_nil, List.length_nil, glBlockWordProjection_nil]
    unfold glBlockDetection liftedSpanProjection
    rw [detectionTensorMap]
    rfl
  | cons p w ih =>
    simp only [glBlockDetectionWordEval, LinearMap.comp_apply, LinearMap.flip_apply,
      List.length_cons]
    have hlift : dualTensorHom ℂ (matrixFactor.{un, uh} n)
        (glBlockDetectionSpace ρ ε x w.length)
        (glBlockDetection ρ ε x (w.length + 1) y) ⟨single p.1 p.2 1⟩ =
        glBlockDetection ρ ε x w.length (ρ (single p.1 p.2 1) y) :=
      dualTensorHom_detectionTensorMap_succ (liftedMatrixRep ρ) (liftedSpanProjection ρ ε x)
        w.length y ⟨single p.1 p.2 1⟩
    rw [hlift, ih]
    simpa only [List.reverse_cons] using
      (glBlockWordProjection_append_single (ρ := ρ) (ε := ε) (x := x) w.reverse p y).symm

/-- The actual detection tensor inherits injectivity on each successive orthogonal layer. -/
theorem injOn_glBlockDetection
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (s : ℕ) :
    Set.InjOn (glBlockDetection ρ ε x (s + 1))
      (glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ : Submodule ℂ H) := by
  intro u hu v hv h
  apply injOn_glBlockWordProjection hρ s hu hv
  funext w
  have compare (t : ℕ) (w : {w : List (n × n) // w.length = t})
      (he : glBlockDetection ρ ε x t u = glBlockDetection ρ ε x t v) :
      glBlockWordProjection ρ ε x t u w = glBlockWordProjection ρ ε x t v w := by
    obtain ⟨w, rfl⟩ := w
    have he' (d : ℕ) (hd : d = w.length) :
        glBlockDetection ρ ε x d u = glBlockDetection ρ ε x d v := by
      subst d
      exact he
    have hh := congrArg (glBlockDetectionWordEval ρ ε x w.reverse)
      (he' _ List.length_reverse)
    simp only [glBlockDetectionWordEval_projection, List.reverse_reverse] at hh
    simp only [glBlockWordProjectionList_apply] at hh
    exact hh
  exact compare _ w h

end Compact

end TauCeti
